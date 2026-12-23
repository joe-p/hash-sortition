// Package hashsortition is a reference implementation of the hash-based
// sortition scheme in SPEC.md and SECURITY.md. It favours clarity over speed
// and keeps the whole Merkle tree in memory.
//
// The hash function is a parameter so that the same code can be run against
// the Lean definitions in formal/ with a toy hash (see lean_test.go).
package hashsortition

import (
	"encoding/binary"
	"errors"
	"math/big"
	"math/bits"
	"runtime"
	"sync"
)

// Digest is a 32-byte hash output, address, seed, or master key.
type Digest = [32]byte

// HashFn is H : {0,1}* -> {0,1}^256.
type HashFn func([]byte) Digest

// In-slot tree and step-set constants (SECURITY.md 1.1, 2.1).
const (
	NumSteps        = 42 // total valid steps per slot (0..38, 253..255)
	NumOrderedSteps = 39 // non-fast-recovery steps (Propose, Soft, Cert, Next_0..35)
	MaxNextStep     = 35 // highest Next_j index (step 3 + 35 = 38)
	MaxInSlotDepth  = 9  // deepest leaf level in the unbalanced 42-leaf in-slot tree
)

// Protocol steps.
const (
	StepPropose = 0
	StepSoft    = 1
	StepCert    = 2
	StepNext0   = 3
	StepLate    = 253
	StepRedo    = 254
	StepDown    = 255
)

// Params are the protocol constants (P, rho, M_min, R_max) of SECURITY.md 1.1.
type Params struct {
	P    uint64 // fixed slots per round
	Rho  uint64 // main-to-pool ratio
	MMin uint64 // pool floor
	RMax uint64 // maximum key lifetime in rounds
}

// Recommended is the Balanced preset.
var Recommended = Params{P: 2, Rho: 6, MMin: 1 << 18, RMax: 1 << 24}

// Scheme binds the constants to a hash function.
type Scheme struct {
	Params
	H HashFn
}

// Tree holds the derived tree parameters for one validity range.
type Tree struct {
	R     uint64 // rounds covered
	MBase uint64
	D     int    // depth; the tree has 2^D leaves
	M     uint64 // pool size
}

var (
	ErrParams   = errors.New("hashsortition: protocol constants are not valid")
	ErrKeyRange = errors.New("hashsortition: key validity range is not well-formed")
	ErrRound    = errors.New("hashsortition: round outside key validity range")
	ErrStep     = errors.New("hashsortition: invalid step")
	ErrTreeSize = errors.New("hashsortition: tree is too large to build in memory")
)

// maxKeyGenDepth is the largest tree depth KeyGen will build. Params.Validate
// allows d up to 63, but KeyGen keeps the whole tree in memory: 2^d leaves plus
// 2^d - 1 internal nodes of 32 bytes each, so even d = 30 needs 64 GiB. Depths
// above maxKeyGenDepth are far beyond the recommended d <= 26 for R_max = 2^24.
const maxKeyGenDepth = 30

// ValidStep reports whether s is in {0..38, 253, 254, 255}.
func ValidStep(s uint8) bool { return s < NumOrderedSteps || s >= StepLate }

// stepInSlot returns the (inDepth, inPos) leaf coordinates of step s in the
// unbalanced 42-leaf in-slot tree, or ok == false for invalid steps (39..252).
func stepInSlot(s uint8) (depth int, pos uint16, ok bool) {
	switch {
	case s <= StepCert:
		return 2, uint16(s), true
	case s >= StepNext0 && s < StepNext0+4:
		return 6, 56 + uint16(s-StepNext0), true
	case s >= StepNext0+4 && s < NumOrderedSteps:
		return 9, 480 + uint16(s-(StepNext0+4)), true
	case s == StepLate:
		return 4, 12, true
	case s == StepRedo:
		return 5, 26, true
	case s == StepDown:
		return 5, 27, true
	default:
		return 0, 0, false
	}
}

// Validate checks the constraints of SECURITY.md 1.1: P, rho, M_min and R_max
// are at least 1, and d_max <= 63, computed without overflow. Because the leaf
// count R*P + M_base grows with R, d_max bounds d for every well-formed key, so
// Derive's arithmetic cannot overflow once Validate has passed.
func (p Params) Validate() error {
	if p.P == 0 || p.Rho == 0 || p.MMin == 0 || p.RMax == 0 {
		return ErrParams
	}
	hi, rp := bits.Mul64(p.RMax, p.P)
	if hi != 0 {
		return ErrParams
	}
	n, carry := bits.Add64(rp, max(p.MMin, rp/p.Rho), 0)
	if carry != 0 || n > 1<<63 {
		return ErrParams
	}
	return nil
}

// Derive applies the key-validity rules of SPEC.md 4.4 and computes (R, d, M).
// The lifetime is compared before adding 1 so that R cannot overflow.
func (p Params) Derive(fv, lv uint64) (Tree, error) {
	if err := p.Validate(); err != nil {
		return Tree{}, err
	}
	if lv == 0 || fv > lv || lv-fv > p.RMax-1 {
		return Tree{}, ErrKeyRange
	}
	r := lv - fv + 1
	mBase := max(p.MMin, r*p.P/p.Rho)
	n := r*p.P + mBase
	d := bits.Len64(n - 1) // ceil(log2 n) for n >= 1; d <= 63 by Validate
	return Tree{R: r, MBase: mBase, D: d, M: (uint64(1) << d) - r*p.P}, nil
}

// Hash inputs, in the exact fixed-length layouts of SECURITY.md 1.2.
// fillHS* write into a caller-supplied scratch buffer so KeyGen and Verify
// avoid per-hash heap allocations; msgHS* return fresh slices for convenience.

func fillHSsp(buf *[128]byte, k, addr Digest, fv, idx uint64, step uint8) []byte {
	copy(buf[0:4], "HSsp")
	copy(buf[4:36], k[:])
	copy(buf[36:68], addr[:])
	binary.BigEndian.PutUint64(buf[68:76], fv)
	binary.BigEndian.PutUint64(buf[76:84], idx)
	buf[84] = step
	return buf[:85]
}

func fillHSsl(buf *[128]byte, addr Digest, fv, idx uint64, step uint8, val Digest) []byte {
	copy(buf[0:4], "HSsl")
	copy(buf[4:36], addr[:])
	binary.BigEndian.PutUint64(buf[36:44], fv)
	binary.BigEndian.PutUint64(buf[44:52], idx)
	buf[52] = step
	copy(buf[53:85], val[:])
	return buf[:85]
}

func fillHSin(buf *[128]byte, addr Digest, idx uint64, lvl, pos uint8, left, right Digest) []byte {
	copy(buf[0:4], "HSin")
	copy(buf[4:36], addr[:])
	binary.BigEndian.PutUint64(buf[36:44], idx)
	buf[44] = lvl
	buf[45] = pos
	copy(buf[46:78], left[:])
	copy(buf[78:110], right[:])
	return buf[:110]
}

func fillHSnd(buf *[128]byte, addr Digest, lvl uint8, pos uint64, left, right Digest) []byte {
	copy(buf[0:4], "HSnd")
	copy(buf[4:36], addr[:])
	buf[36] = lvl
	binary.BigEndian.PutUint64(buf[37:45], pos)
	copy(buf[45:77], left[:])
	copy(buf[77:109], right[:])
	return buf[:109]
}

func fillHSpl(buf *[128]byte, root Digest, r, p uint64) []byte {
	copy(buf[0:4], "HSpl")
	copy(buf[4:36], root[:])
	binary.BigEndian.PutUint64(buf[36:44], r)
	binary.BigEndian.PutUint64(buf[44:52], p)
	return buf[:52]
}

func fillHSso(buf *[128]byte, val, addr, q Digest, r, p uint64, step uint8) []byte {
	copy(buf[0:4], "HSso")
	copy(buf[4:36], val[:])
	copy(buf[36:68], addr[:])
	copy(buf[68:100], q[:])
	binary.BigEndian.PutUint64(buf[100:108], r)
	binary.BigEndian.PutUint64(buf[108:116], p)
	buf[116] = step
	return buf[:117]
}

func fillHStb(buf *[128]byte, val, addr, q Digest, r, p uint64, step uint8, iter uint64) []byte {
	copy(buf[0:4], "HStb")
	copy(buf[4:36], val[:])
	copy(buf[36:68], addr[:])
	copy(buf[68:100], q[:])
	binary.BigEndian.PutUint64(buf[100:108], r)
	binary.BigEndian.PutUint64(buf[108:116], p)
	buf[116] = step
	binary.BigEndian.PutUint64(buf[117:125], iter)
	return buf[:125]
}

func fillHSsd(buf *[128]byte, val, addr, q Digest, r uint64) []byte {
	copy(buf[0:4], "HSsd")
	copy(buf[4:36], val[:])
	copy(buf[36:68], addr[:])
	copy(buf[68:100], q[:])
	binary.BigEndian.PutUint64(buf[100:108], r)
	return buf[:108]
}

func msgHSsp(k, addr Digest, fv, idx uint64, step uint8) []byte {
	var buf [128]byte
	return fillHSsp(&buf, k, addr, fv, idx, step)
}
func msgHSsl(addr Digest, fv, idx uint64, step uint8, val Digest) []byte {
	var buf [128]byte
	return fillHSsl(&buf, addr, fv, idx, step, val)
}
func msgHSin(addr Digest, idx uint64, lvl, pos uint8, left, right Digest) []byte {
	var buf [128]byte
	return fillHSin(&buf, addr, idx, lvl, pos, left, right)
}
func msgHSnd(addr Digest, lvl uint8, pos uint64, left, right Digest) []byte {
	var buf [128]byte
	return fillHSnd(&buf, addr, lvl, pos, left, right)
}
func msgHSpl(root Digest, r, p uint64) []byte {
	var buf [128]byte
	return fillHSpl(&buf, root, r, p)
}
func msgHSso(val, addr, q Digest, r, p uint64, step uint8) []byte {
	var buf [128]byte
	return fillHSso(&buf, val, addr, q, r, p, step)
}
func msgHStb(val, addr, q Digest, r, p uint64, step uint8, iter uint64) []byte {
	var buf [128]byte
	return fillHStb(&buf, val, addr, q, r, p, step, iter)
}
func msgHSsd(val, addr, q Digest, r uint64) []byte {
	var buf [128]byte
	return fillHSsd(&buf, val, addr, q, r)
}

// inSlotLevel indexes the contiguous node ranges of the unbalanced 42-leaf
// in-slot tree (42 leaves + 41 internal nodes = 83 nodes total) inside a flat
// [83]Digest array. Each level lvl in 0..9 has nodes [base, ...) stored at
// nodes[off + (pos - base)], with internal nodes occupying [intLo, intHi).
var inSlotLevel = [MaxInSlotDepth + 1]struct {
	off   uint8
	base  uint16
	intLo uint16
	intHi uint16
}{
	0: {off: 0, base: 0, intLo: 0, intHi: 1},
	1: {off: 1, base: 0, intLo: 0, intHi: 2},
	2: {off: 3, base: 0, intLo: 3, intHi: 4},
	3: {off: 7, base: 6, intLo: 6, intHi: 8},
	4: {off: 9, base: 12, intLo: 13, intHi: 16},
	5: {off: 13, base: 26, intLo: 28, intHi: 32},
	6: {off: 19, base: 56, intLo: 60, intHi: 64},
	7: {off: 27, base: 120, intLo: 120, intHi: 128},
	8: {off: 35, base: 240, intLo: 240, intHi: 256},
	9: {off: 51, base: 480},
}

// slot holds all 83 nodes of one unbalanced 42-leaf in-slot mini-tree.
// nodes[0] is the root leaf_i at (lvl=0, pos=0).
type slot struct {
	nodes [83]Digest
}

func (sl *slot) node(lvl int, pos uint16) *Digest {
	l := inSlotLevel[lvl]
	return &sl.nodes[int(l.off)+int(pos-l.base)]
}

func (sl *slot) root() Digest { return sl.nodes[0] }

// buildSlot populates all 42 leaves and 41 internal nodes of slot idx into sl,
// using buf as scratch space (125 single-block hashes total).
func (s Scheme) buildSlot(sl *slot, buf *[128]byte, k, addr Digest, fv, idx uint64) {
	setLeaf := func(step uint8, lvl int, pos uint16) {
		val := s.H(fillHSsp(buf, k, addr, fv, idx, step))
		*sl.node(lvl, pos) = s.H(fillHSsl(buf, addr, fv, idx, step, val))
	}
	setLeaf(StepPropose, 2, 0)
	setLeaf(StepSoft, 2, 1)
	setLeaf(StepCert, 2, 2)
	setLeaf(StepLate, 4, 12)
	setLeaf(StepRedo, 5, 26)
	setLeaf(StepDown, 5, 27)
	for j := uint8(0); j < 4; j++ {
		setLeaf(StepNext0+j, 6, 56+uint16(j))
	}
	for j := uint8(4); j <= MaxNextStep; j++ {
		setLeaf(StepNext0+j, 9, 480+uint16(j-4))
	}
	for lvl := MaxInSlotDepth - 1; lvl >= 0; lvl-- {
		info := inSlotLevel[lvl]
		for pos := info.intLo; pos < info.intHi; pos++ {
			*sl.node(lvl, pos) = s.H(fillHSin(buf, addr, idx, uint8(lvl), uint8(pos),
				*sl.node(lvl+1, 2*pos), *sl.node(lvl+1, 2*pos+1)))
		}
	}
}

// PublicKey is pk = (root, I, r_fv, r_lv).
type PublicKey struct {
	Root Digest
	Addr Digest
	Fv   uint64
	Lv   uint64
}

// SecretKey is the master seed plus the tree built from it.
type SecretKey struct {
	K      Digest
	Pub    PublicKey
	tree   Tree
	levels [][]Digest // levels[l][pos] = v_{l,pos}; levels[0] are the leaves
}

// KeyGen builds the key for account addr over rounds [fv, lv] from master seed
// k. The caller must supply a fresh, uniformly random k for every registration.
// It returns ErrTreeSize when the derived tree depth exceeds maxKeyGenDepth.
func (s Scheme) KeyGen(k, addr Digest, fv, lv uint64) (*SecretKey, error) {
	t, err := s.Derive(fv, lv)
	if err != nil {
		return nil, err
	}
	if t.D > maxKeyGenDepth {
		return nil, ErrTreeSize
	}
	n := uint64(1) << t.D
	levels := make([][]Digest, t.D+1)
	levels[0] = make([]Digest, n)
	parallel(n, func(lo, hi uint64) {
		var sl slot
		var buf [128]byte
		for i := lo; i < hi; i++ {
			s.buildSlot(&sl, &buf, k, addr, fv, i)
			levels[0][i] = sl.root()
		}
	})
	for l := 1; l <= t.D; l++ {
		prev, cur := levels[l-1], make([]Digest, n>>l)
		parallel(uint64(len(cur)), func(lo, hi uint64) {
			var buf [128]byte
			for pos := lo; pos < hi; pos++ {
				cur[pos] = s.H(fillHSnd(&buf, addr, uint8(l), pos, prev[2*pos], prev[2*pos+1]))
			}
		})
		levels[l] = cur
	}
	return &SecretKey{
		K:      k,
		Pub:    PublicKey{Root: levels[t.D][0], Addr: addr, Fv: fv, Lv: lv},
		tree:   t,
		levels: levels,
	}, nil
}

func parallel(n uint64, f func(lo, hi uint64)) {
	workers := uint64(runtime.GOMAXPROCS(0))
	if n < 1024 || workers == 1 {
		f(0, n)
		return
	}
	var wg sync.WaitGroup
	chunk := (n + workers - 1) / workers
	for lo := uint64(0); lo < n; lo += chunk {
		wg.Add(1)
		go func(lo, hi uint64) { defer wg.Done(); f(lo, hi) }(lo, min(lo+chunk, n))
	}
	wg.Wait()
}

// LeafIndex is Map(pk, (r, p, .)).1. The caller must have checked that the key
// is well-formed and that r is in range.
func (s Scheme) LeafIndex(pk PublicKey, t Tree, r, p uint64) uint64 {
	if p < s.P {
		return (r-pk.Fv)*s.P + p
	}
	var buf [128]byte
	h := s.H(fillHSpl(&buf, pk.Root, r, p))
	x := new(big.Int).SetBytes(h[:])
	x.Mod(x, new(big.Int).SetUint64(t.M))
	return t.R*s.P + x.Uint64()
}

// Output is the sortition output y for an opened value.
func (s Scheme) Output(val, addr, q Digest, r, p uint64, step uint8) Digest {
	var buf [128]byte
	return s.H(fillHSso(&buf, val, addr, q, r, p, step))
}

// TieBreak is the proposal tie-breaking hash for iter in 1..weight.
func (s Scheme) TieBreak(val, addr, q Digest, r, p uint64, step uint8, iter uint64) Digest {
	var buf [128]byte
	return s.H(fillHStb(&buf, val, addr, q, r, p, step, iter))
}

// SeedOut is the period-0 seed input derived from the Propose value val.
func (s Scheme) SeedOut(val, addr, q Digest, r uint64) Digest {
	var buf [128]byte
	return s.H(fillHSsd(&buf, val, addr, q, r))
}

// CredentialLen is the exact byte length of a credential for step at depth d,
// or 0 if step is not a valid protocol step.
func CredentialLen(step uint8, d int) int {
	depth, _, ok := stepInSlot(step)
	if !ok {
		return 0
	}
	return (1 + depth + d) * 32
}

// Eval returns the sortition output and the credential val || inSib || path
// for (r, p, step) under seed q.
func (s Scheme) Eval(sk *SecretKey, r, p uint64, step uint8, q Digest) (Digest, []byte, error) {
	pk := sk.Pub
	if r < pk.Fv || r > pk.Lv {
		return Digest{}, nil, ErrRound
	}
	depth, pos, ok := stepInSlot(step)
	if !ok {
		return Digest{}, nil, ErrStep
	}
	i := s.LeafIndex(pk, sk.tree, r, p)

	var sl slot
	var buf [128]byte
	s.buildSlot(&sl, &buf, sk.K, pk.Addr, pk.Fv, i)
	val := s.H(fillHSsp(&buf, sk.K, pk.Addr, pk.Fv, i, step))

	cred := make([]byte, 0, (1+depth+sk.tree.D)*32)
	cred = append(cred, val[:]...)
	for k := 0; k < depth; k++ {
		sib := sl.node(depth-k, pos^1)
		cred = append(cred, sib[:]...)
		pos >>= 1
	}
	for l := 0; l < sk.tree.D; l++ {
		w := sk.levels[l][(i>>l)^1]
		cred = append(cred, w[:]...)
	}
	return s.Output(val, pk.Addr, q, r, p, step), cred, nil
}

// VerifyOpening checks a credential against pk for (r, p, step) and returns
// the opened value. It does not involve the seed. This is what verifyProposer
// runs on the slot-(r, 0) opening. On any rejection it returns (Digest{}, false).
func (s Scheme) VerifyOpening(pk PublicKey, r, p uint64, step uint8, cred []byte) (Digest, bool) {
	t, err := s.Derive(pk.Fv, pk.Lv)
	depth, pos, ok := stepInSlot(step)
	if err != nil || r < pk.Fv || r > pk.Lv || !ok {
		return Digest{}, false
	}
	if len(cred) != (1+depth+t.D)*32 {
		return Digest{}, false
	}
	field := func(n int) (d Digest) { copy(d[:], cred[32*n:]); return }
	val := field(0)
	i := s.LeafIndex(pk, t, r, p)
	addr, fv := pk.Addr, pk.Fv

	var buf [128]byte
	cur := s.H(fillHSsl(&buf, addr, fv, i, step, val))
	for k := 0; k < depth; k++ {
		sib := field(1 + k)
		lvl := uint8(depth - 1 - k)
		parentPos := uint8(pos >> 1)
		if pos&1 == 0 {
			cur = s.H(fillHSin(&buf, addr, i, lvl, parentPos, cur, sib))
		} else {
			cur = s.H(fillHSin(&buf, addr, i, lvl, parentPos, sib, cur))
		}
		pos >>= 1
	}

	h, curIdx := cur, i
	for l := 1; l <= t.D; l++ {
		w, mpos := field(depth+l), curIdx/2
		if curIdx%2 == 0 {
			h = s.H(fillHSnd(&buf, addr, uint8(l), mpos, h, w))
		} else {
			h = s.H(fillHSnd(&buf, addr, uint8(l), mpos, w, h))
		}
		curIdx = mpos
	}
	if h != pk.Root {
		return Digest{}, false
	}
	return val, true
}

// Verify checks that y is the sortition output for (r, p, step) under seed q.
func (s Scheme) Verify(pk PublicKey, r, p uint64, step uint8, q, y Digest, cred []byte) bool {
	val, ok := s.VerifyOpening(pk, r, p, step, cred)
	return ok && y == s.Output(val, pk.Addr, q, r, p, step)
}
