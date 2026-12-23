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

// ChainLen is N, the number of ordered steps (Propose, Soft, Cert, Next_0..35).
const ChainLen = 39

// Fast-recovery steps.
const (
	StepLate = 253
	StepRedo = 254
	StepDown = 255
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
func ValidStep(s uint8) bool { return s < ChainLen || s >= StepLate }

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

func e64(x uint64) []byte { return binary.BigEndian.AppendUint64(nil, x) }

func msg(tag string, parts ...[]byte) []byte {
	b := make([]byte, 0, 128)
	b = append(b, tag...)
	for _, p := range parts {
		b = append(b, p...)
	}
	return b
}

// Hash inputs, in the layouts of SECURITY.md 1.2.

func msgHScp(k, i Digest, fv, idx uint64) []byte {
	return msg("HScp", k[:], i[:], e64(fv), e64(idx))
}
func msgHSfp(k, i Digest, fv, idx uint64, j uint8) []byte {
	return msg("HSfp", k[:], i[:], e64(fv), e64(idx), []byte{j})
}
func msgHSch(i Digest, fv, idx uint64, k uint8, next Digest) []byte {
	return msg("HSch", i[:], e64(fv), e64(idx), []byte{k}, next[:])
}
func msgHSfl(i Digest, fv, idx uint64, j uint8, fr Digest) []byte {
	return msg("HSfl", i[:], e64(fv), e64(idx), []byte{j}, fr[:])
}
func msgHSf1(i Digest, idx uint64, flRedo, flDown Digest) []byte {
	return msg("HSf1", i[:], e64(idx), flRedo[:], flDown[:])
}
func msgHSf2(i Digest, idx uint64, flLate, f1 Digest) []byte {
	return msg("HSf2", i[:], e64(idx), flLate[:], f1[:])
}
func msgHSsl(i Digest, idx uint64, c0, frRoot Digest) []byte {
	return msg("HSsl", i[:], e64(idx), c0[:], frRoot[:])
}
func msgHSnd(i Digest, lvl uint8, pos uint64, left, right Digest) []byte {
	return msg("HSnd", i[:], []byte{lvl}, e64(pos), left[:], right[:])
}
func msgHSpl(i Digest, r, p uint64) []byte {
	return msg("HSpl", i[:], e64(r), e64(p))
}
func msgHSso(val, i, q Digest, r, p uint64, s uint8) []byte {
	return msg("HSso", val[:], i[:], q[:], e64(r), e64(p), []byte{s})
}
func msgHStb(val, i, q Digest, r, p uint64, s uint8, iter uint64) []byte {
	return msg("HStb", val[:], i[:], q[:], e64(r), e64(p), []byte{s}, e64(iter))
}
func msgHSsd(c1, i, q Digest, r uint64) []byte {
	return msg("HSsd", c1[:], i[:], q[:], e64(r))
}

// slot holds every value inside one leaf.
type slot struct {
	chain  [ChainLen + 1]Digest // chain[k] = c_k; chain[N] = top_i
	fr     [3]Digest            // secrets for Late, Redo, Down
	fl     [3]Digest
	f1     Digest
	frRoot Digest
	leaf   Digest
}

func (s Scheme) slot(k, i Digest, fv, idx uint64) slot {
	var sl slot
	sl.chain[ChainLen] = s.H(msgHScp(k, i, fv, idx))
	for c := ChainLen - 1; c >= 0; c-- {
		sl.chain[c] = s.H(msgHSch(i, fv, idx, uint8(c), sl.chain[c+1]))
	}
	for j := 0; j < 3; j++ {
		step := uint8(StepLate + j)
		sl.fr[j] = s.H(msgHSfp(k, i, fv, idx, step))
		sl.fl[j] = s.H(msgHSfl(i, fv, idx, step, sl.fr[j]))
	}
	sl.f1 = s.H(msgHSf1(i, idx, sl.fl[1], sl.fl[2]))
	sl.frRoot = s.H(msgHSf2(i, idx, sl.fl[0], sl.f1))
	sl.leaf = s.H(msgHSsl(i, idx, sl.chain[0], sl.frRoot))
	return sl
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
		for i := lo; i < hi; i++ {
			levels[0][i] = s.slot(k, addr, fv, i).leaf
		}
	})
	for l := 1; l <= t.D; l++ {
		prev, cur := levels[l-1], make([]Digest, n>>l)
		parallel(uint64(len(cur)), func(lo, hi uint64) {
			for pos := lo; pos < hi; pos++ {
				cur[pos] = s.H(msgHSnd(addr, uint8(l), pos, prev[2*pos], prev[2*pos+1]))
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
	h := s.H(msgHSpl(pk.Addr, r, p))
	x := new(big.Int).SetBytes(h[:])
	x.Mod(x, new(big.Int).SetUint64(t.M))
	return t.R*s.P + x.Uint64()
}

// Output is the sortition output y for an opened value.
func (s Scheme) Output(val, addr, q Digest, r, p uint64, step uint8) Digest {
	return s.H(msgHSso(val, addr, q, r, p, step))
}

// TieBreak is the proposal tie-breaking hash for iter in 1..weight.
func (s Scheme) TieBreak(val, addr, q Digest, r, p uint64, step uint8, iter uint64) Digest {
	return s.H(msgHStb(val, addr, q, r, p, step, iter))
}

// SeedOut is the period-0 seed input derived from the Propose value c_1.
func (s Scheme) SeedOut(c1, addr, q Digest, r uint64) Digest {
	return s.H(msgHSsd(c1, addr, q, r))
}

// CredentialLen is the exact byte length of a credential for step at depth d.
func CredentialLen(step uint8, d int) int {
	switch step {
	case StepLate:
		return (3 + d) * 32
	case StepRedo, StepDown:
		return (4 + d) * 32
	default:
		return (2 + d) * 32
	}
}

// Eval returns the sortition output and the credential val || sib_in || path
// for (r, p, step) under seed q.
func (s Scheme) Eval(sk *SecretKey, r, p uint64, step uint8, q Digest) (Digest, []byte, error) {
	pk := sk.Pub
	if r < pk.Fv || r > pk.Lv {
		return Digest{}, nil, ErrRound
	}
	if !ValidStep(step) {
		return Digest{}, nil, ErrStep
	}
	i := s.LeafIndex(pk, sk.tree, r, p)
	sl := s.slot(sk.K, pk.Addr, pk.Fv, i)

	var val Digest
	var sib []Digest
	switch step {
	case StepLate:
		val, sib = sl.fr[0], []Digest{sl.f1, sl.chain[0]}
	case StepRedo:
		val, sib = sl.fr[1], []Digest{sl.fl[2], sl.fl[0], sl.chain[0]}
	case StepDown:
		val, sib = sl.fr[2], []Digest{sl.fl[1], sl.fl[0], sl.chain[0]}
	default:
		val, sib = sl.chain[int(step)+1], []Digest{sl.frRoot}
	}

	cred := make([]byte, 0, CredentialLen(step, sk.tree.D))
	cred = append(cred, val[:]...)
	for _, d := range sib {
		cred = append(cred, d[:]...)
	}
	for l := 0; l < sk.tree.D; l++ {
		w := sk.levels[l][(i>>l)^1]
		cred = append(cred, w[:]...)
	}
	return s.Output(val, pk.Addr, q, r, p, step), cred, nil
}

// VerifyOpening checks a credential against pk for (r, p, step) and returns
// the opened value. It does not involve the seed. This is what verifyProposer
// runs on the slot-(r, 0) opening.
func (s Scheme) VerifyOpening(pk PublicKey, r, p uint64, step uint8, cred []byte) (Digest, bool) {
	t, err := s.Derive(pk.Fv, pk.Lv)
	if err != nil || r < pk.Fv || r > pk.Lv || !ValidStep(step) {
		return Digest{}, false
	}
	if len(cred) != CredentialLen(step, t.D) {
		return Digest{}, false
	}
	field := func(n int) (d Digest) { copy(d[:], cred[32*n:]); return }
	val := field(0)
	i := s.LeafIndex(pk, t, r, p)
	addr, fv := pk.Addr, pk.Fv

	var leaf Digest
	var nsib int
	switch step {
	case StepLate:
		f1, c0 := field(1), field(2)
		fl := s.H(msgHSfl(addr, fv, i, step, val))
		f2 := s.H(msgHSf2(addr, i, fl, f1))
		leaf, nsib = s.H(msgHSsl(addr, i, c0, f2)), 2
	case StepRedo:
		flDown, flLate, c0 := field(1), field(2), field(3)
		fl := s.H(msgHSfl(addr, fv, i, step, val))
		f1 := s.H(msgHSf1(addr, i, fl, flDown))
		f2 := s.H(msgHSf2(addr, i, flLate, f1))
		leaf, nsib = s.H(msgHSsl(addr, i, c0, f2)), 3
	case StepDown:
		flRedo, flLate, c0 := field(1), field(2), field(3)
		fl := s.H(msgHSfl(addr, fv, i, step, val))
		f1 := s.H(msgHSf1(addr, i, flRedo, fl))
		f2 := s.H(msgHSf2(addr, i, flLate, f1))
		leaf, nsib = s.H(msgHSsl(addr, i, c0, f2)), 3
	default:
		u := val
		for k := int(step); k >= 0; k-- { // hashes k = step+1 times, indices step..0
			u = s.H(msgHSch(addr, fv, i, uint8(k), u))
		}
		leaf, nsib = s.H(msgHSsl(addr, i, u, field(1))), 1
	}

	h, cur := leaf, i
	for l := 1; l <= t.D; l++ {
		w, pos := field(nsib+l), cur/2
		if cur%2 == 0 {
			h = s.H(msgHSnd(addr, uint8(l), pos, h, w))
		} else {
			h = s.H(msgHSnd(addr, uint8(l), pos, w, h))
		}
		cur = pos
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
