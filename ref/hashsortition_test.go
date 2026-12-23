package hashsortition

import (
	"crypto/sha512"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"runtime"
	"testing"
	"time"
)

var update = flag.Bool("update", false, "rewrite testdata/vectors.json")

func sha(b []byte) Digest { return sha512.Sum512_256(b) }

var (
	small = Scheme{Params{P: 2, Rho: 6, MMin: 4, RMax: 64}, sha}
	rec   = Scheme{Recommended, sha}
)

// Byte lengths of every hash input, as proved in formal/HashSortition/Domain.lean.
func TestMessageLengths(t *testing.T) {
	var d Digest
	for name, c := range map[string]struct{ got, want int }{
		"HSsp": {len(msgHSsp(d, d, 1, 2, 3)), 85},
		"HSsl": {len(msgHSsl(d, 1, 2, 3, d)), 85},
		"HSin": {len(msgHSin(d, 1, 2, 3, d, d)), 110},
		"HSnd": {len(msgHSnd(d, 1, 2, d, d)), 109},
		"HSpl": {len(msgHSpl(d, 1, 2)), 52},
		"HSso": {len(msgHSso(d, d, d, 1, 2, 3)), 117},
		"HStb": {len(msgHStb(d, d, d, 1, 2, 3, 4)), 125},
		"HSsd": {len(msgHSsd(d, d, d, 1)), 108},
	} {
		if c.got != c.want {
			t.Errorf("%s: length %d, want %d", name, c.got, c.want)
		}
	}
}

// Tree parameters, as checked by `recommended_R_*` in formal/HashSortition/Spec.lean.
func TestRecommendedTreeParams(t *testing.T) {
	for _, c := range []struct {
		fv, lv uint64
		d      int
		m      uint64
	}{
		{1, 1, 19, 524286},
		{0, 99999, 19, 324288},
		{0, 2999999, 23, 2388608},
		{0, 1<<24 - 1, 26, 33554432},
	} {
		tr, err := Recommended.Derive(c.fv, c.lv)
		if err != nil || tr.D != c.d || tr.M != c.m {
			t.Errorf("Derive(%d,%d) = %+v, %v; want d=%d M=%d", c.fv, c.lv, tr, err, c.d, c.m)
		}
		if tr.R*Recommended.P+tr.M != 1<<tr.D {
			t.Errorf("Derive(%d,%d): tree not full", c.fv, c.lv)
		}
	}
}

func TestKeyValidityRules(t *testing.T) {
	for _, c := range []struct{ fv, lv uint64 }{
		{0, 0},          // VoteLast == 0
		{5, 4},          // VoteFirst > VoteLast
		{0, 1 << 24},    // R = R_max + 1
		{0, ^uint64(0)}, // R would overflow
		{1, ^uint64(0)}, // lifetime far above R_max
	} {
		if _, err := Recommended.Derive(c.fv, c.lv); err == nil {
			t.Errorf("Derive(%d,%d) accepted", c.fv, c.lv)
		}
	}
	if _, err := Recommended.Derive(1, 1<<24); err != nil {
		t.Errorf("R = R_max rejected: %v", err)
	}
}

func TestParamsValidate(t *testing.T) {
	if err := Recommended.Validate(); err != nil {
		t.Fatalf("Recommended rejected: %v", err)
	}
	for _, c := range []struct {
		name string
		p    Params
		ok   bool
	}{
		{"P = 0", Params{P: 0, Rho: 6, MMin: 4, RMax: 16}, false},
		{"rho = 0", Params{P: 2, Rho: 0, MMin: 4, RMax: 16}, false},
		{"M_min = 0", Params{P: 2, Rho: 6, MMin: 0, RMax: 16}, false},
		{"R_max = 0", Params{P: 2, Rho: 6, MMin: 4, RMax: 0}, false},
		{"R_max * P overflows", Params{P: 2, Rho: 6, MMin: 4, RMax: 1 << 63}, false},
		{"R_max * P + M_base overflows", Params{P: 1, Rho: 1, MMin: 1, RMax: 1 << 63}, false},
		{"d_max = 64", Params{P: 1, Rho: 1, MMin: 1, RMax: 1<<62 + 1}, false},
		{"d_max = 63", Params{P: 1, Rho: 1, MMin: 1, RMax: 1 << 62}, true},
		{"toy", Params{P: 2, Rho: 6, MMin: 4, RMax: 16}, true},
	} {
		err := c.p.Validate()
		if (err == nil) != c.ok {
			t.Errorf("%s: Validate() = %v, want ok=%v", c.name, err, c.ok)
		}
		if !c.ok {
			if _, err := c.p.Derive(1, 1); err == nil {
				t.Errorf("%s: Derive accepted invalid params", c.name)
			}
		}
	}
	// The largest lifetime under d_max = 63 derives without overflow.
	p := Params{P: 1, Rho: 1, MMin: 1, RMax: 1 << 62}
	tr, err := p.Derive(0, 1<<62-1)
	if err != nil || tr.D != 63 || tr.R*p.P+tr.M != 1<<63 {
		t.Errorf("Derive at R_max = 2^62: %+v, %v", tr, err)
	}
}

// Params.Validate admits parameter sets whose trees cannot be held in memory
// (d = 63 here); KeyGen reports ErrTreeSize instead of panicking while making
// the levels.
func TestKeyGenRejectsHugeTree(t *testing.T) {
	huge := Scheme{Params{P: 1, Rho: 1, MMin: 1, RMax: 1 << 62}, sha}
	if _, err := huge.KeyGen(ramp(1), ramp(2), 0, 1<<62-1); !errors.Is(err, ErrTreeSize) {
		t.Fatalf("KeyGen at d = 63: err = %v, want ErrTreeSize", err)
	}
}

// KeyGen is deterministic across the worker counts of parallel: 2048 leaves
// crosses its 1024-leaf threshold, so GOMAXPROCS(8) hashes levels concurrently.
func TestKeyGenParallelDeterminism(t *testing.T) {
	s := Scheme{Params{P: 2, Rho: 6, MMin: 4, RMax: 1024}, sha}
	k, addr := ramp(1), ramp(2)
	saved := runtime.GOMAXPROCS(0)
	defer runtime.GOMAXPROCS(saved)
	var root [2]Digest
	for i, procs := range []int{1, 8} {
		runtime.GOMAXPROCS(procs)
		sk, err := s.KeyGen(k, addr, 0, 599)
		if err != nil {
			t.Fatal(err)
		}
		if n := uint64(1) << sk.tree.D; n < 1024 {
			t.Fatalf("%d leaves does not cross the parallel threshold", n)
		}
		root[i] = sk.Pub.Root
	}
	if root[0] != root[1] {
		t.Fatalf("roots differ between GOMAXPROCS=1 and 8: %x vs %x", root[0], root[1])
	}
}

func allSteps() []uint8 {
	s := []uint8{StepLate, StepRedo, StepDown}
	for i := 0; i < NumOrderedSteps; i++ {
		s = append(s, uint8(i))
	}
	return s
}

func TestCompletenessAndRejection(t *testing.T) {
	k, addr, q := ramp(7), ramp(100), ramp(200)
	const fv, lv = 1000, 1020
	sk, err := small.KeyGen(k, addr, fv, lv)
	if err != nil {
		t.Fatal(err)
	}
	pk := sk.Pub
	periods := []uint64{0, 1, 2, 3, 1000, 1 << 40, ^uint64(0)}
	for r := uint64(fv); r <= lv; r++ {
		for _, p := range periods {
			for _, step := range allSteps() {
				y, cred, err := small.Eval(sk, r, p, step, q)
				if err != nil {
					t.Fatal(err)
				}
				if len(cred) != CredentialLen(step, sk.tree.D) {
					t.Fatalf("(%d,%d,%d): credential length %d", r, p, step, len(cred))
				}
				if !small.Verify(pk, r, p, step, q, y, cred) {
					t.Fatalf("(%d,%d,%d): honest credential rejected", r, p, step)
				}
			}
		}
	}

	// Rejections, covering every in-slot depth (2, 4, 5, 6, 9).
	for _, step := range []uint8{StepCert, StepLate, StepRedo, StepNext0 + 3, StepNext0 + 4} {
		const r, p = 1005, 1
		y, cred, _ := small.Eval(sk, r, p, step, q)
		reject := func(name string, ok bool) {
			if ok {
				t.Errorf("step %d: accepted %s", step, name)
			}
		}
		for i := range cred { // every byte of val, siblings and path is bound
			bad := append([]byte(nil), cred...)
			bad[i] ^= 1
			if small.Verify(pk, r, p, step, q, y, bad) {
				t.Fatalf("step %d: accepted credential with byte %d flipped", step, i)
			}
		}
		reject("truncated credential", small.Verify(pk, r, p, step, q, y, cred[:len(cred)-32]))
		reject("extended credential", small.Verify(pk, r, p, step, q, y, append(append([]byte(nil), cred...), make([]byte, 32)...)))
		reject("wrong round", small.Verify(pk, r+1, p, step, q, y, cred))
		reject("wrong period", small.Verify(pk, r, p+1, step, q, y, cred))
		reject("pool period", small.Verify(pk, r, 5, step, q, y, cred))
		reject("wrong seed", small.Verify(pk, r, p, step, ramp(1), y, cred))
		reject("wrong output", small.Verify(pk, r, p, step, q, ramp(1), cred))
		reject("round before VoteFirst", small.Verify(pk, fv-1, p, step, q, y, cred))
		reject("round after VoteLast", small.Verify(pk, lv+1, p, step, q, y, cred))
		other := pk
		other.Addr = ramp(101)
		reject("other account", small.Verify(other, r, p, step, q, y, cred))
		other = pk
		other.Lv = 0
		reject("VoteLast == 0", small.Verify(other, r, p, step, q, y, cred))
		for _, s2 := range allSteps() {
			if s2 != step {
				reject("credential under another step", small.Verify(pk, r, p, s2, q, y, cred))
			}
		}

		// VerifyOpening must never return an unverified val on root mismatch.
		badRoot := pk
		badRoot.Root[0] ^= 1
		if v, ok := small.VerifyOpening(badRoot, r, p, step, cred); ok || v != (Digest{}) {
			t.Errorf("step %d: VerifyOpening with flipped root = (%x, %v), want (zero, false)", step, v, ok)
		}
		badSib := append([]byte(nil), cred...)
		badSib[len(badSib)-1] ^= 1
		if v, ok := small.VerifyOpening(pk, r, p, step, badSib); ok || v != (Digest{}) {
			t.Errorf("step %d: VerifyOpening with tampered sibling = (%x, %v), want (zero, false)", step, v, ok)
		}
		badVal := append([]byte(nil), cred...)
		badVal[0] ^= 1
		if v, ok := small.VerifyOpening(pk, r, p, step, badVal); ok || v != (Digest{}) {
			t.Errorf("step %d: VerifyOpening with tampered val = (%x, %v), want (zero, false)", step, v, ok)
		}
	}

	// Steps 39..252 are invalid for both evaluation and verification.
	for step := NumOrderedSteps; step < StepLate; step++ {
		if CredentialLen(uint8(step), sk.tree.D) != 0 {
			t.Fatalf("CredentialLen accepted invalid step %d", step)
		}
		if _, _, err := small.Eval(sk, 1005, 0, uint8(step), q); err != ErrStep {
			t.Fatalf("Eval accepted step %d", step)
		}
		if _, ok := small.VerifyOpening(pk, 1005, 0, uint8(step), make([]byte, CredentialLen(0, sk.tree.D))); ok {
			t.Fatalf("VerifyOpening accepted step %d", step)
		}
	}
}

// All 42 steps in a slot have independent secrets and openings (zero cross-step
// leakage): revealing any step's credential never reveals another step's secret,
// and every in-slot depth (2, 4, 5, 6, 9) plus the Next_3/Next_4 boundary has
// its exact canonical length.
func TestStepIndependence(t *testing.T) {
	sk, err := small.KeyGen(ramp(7), ramp(100), 1000, 1020)
	if err != nil {
		t.Fatal(err)
	}
	q := ramp(200)
	steps := allSteps()
	if len(steps) != NumSteps {
		t.Fatalf("allSteps length %d, want %d", len(steps), NumSteps)
	}

	// Expected in-slot depth for every valid step, including the Next_3/Next_4 boundary.
	wantDepth := func(s uint8) int {
		switch {
		case s <= StepCert:
			return 2
		case s == StepLate:
			return 4
		case s == StepRedo || s == StepDown:
			return 5
		case s >= StepNext0 && s <= StepNext0+3:
			return 6
		default:
			return 9
		}
	}
	if d3, d4 := CredentialLen(StepNext0+3, sk.tree.D), CredentialLen(StepNext0+4, sk.tree.D); d3 != (7+sk.tree.D)*32 || d4 != (10+sk.tree.D)*32 {
		t.Fatalf("Next_3/Next_4 boundary lengths = (%d, %d), want (%d, %d)", d3, d4, (7+sk.tree.D)*32, (10+sk.tree.D)*32)
	}

	vals := make(map[Digest]uint8, NumSteps)
	creds := make(map[uint8][]byte, NumSteps)
	for _, step := range steps {
		y, cred, err := small.Eval(sk, 1003, 0, step, q)
		if err != nil {
			t.Fatalf("step %d: %v", step, err)
		}
		wantLen := (1 + wantDepth(step) + sk.tree.D) * 32
		if len(cred) != wantLen {
			t.Fatalf("step %d: len(cred) = %d, want %d", step, len(cred), wantLen)
		}
		val, ok := small.VerifyOpening(sk.Pub, 1003, 0, step, cred)
		if !ok || !small.Verify(sk.Pub, 1003, 0, step, q, y, cred) {
			t.Fatalf("step %d: honest credential failed verification", step)
		}
		if prev, dup := vals[val]; dup {
			t.Fatalf("steps %d and %d share secret val", prev, step)
		}
		vals[val] = step
		creds[step] = cred
	}

	// No sibling digest in any step's credential may equal any step's raw secret.
	for step, cred := range creds {
		for off := 32; off < len(cred); off += 32 {
			var sib Digest
			copy(sib[:], cred[off:off+32])
			if other, leaked := vals[sib]; leaked {
				t.Fatalf("step %d credential field at offset %d leaks secret of step %d", step, off, other)
			}
		}
	}
}

// Binding VoteFirst: the same master seed and account under two validity
// starts yields unrelated keys (SPEC.md section 4.1).
func TestVoteFirstBinding(t *testing.T) {
	a, _ := small.KeyGen(ramp(7), ramp(100), 1000, 1020)
	b, _ := small.KeyGen(ramp(7), ramp(100), 2000, 2020)
	if a.Pub.Root == b.Pub.Root {
		t.Fatal("roots equal across VoteFirst")
	}
	_, ca, _ := small.Eval(a, 1000, 0, 0, ramp(1))
	_, cb, _ := small.Eval(b, 2000, 0, 0, ramp(1))
	if string(ca[:32]) == string(cb[:32]) {
		t.Fatal("slot secrets equal across VoteFirst")
	}
	// Pool mapping hashes pk.Root (not pk.Addr), so different registrations
	// with the same address receive independent pool assignments.
	pubOtherRoot := a.Pub
	pubOtherRoot.Root[0] ^= 1
	diffPool := false
	for p := uint64(small.P); p < small.P+32; p++ {
		if small.LeafIndex(a.Pub, a.tree, 1000, p) != small.LeafIndex(pubOtherRoot, a.tree, 1000, p) {
			diffPool = true
			break
		}
	}
	if !diffPool {
		t.Fatal("pool leaf index did not depend on pk.Root")
	}
}

type vector struct {
	Params  string  `json:"params"`
	K       string  `json:"k"`
	Addr    string  `json:"addr"`
	Fv      uint64  `json:"vote_first"`
	Lv      uint64  `json:"vote_last"`
	Depth   int     `json:"depth"`
	Pool    uint64  `json:"pool_size"`
	Root    string  `json:"root"`
	Seed    string  `json:"seed"`
	Queries []query `json:"queries"`
}

type query struct {
	Round    uint64 `json:"round"`
	Period   uint64 `json:"period"`
	Step     uint8  `json:"step"`
	Leaf     uint64 `json:"leaf"`
	Output   string `json:"output"`
	Cred     string `json:"credential"`
	TieBreak string `json:"tiebreak_iter1,omitempty"`
	SeedOut  string `json:"seedout,omitempty"`
}

func hx(d Digest) string { return hex.EncodeToString(d[:]) }

func buildVectors(t *testing.T) []vector {
	type keyCase struct {
		name   string
		s      Scheme
		fv, lv uint64
		rps    [][2]uint64
	}
	// The small-parameter ranges sit either side of a depth boundary:
	// R = 6 gives 12 + 4 = 16 leaves (d = 4); R = 7 gives 14 + 4 = 18 (d = 5).
	keys := []keyCase{
		{"small(P=2,rho=6,Mmin=4)", small, 500, 505, [][2]uint64{{500, 0}, {505, 1}, {502, 2}, {502, 1 << 33}}},
		{"small(P=2,rho=6,Mmin=4)", small, 500, 506, [][2]uint64{{500, 0}, {506, 1}, {503, 2}}},
		{"small(P=2,rho=6,Mmin=4)", small, 1, 1, [][2]uint64{{1, 0}, {1, 9}}},
		{"recommended", rec, 1000, 100999, [][2]uint64{{1000, 0}, {100999, 1}, {50000, 2}, {50000, ^uint64(0)}}},
	}
	var out []vector
	for n, kc := range keys {
		k, addr, q := ramp(10*n+1), ramp(10*n+3), ramp(10*n+5)
		sk, err := kc.s.KeyGen(k, addr, kc.fv, kc.lv)
		if err != nil {
			t.Fatal(err)
		}
		v := vector{Params: kc.name, K: hx(k), Addr: hx(addr), Fv: kc.fv, Lv: kc.lv,
			Depth: sk.tree.D, Pool: sk.tree.M, Root: hx(sk.Pub.Root), Seed: hx(q)}
		for _, rp := range kc.rps {
			for _, step := range []uint8{0, 1, 2, 3, 6, 7, 38, StepLate, StepRedo, StepDown} {
				r, p := rp[0], rp[1]
				y, cred, err := kc.s.Eval(sk, r, p, step, q)
				if err != nil {
					t.Fatal(err)
				}
				val, ok := kc.s.VerifyOpening(sk.Pub, r, p, step, cred)
				if !ok || !kc.s.Verify(sk.Pub, r, p, step, q, y, cred) {
					t.Fatalf("vector (%d,%d,%d) does not verify", r, p, step)
				}
				qq := query{Round: r, Period: p, Step: step,
					Leaf: kc.s.LeafIndex(sk.Pub, sk.tree, r, p), Output: hx(y), Cred: hex.EncodeToString(cred)}
				if step == 0 {
					qq.TieBreak = hx(kc.s.TieBreak(val, addr, q, r, p, step, 1))
					if p == 0 {
						qq.SeedOut = hx(kc.s.SeedOut(val, addr, q, r))
					}
				}
				v.Queries = append(v.Queries, qq)
			}
		}
		out = append(out, v)
	}
	return out
}

// TestVectors pins SHA-512/256 outputs for other implementations to check
// against. Run `go test -run TestVectors -update` after an intended change.
func TestVectors(t *testing.T) {
	got, err := json.MarshalIndent(buildVectors(t), "", " ")
	if err != nil {
		t.Fatal(err)
	}
	got = append(got, '\n')
	const path = "testdata/vectors.json"
	if *update {
		if err := os.WriteFile(path, got, 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != string(want) {
		t.Fatal("vectors differ from testdata/vectors.json; rerun with -update if the change is intended")
	}
}

// TestKeyGenTiming reports wall-clock key generation time. It is skipped
// unless HS_TIMING names a lifetime in rounds, e.g. HS_TIMING=3000000.
func TestKeyGenTiming(t *testing.T) {
	var r uint64
	if _, err := fmt.Sscan(os.Getenv("HS_TIMING"), &r); err != nil || r == 0 {
		t.Skip("set HS_TIMING=<rounds> to run")
	}
	start := time.Now()
	sk, err := rec.KeyGen(ramp(1), ramp(2), 1, r)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("R=%d depth=%d leaves=%d keygen=%s", r, sk.tree.D, 1<<sk.tree.D, time.Since(start).Round(time.Millisecond))
}

func BenchmarkSlot(b *testing.B) { // one leaf: 125 hashes
	k, addr := ramp(1), ramp(2)
	var sl slot
	var buf [128]byte
	for i := 0; i < b.N; i++ {
		rec.buildSlot(&sl, &buf, k, addr, 1, uint64(i))
	}
}

func benchVerify(b *testing.B, step uint8) {
	sk, _ := rec.KeyGen(ramp(1), ramp(2), 1, 100000)
	q := ramp(3)
	y, cred, _ := rec.Eval(sk, 500, 0, step, q)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if !rec.Verify(sk.Pub, 500, 0, step, q, y, cred) {
			b.Fatal("rejected")
		}
	}
}

func BenchmarkVerifyPropose(b *testing.B) { benchVerify(b, StepPropose) }
func BenchmarkVerifyCert(b *testing.B)    { benchVerify(b, StepCert) }
func BenchmarkVerifyDown(b *testing.B)    { benchVerify(b, StepDown) }
func BenchmarkVerifyNext0(b *testing.B)   { benchVerify(b, StepNext0) }
func BenchmarkVerifyNext35(b *testing.B)  { benchVerify(b, StepNext0+MaxNextStep) }
