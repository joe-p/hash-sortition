package hashsortition

import (
	"bufio"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"os"
	"strings"
	"testing"
)

// toyHash is the FNV-1a based toy hash of formal/Vectors.lean. It is not
// cryptographic; it lets the Lean definitions, which are generic in H, run.
func toyHash(b []byte) Digest {
	const prime = 0x100000001b3
	h := uint64(0xcbf29ce484222325)
	for _, c := range b {
		h = (h ^ uint64(c)) * prime
	}
	var out Digest
	for j := 0; j < 4; j++ {
		h = (h ^ uint64(j+1)) * prime
		binary.BigEndian.PutUint64(out[8*j:], h)
	}
	return out
}

func ramp(base int) (d Digest) {
	for i := range d {
		d[i] = byte(base + i)
	}
	return
}

// TestAgainstLean replays formal/Vectors.lean: same toy hash, parameters, key
// and queries. Every line printed by `lake exe vectors` must be reproduced, so
// the Go keygen, slot mapping, credential layout, outputs and verifier agree
// with the Lean definitions that the proofs are about.
//
// Regenerate with: (cd formal && lake exe vectors > ../ref/testdata/lean_toy.txt)
func TestAgainstLean(t *testing.T) {
	f, err := os.Open("testdata/lean_toy.txt")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()

	s := Scheme{Params{P: 2, Rho: 6, MMin: 4, RMax: 16}, toyHash}
	k, addr, q := ramp(1), ramp(160), ramp(48)
	sk, err := s.KeyGen(k, addr, 10, 14)
	if err != nil {
		t.Fatal(err)
	}

	var r, p uint64
	var step uint8
	var y Digest
	var cred []byte
	var val Digest
	cases, verifies, lines := 0, 0, 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		lines++
		key, want, _ := strings.Cut(sc.Text(), " ")
		var got string
		switch key {
		case "d":
			got = fmt.Sprint(sk.tree.D)
		case "M":
			got = fmt.Sprint(sk.tree.M)
		case "root":
			got = hex.EncodeToString(sk.Pub.Root[:])
		case "case":
			var st int
			if _, err := fmt.Sscan(want, &r, &p, &st); err != nil {
				t.Fatal(err)
			}
			step = uint8(st)
			if y, cred, err = s.Eval(sk, r, p, step, q); err != nil {
				t.Fatal(err)
			}
			copy(val[:], cred)
			cases++
			continue
		case "leaf":
			got = fmt.Sprint(s.LeafIndex(sk.Pub, sk.tree, r, p))
		case "y":
			got = hex.EncodeToString(y[:])
		case "cred":
			got = hex.EncodeToString(cred)
		case "tiebreak":
			d := s.TieBreak(val, addr, q, r, p, step, 3)
			got = hex.EncodeToString(d[:])
		case "seedout":
			d := s.SeedOut(val, addr, q, r)
			got = hex.EncodeToString(d[:])
		case "verify":
			got = fmt.Sprint(s.Verify(sk.Pub, r, p, step, q, y, cred))
			verifies++
		default:
			t.Fatalf("line %d: unknown key %q", lines, key)
		}
		if got != want {
			t.Errorf("line %d (%d,%d,%d) %s:\n got  %s\n lean %s", lines, r, p, step, key, got, want)
		}
	}
	if err := sc.Err(); err != nil {
		t.Fatal(err)
	}
	if cases != 12 {
		t.Fatalf("expected 12 cases from Lean, read %d", cases)
	}
	if verifies != 12 {
		t.Fatalf("expected 12 verify lines from Lean, read %d", verifies)
	}
}
