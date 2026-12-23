// Copyright (C) 2019-2026 Algorand, Inc.
// This file is part of go-algorand
//
// go-algorand is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as
// published by the Free Software Foundation, either version 3 of the
// License, or (at your option) any later version.
//
// go-algorand is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.
//
// You should have received a copy of the GNU Affero General Public License
// along with go-algorand.  If not, see <https://www.gnu.org/licenses/>.

package agreement

import (
	"crypto/rand"
	"fmt"
	"testing"

	"github.com/algorand/msgp/msgp"
	"github.com/stretchr/testify/require"

	"github.com/algorand/go-algorand/config"
	"github.com/algorand/go-algorand/crypto"
	"github.com/algorand/go-algorand/data/basics"
	"github.com/algorand/go-algorand/data/bookkeeping"
	"github.com/algorand/go-algorand/data/committee"
	"github.com/algorand/go-algorand/protocol"
)

// Mirrors of the agreement wire types with the 80-byte VRF proof replaced by a
// variable-length hash-sortition credential. Field names, order and codec tags
// match the originals, so reflection encoding gives the bytes the real types
// would produce after the swap. TestHashSortitionMirrorsMatch checks this
// against the real types for an 80-byte proof.

type hsCredential struct {
	_struct struct{} `codec:",omitempty,omitemptyarray"`
	Proof   []byte   `codec:"pf"`
}

type hsVote struct {
	_struct struct{}                `codec:",omitempty,omitemptyarray"`
	R       rawVote                 `codec:"r"`
	Cred    hsCredential            `codec:"cred"`
	Sig     crypto.OneTimeSignature `codec:"sig,omitempty,omitemptycheckstruct"`
}

type hsVoteAuth struct {
	_struct struct{}                `codec:""`
	Sender  basics.Address          `codec:"snd"`
	Cred    hsCredential            `codec:"cred"`
	Sig     crypto.OneTimeSignature `codec:"sig,omitempty,omitemptycheckstruct"`
}

type hsEqVoteAuth struct {
	_struct   struct{}                   `codec:""`
	Sender    basics.Address             `codec:"snd"`
	Cred      hsCredential               `codec:"cred"`
	Sigs      [2]crypto.OneTimeSignature `codec:"sig,omitempty,omitemptycheckstruct"`
	Proposals [2]proposalValue           `codec:"props"`
}

type hsBundle struct {
	_struct           struct{}       `codec:",omitempty,omitemptyarray"`
	Round             basics.Round   `codec:"rnd"`
	Period            period         `codec:"per"`
	Step              step           `codec:"step"`
	Proposal          proposalValue  `codec:"prop"`
	Votes             []hsVoteAuth   `codec:"vote"`
	EquivocationVotes []hsEqVoteAuth `codec:"eqv"`
}

func randBytes(n int) []byte {
	b := make([]byte, n)
	if _, err := rand.Read(b); err != nil {
		panic(err)
	}
	return b
}

func randOTS() (s crypto.OneTimeSignature) {
	copy(s.Sig[:], randBytes(64))
	copy(s.PK[:], randBytes(32))
	copy(s.PK2[:], randBytes(32))
	copy(s.PK1Sig[:], randBytes(64))
	copy(s.PK2Sig[:], randBytes(64))
	return
}

func randProposalValue() (p proposalValue) {
	p.OriginalPeriod = period(^uint64(0))
	copy(p.OriginalProposer[:], randBytes(32))
	copy(p.BlockDigest[:], randBytes(32))
	copy(p.EncodingDigest[:], randBytes(32))
	return
}

func randAddr() (a basics.Address) {
	copy(a[:], randBytes(32))
	return
}

// credLen is the canonical credential length of SPEC.md section 4.5.
func credLen(s step, depth int) int {
	switch {
	case s <= cert:
		return (3 + depth) * 32
	case s == late:
		return (5 + depth) * 32
	case s == redo || s == down:
		return (6 + depth) * 32
	case s >= next && s < next+4:
		return (7 + depth) * 32
	default: // next+4 .. next+35
		return (10 + depth) * 32
	}
}

func hsWorstBundle(s step, depth, votes, eqVotes int) hsBundle {
	b := hsBundle{Round: basics.Round(^uint64(0) >> 1), Period: period(^uint64(0)), Step: s, Proposal: randProposalValue()}
	for i := 0; i < votes; i++ {
		b.Votes = append(b.Votes, hsVoteAuth{Sender: randAddr(), Cred: hsCredential{Proof: randBytes(credLen(s, depth))}, Sig: randOTS()})
	}
	for i := 0; i < eqVotes; i++ {
		b.EquivocationVotes = append(b.EquivocationVotes, hsEqVoteAuth{
			Sender: randAddr(), Cred: hsCredential{Proof: randBytes(credLen(s, depth))},
			Sigs:      [2]crypto.OneTimeSignature{randOTS(), randOTS()},
			Proposals: [2]proposalValue{randProposalValue(), randProposalValue()},
		})
	}
	return b
}

// TestHashSortitionMirrorsMatch checks that the mirror types encode exactly as
// the real types do when the credential is an 80-byte proof.
func TestHashSortitionMirrorsMatch(t *testing.T) {
	var proof crypto.VrfProof
	copy(proof[:], randBytes(80))
	rv := rawVote{Sender: randAddr(), Round: 12345678, Period: 3, Step: cert, Proposal: randProposalValue()}
	sig := randOTS()

	realVote := unauthenticatedVote{R: rv, Cred: committee.UnauthenticatedCredential{Proof: proof}, Sig: sig}
	mirrorVote := hsVote{R: rv, Cred: hsCredential{Proof: proof[:]}, Sig: sig}
	require.Equal(t, protocol.Encode(&realVote), protocol.EncodeReflect(&mirrorVote))

	realBundle := unauthenticatedBundle{Round: 12345678, Period: 3, Step: cert, Proposal: rv.Proposal}
	mirrorBundle := hsBundle{Round: 12345678, Period: 3, Step: cert, Proposal: rv.Proposal}
	for i := 0; i < 5; i++ {
		a, s := randAddr(), randOTS()
		realBundle.Votes = append(realBundle.Votes, voteAuthenticator{Sender: a, Cred: committee.UnauthenticatedCredential{Proof: proof}, Sig: s})
		mirrorBundle.Votes = append(mirrorBundle.Votes, hsVoteAuth{Sender: a, Cred: hsCredential{Proof: proof[:]}, Sig: s})
		sigs := [2]crypto.OneTimeSignature{randOTS(), randOTS()}
		props := [2]proposalValue{randProposalValue(), randProposalValue()}
		realBundle.EquivocationVotes = append(realBundle.EquivocationVotes, equivocationVoteAuthenticator{Sender: a, Cred: committee.UnauthenticatedCredential{Proof: proof}, Sigs: sigs, Proposals: props})
		mirrorBundle.EquivocationVotes = append(mirrorBundle.EquivocationVotes, hsEqVoteAuth{Sender: a, Cred: hsCredential{Proof: proof[:]}, Sigs: sigs, Proposals: props})
	}
	require.Equal(t, protocol.Encode(&realBundle), protocol.EncodeReflect(&mirrorBundle))
}

// TestHashSortitionSizes reports serialized sizes under hash-based sortition.
// Run with -v. It asserts nothing about limits; it prints the numbers.
func TestHashSortitionSizes(t *testing.T) {
	proto := config.Consensus[protocol.ConsensusCurrentVersion]
	const limit = 6 * 1024 * 1024 // VoteBundleTagMaxSize, network.MaxMessageLength
	mib := func(n int) string { return fmt.Sprintf("%9d B = %.2f MiB", n, float64(n)/(1<<20)) }

	t.Logf("== msgp upper bounds (what TestMaxSizesCorrect pins) ==")
	oldProof := crypto.VrfProofMaxSize()
	t.Logf("VrfProofMaxSize today: %d (an 80-byte proof encodes to 82 bytes; msgp bounds a byte array at 2 bytes per element)", oldProof)
	t.Logf("UnauthenticatedVoteMaxSize today: %d", UnauthenticatedVoteMaxSize())
	t.Logf("TransmittedPayloadMaxSize today: %d", TransmittedPayloadMaxSize())
	for _, depth := range []int{19, 23, 26} {
		// A []byte field with allocbound n has msgp bound BytesPrefixSize + n.
		voteCred := msgp.BytesPrefixSize + credLen(next+35, depth)
		seedOpening := msgp.BytesPrefixSize + credLen(propose, depth)
		t.Logf("depth %d: UnauthenticatedVoteMaxSize -> %d; TransmittedPayloadMaxSize -> %d (+%d)",
			depth,
			UnauthenticatedVoteMaxSize()-oldProof+voteCred,
			TransmittedPayloadMaxSize()-2*oldProof+seedOpening+voteCred,
			-2*oldProof+seedOpening+voteCred)
	}

	t.Logf("== largest encoded single vote (all integer fields at maximum) ==")
	for _, depth := range []int{19, 23, 26} {
		for _, s := range []step{cert, down, next, next + 35} {
			v := hsVote{
				R:    rawVote{Sender: randAddr(), Round: basics.Round(^uint64(0) >> 1), Period: period(^uint64(0)), Step: s, Proposal: randProposalValue()},
				Cred: hsCredential{Proof: randBytes(credLen(s, depth))}, Sig: randOTS(),
			}
			t.Logf("depth %d step %-4v: credential %4d B, vote %4d B", depth, s, credLen(s, depth), len(protocol.EncodeReflect(&v)))
		}
	}

	t.Logf("== worst-case bundles: every voter has weight 1 (limit %s) ==", mib(limit))
	type bc struct {
		name      string
		s         step
		threshold uint64
	}
	bundles := []bc{
		{"soft", soft, proto.SoftCommitteeThreshold},
		{"cert", cert, proto.CertCommitteeThreshold},
		{"next0..3", next, proto.NextCommitteeThreshold},
		{"next4..35", next + 4, proto.NextCommitteeThreshold},
		{"late", late, proto.LateCommitteeThreshold},
		{"redo", redo, proto.RedoCommitteeThreshold},
		{"down", down, proto.DownCommitteeThreshold},
	}
	var certSize = map[int]int{}
	for _, depth := range []int{19, 23, 26} {
		for _, b := range bundles {
			n := int(b.threshold)
			plain := len(protocol.EncodeReflect(ptr(hsWorstBundle(b.s, depth, n, 0))))
			allEq := len(protocol.EncodeReflect(ptr(hsWorstBundle(b.s, depth, 0, n))))
			flag := func(x int) string {
				if x > limit {
					return "  OVER"
				}
				return ""
			}
			t.Logf("depth %d %-9s threshold %4d: no equivocation %s%s | all equivocating %s%s",
				depth, b.name, n, mib(plain), flag(plain), mib(allEq), flag(allEq))
			if b.s == cert {
				certSize[depth] = plain
			}
		}
	}

	t.Logf("== today, same worst case with 80-byte proofs ==")
	todayBundles := []bc{
		{"soft", soft, proto.SoftCommitteeThreshold},
		{"cert", cert, proto.CertCommitteeThreshold},
		{"next", next, proto.NextCommitteeThreshold},
		{"late", late, proto.LateCommitteeThreshold},
		{"redo", redo, proto.RedoCommitteeThreshold},
		{"down", down, proto.DownCommitteeThreshold},
	}
	for _, b := range todayBundles {
		n := int(b.threshold)
		w := hsWorstBundle(b.s, 0, 0, 0)
		for i := 0; i < n; i++ {
			w.Votes = append(w.Votes, hsVoteAuth{Sender: randAddr(), Cred: hsCredential{Proof: randBytes(80)}, Sig: randOTS()})
		}
		t.Logf("%-4s threshold %4d: %s", b.name, n, mib(len(protocol.EncodeReflect(&w))))
	}

	t.Logf("== block + certificate response (rpcs.EncodedBlockCert) ==")
	// A block whose payset is MaxTxnBytesPerBlock long. Using an empty
	// bookkeeping.Block omits populated block-header fields and the
	// PreEncodedBlockCert/TS envelope overhead (a few hundred bytes, negligible
	// relative to the >3.6 MiB headroom under 10 MiB).
	var blk bookkeeping.Block
	blkBytes := len(protocol.Encode(&blk)) + proto.MaxTxnBytesPerBlock
	t.Logf("block upper estimate: %s (MaxTxnBytesPerBlock %d + empty block %d)", mib(blkBytes), proto.MaxTxnBytesPerBlock, len(protocol.Encode(&blk)))
	for _, depth := range []int{19, 23, 26} {
		total := blkBytes + certSize[depth]
		over := ""
		if total > limit {
			over = fmt.Sprintf("  OVER by %d B", total-limit)
		}
		t.Logf("depth %d: cert %s, block+cert %s%s", depth, mib(certSize[depth]), mib(total), over)
	}

	t.Logf("== largest committee that fits under the limit, all weight 1, no equivocation ==")
	for _, depth := range []int{19, 23, 26} {
		for _, s := range []step{cert, down, next, next + 35} {
			one := len(protocol.EncodeReflect(ptr(hsWorstBundle(s, depth, 1001, 0)))) - len(protocol.EncodeReflect(ptr(hsWorstBundle(s, depth, 1, 0))))
			per := one / 1000
			t.Logf("depth %d step %-4v: %d B per vote -> %d votes in 6 MiB", depth, s, per, limit/per)
		}
	}
}

func ptr[T any](v T) *T { return &v }
