# Hash-based sortition for Algorand: replacing the VRF with a Merkle commit-reveal scheme

**Status:** design sketch, unreviewed. 18 December 2026.

## 1. Summary

Each participant replaces its VRF selection key with a Merkle root over pre-generated secret values, one per (round, period) slot. To claim selection, the participant reveals the slot's secret with a Merkle path; the secret is hashed with the round's seed to give the sortition output. Security rests only on hash-function assumptions.

This is an instance of an **indexed VRF (iVRF)**, introduced by Esgin et al. (AsiaCCS 2023) for exactly this setting. That paper should be the formal starting point; this document works through how the idea fits Algorand's round, period and step structure, where periods are unbounded.

Recommended parameters: protocol constants `P = 3` fixed slots per round, main-to-pool ratio `ρ = 6`, and pool floor `M_min = 2^18`, with `R` derived from the key registration's validity range. The leaf count `R x P + M_base` is rounded up to a power of two `2^d`, and `M = 2^d - R x P` is the number of pool slots that remain (section 4.3). For the recommended 3,000,000-round key validity, that gives a full depth-24 tree of 2^24 (~16.8 million) leaves (~7.78 million pool slots), about 4.3 minutes of key generation on one modern arm64 core (~36 s on 8 cores; ~11 min on a single 2.1 GHz Xeon core), a credential of 864 bytes for normal votes and certificates (up to 1,152 bytes for `next_4..next_35` at `d = 26`), zero cross-step leakage, and no new key registration fields.

## 2. Motivation

- **Post-quantum sortition.** The scheme depends only on hash functions, not on elliptic-curve assumptions.
- **Faster verification.** A credential check is a few dozen hashes (roughly 10 microseconds on a single server core; 2.7–3.6 microseconds on arm64).
- **Simplicity.** No curve arithmetic and no zero-knowledge proof of correct evaluation.

The cost is a larger credential and a key that covers a finite, pre-committed set of slots.

## 3. What the current protocol requires

From the Algorand specifications (`algorand-specs` submodule) and the reference implementation (`go-algorand` submodule):

| Fact | Value | Consequence for this design |
|---|---|---|
| Sortition is per (round, period, step) | | One secret per round is not enough: revealing it at the proposal step would expose the participant's selection for every later step |
| Periods are 64-bit integers | effectively unbounded | The number of slots cannot be fixed in advance |
| Steps are 8-bit integers; 0, 1, 2, 3 are Propose, Soft, Cert, first Next; 253, 254, 255 are Late, Redo, Down | bounded (go-algorand stores `uint64` but rejects votes and bundles with step > 255) | Steps within a period can be covered by a fixed structure |
| Next-step timeouts double: `next_0` fires at `DeadlineTimeout(p)`; `next_j` (j >= 1) fires in `[DeadlineTimeout(p) + (2^j - 1) lambda, DeadlineTimeout(p) + (2^(j+1) - 1) lambda)` (spec text: `DeadlineTimeout(p) + 2^s lambda + u`) | lambda = 2 s | About 36 next-steps span thousands of years in exact arithmetic; go-algorand's `time.Duration` computation wraps at `next_32`, about 272 years in (section 4.2) |
| A new period begins on a quorum (a bundle after Cert in p-1, a soft bundle in p, or in go-algorand a future-period cert bundle without the payload) | | A partition with no quorum does not consume periods |
| DeadlineTimeout(p) for p > 0 | 17 s | Estimated ceiling of about 5,080 periods per day under attack |
| Fast recovery repeats every lambda_f on the same (r, p, step) | 300 s | Recovery committees are already re-selected with the same credential |
| Seed lookback, refresh interval, balance lookback | 2, 80, 320 rounds | Keys registered through the normal path are fixed before the seed is known |
| Seed takes proposer input only if the proposal's *original* period is 0 | | Only the period-0 proposer contributes a reveal to the seed; a period-0 block re-proposed in a later period still carries it |
| Committee sizes | Propose 20; Soft 2,990; Cert 1,500; Next 5,000; Late 500; Redo 2,400; Down 6,000 | Credential size matters most in recovery |
| Sortition output | `H("CR" \|\| msgpack({v: VRF(sk, "AS" \|\| msgpack(selector)), m: address}))` (domain-separated since v16), selector = (seed of r - 2, r, p, s); proposal tie-breaking hashes the same struct with counter `i = 1..weight` | The address is hashed in so that accounts sharing a key are not selected together; tie-breaking must be domain-separated from weight selection |
| Seed contribution | A second VRF proof (`SeedProof`) over `"SD" \|\| Q_{r-2}` alone; `alpha = H("PS" \|\| msgpack({addr, vrf}))` for p = 0 or `H("SD" \|\| Q_{r-2})` for p > 0; final `Q = H("PS" \|\| msgpack({alpha, hist}))` | Separate from the proposal credential today |
| ECVRF sizes | proof 80 bytes, output 64 bytes, public key 32 bytes | |
| Key validity | `MaxKeyregValidPeriod` = 16,777,215 rounds (go-algorand enforces `VoteLast - VoteFirst <= 16,777,215`; spec writes `<`); recommended maximum 3,000,000 rounds | This design fixes its own bound `R_max = 2^24` rather than reading the consensus parameter (section 4.4) |

Sources: `abft-parameters.md`, `abft-messages.md`, `abft-player-state.md`, `abft-state-transitions.md`, `abft-broadcast-rules.md`, `keys-vrf.md`, `ledger-parameters.md`, `ledger-txn-keyreg.md`; go-algorand `agreement/types.go`, `agreement/selector.go`, `agreement/proposal.go`, `agreement/player.go`, `agreement/vote.go`, `agreement/bundle.go`, `data/committee/credential.go`, `data/transactions/keyreg.go`, `crypto/vrf.go`, `config/consensus.go`.

## 4. Construction

### 4.1 Slot secrets

The participant holds a 32-byte master seed `K`. Every secret is derived from it, so nothing else needs to be stored. `K` MUST be sampled fresh and independently for every key registration. It MUST NOT be reused across registrations, accounts or validity ranges. No protocol check can detect reuse, so this is a requirement on key-generation tooling: it draws `K` from a cryptographic random source at each registration and does not accept a caller-supplied seed. If `K` is derived from a longer-lived secret, the derivation MUST include a value that is unique to the registration.

For account address `I` (32 bytes), the key's first valid round `VoteFirst`, slot index `i`, and every valid protocol step `s in {0..38, 253, 254, 255}` (42 independent secrets per slot):

```
val_{i, s} = H("HSsp" || K || I || enc64(VoteFirst) || enc64(i) || enc8(s))
```

Here and in every `enc8(s)` below, `s` is the canonical 1-byte protocol step value itself: Propose = 0, Soft = 1, Cert = 2, `next_j` = `3 + j` (`j in 0..35`), Late = 253, Redo = 254, Down = 255.

Binding `VoteFirst` separates successive keys of one account. Slot indices are relative to `VoteFirst`, so without it two registrations of the same account would use the same hash tweaks, and a reused `K` would reproduce the same secrets for different rounds. With it, registrations with different `VoteFirst` never share a tweak. Two registrations with the same `(I, VoteFirst)` are allowed. They are separated by their fresh `K`. In the random-oracle model the security bound absorbs them with a negligible loss ([SECURITY.md](./SECURITY.md), Theorem 2); the quantum random-oracle version is only a proof sketch (SECURITY.md, extension after Theorem 3, and section 8). No consensus rule forbids repeating a `VoteFirst`; one would need new ledger state, since an account record holds only its current key. Reusing `K` is what must not happen: with the same `K`, the same `VoteFirst` and a different `VoteLast`, a pool leaf of one key is a main-region leaf of the other, so a reveal under one key makes the account's own selection under the other predictable.

### 4.2 Per-slot structure: steps

Each slot covers one period and must supply an independent secret for each of the 42 valid steps. All secret-derivation, step-leaf, in-slot internal, and outer Merkle-tree hashes are tweaked with the account address `I` and their exact position (slot index `i` and step/level/position index), and the two secret-bearing keygen hashes (`HSsp`, `HSsl`) also with `VoteFirst`, to eliminate both per-key and cross-account multi-target preimage loss. Every keygen, in-slot, outer-Merkle, pool-mapping, and seed hash fits in a single 128-byte SHA-512/256 compression block (`<= 110` bytes; maximum 111 bytes before 17-byte SHA-512 padding). Binding the tree to `I` disallows sharing one Merkle root across multiple accounts.

**Unbalanced 42-leaf in-slot mini-tree.** Within slot `i`, every valid step `s` gets its own independent leaf hash:

```
sl_{i, s} = H("HSsl" || I || enc64(VoteFirst) || enc64(i) || enc8(s) || val_{i, s})   (85 bytes)
```

The 42 step leaves (`3 + 3 + 4 + 32 = 42`, zero dummy leaves) are committed into a single unbalanced full binary tree of 41 internal nodes whose root at `(lvl = 0, pos = 0)` is the slot's Merkle leaf `leaf_i`. Using top-down numbering where the children of `(lvl, pos)` are `(lvl + 1, 2*pos)` and `(lvl + 1, 2*pos + 1)`, every internal node `(lvl, pos)` (`lvl in 0..8`, `pos in 0..255`) hashes:

```
inNode(lvl, pos) = H("HSin" || I || enc64(i) || enc8(lvl) || enc8(pos) || left || right)   (110 bytes)
```

```
                        leaf_i (0, 0)
                       /             \
               (1, 0)                   (1, 1)
              /      \                 /      \
        Propose      Soft          Cert       (2, 3)
         (2, 0)     (2, 1)        (2, 2)      /    \
                                         (3, 6)    (3, 7)
                                        /    \      /    \
                                     Late  (4,13) (4,14) (4,15)
                                    (4,12)  /  \    |      |
                                         Redo Down Next   Next
                                        (5,26)(5,27)0..3  4..35
                                                   (4 lvs)(32 lvs)
                                                   lvl 6  lvl 9
```

Exact leaf coordinates `(inDepth(s), inPos(s))` (where the `inDepth(s)` bits of `inPos(s)` from MSB to LSB give the path from root `(0, 0)` to the leaf):

| Steps | Wire byte `s` | `inDepth(s)` | `inPos(s)` | Bit prefix |
|---|---|---|---|---|
| `Propose`, `Soft`, `Cert` | `0, 1, 2` | 2 | `0, 1, 2` | `00`, `01`, `10` |
| `Late` | `253` | 4 | `12` | `1100` |
| `Redo`, `Down` | `254, 255` | 5 | `26, 27` | `11010`, `11011` |
| `Next_0 .. Next_3` | `3 .. 6` | 6 | `56 .. 59` (`56 + j`) | `1110` \|\| 2-bit `j` |
| `Next_4 .. Next_35` | `7 .. 38` | 9 | `480 .. 511` (`480 + j - 4`) | `1111` \|\| 5-bit `j - 4` |

Because every step sits at its own independent leaf, revealing a credential for any step never exposes any other step's secret — eliminating all cross-step leakage (within a period and across recovery-pool reuse). Frequent normal steps (`Propose`, `Soft`, `Cert`) sit at depth 2, fast-recovery steps sit at depths 4–5 (keeping worst-case `Down` bundles compact), early recovery steps `Next_0..3` sit at depth 6, and deep recovery steps `Next_4..35` sit at depth 9. Every internal node position in the in-slot tree is at most `255` and encodes losslessly in `enc8(pos)`.

Outer Merkle tree internal nodes use bottom-up numbering: leaves sit at level `0` (`v_{0, i} = leaf_i`), internal nodes at level `lvl` (`1..d`) and index `pos` (`0..2^{d-lvl}-1`) hash `H("HSnd" || I || enc8(lvl) || enc64(pos) || left || right)` (109 bytes), and the root is `v_{d, 0}`. Full domain-separator table and formal security proofs are in [SECURITY.md](./SECURITY.md).

Steps 39 to 252 (next-steps beyond 35) have no leaf in the in-slot tree. Votes and bundles carrying such a step MUST be rejected in `unauthenticatedVote.wellFormed` and `unauthenticatedBundle.wellFormed`; go-algorand currently accepts every step up to 255. These steps are unreachable in practice (2^36 x 2 s is over 4,000 years), provided the timeout arithmetic does not overflow. go-algorand's `step.nextVoteRanges` (`agreement/types.go`) doubles a `time.Duration` (int64 nanoseconds) per step: `upper` wraps negative at `next_32`, about 272 years into a period, after which deadlines become negative or erratic and a node would advance through the remaining steps almost at once; around `next_54` the doubled interval wraps to exactly zero and the `% uint64(upper-lower)` in `player.go` panics. The integration MUST saturate `nextVoteRanges` (or stop advancing past `next_35`) so that the steps rejected here are genuinely unreachable.

*Alternatives considered:*

- **Balanced 64-leaf mini-tree.** Same zero cross-step leakage and 148 hashes/slot with fixed dummy leaves (or more if hashing dummies), but places every step at depth 6 — adding 128 bytes to every normal vote and stored certificate (`992` vs `864` bytes at `d = 24`), 32 bytes to every `Down` vote, and requiring 22 dummy leaves. The unbalanced 42-leaf tree keeps zero dummy leaves and puts `Propose`/`Soft`/`Cert` at depth 2, `Down` at depth 5, and `Next_0..3` at depth 6.
- **39-step hash chain + 3-leaf FR tree.** Cuts keygen to ~50 hashes/slot (~2.5x faster) and trims 32 bytes from normal votes and stored certs (`832` vs `864` bytes at `d = 24`), but introduces cross-step leakage (any higher ordered step exposes all lower ordered steps, both in-period and across recovery-pool reuse — notably `Next_0` exposing `Propose`/`Soft`/`Cert`, and period-0 votes exposing `SeedOut`) and requires up to 39 chain hashes to verify `Next_35`.
- **Hybrid (independent `Propose`/`Soft`/`Cert` + chain for `Next_0..Next_35`).** ~56 hashes/slot and the same 864-byte normal vote/cert size at `d = 24`, eliminating `Next`-to-normal and period-0 `SeedOut` leaks, but still leaks earlier `Next` steps across pool reuse and adds a third in-slot structure (chain + FR tree + top leaves). The unbalanced 42-leaf tree removes all cross-step leakage with one uniform tree structure and verifier loop for the cost of 2.5x keygen (~36 s on 8 arm64 cores at `R = 3M`).

### 4.3 Slot indexing: rounds and periods

For a key valid over `R = VoteLast - VoteFirst + 1` rounds, the protocol fixes four constants: `P` (fixed slots per round), `ρ` (target `(R x P) / M` ratio), `M_min` (minimum pool size), and `R_max` (maximum key lifetime in rounds, `2^24`; section 4.4). The tree depth `d` and pool size `M` are derived deterministically:

```
M_base = max(M_min, floor(R * P / ρ))
d      = ceil(log2(R * P + M_base))
M      = 2^d - R * P
```

The tree is therefore always a full binary tree of `2^d = R x P + M` leaves (avoiding incomplete-tree hashing edge cases):

- **Main region, R x P leaves.** Round `r`, period `p < P` uses index `(r - VoteFirst) x P + p`. These slots are used at most once.
- **Pool region, M leaves.** Any period `p >= P` uses index `R x P + (uint256(H("HSpl" || root || enc64(r) || enc64(p))) mod M)`, interpreting the 32-byte hash as a big-endian unsigned integer.

The floor `M_min` ensures short-lived keys still have multi-day stall endurance (since a stall consumes periods by wall-clock time rather than rounds). Filling `M` up to `2^d - R x P` turns unused tree capacity into extra pool endurance at zero credential-size cost; the trade-off is an up-to-2x keygen jump when `R x P + M_base` barely crosses a power of two, which keygen tooling can avoid by choosing `VoteLast` so `R x P + M_base` lands near a power of two.

Once registered, pool indices are fixed by public data, so a participant cannot choose which leaf to use. Because the mapping is many-to-one, a pool slot can be used more than once over the key's life. Reuse cannot bias selection (the value was committed before either seed existed) but it makes that participant's selection for the same step predictable to anyone who saw the earlier reveal. Hashing `root` binds pool assignments to the specific key registration, so different participants—and successive key registrations of the same participant—collide at different times.

There is no exhaustion point and no fallback rule: secrecy in recovery periods degrades gradually as the pool fills (section 5).

*Rejected alternative: sequential pool with an on-chain counter.* Indexing the pool by a running count of overflow periods avoids reuse entirely, but needs every node to agree on how many periods each past round consumed. Certificates are not unique per period: `Certificate.Authenticate` checks the step, round and proposal but not the period (go-algorand `agreement/certificate.go`), and the block header records no period (`data/bookkeeping/block.go`). Under a message delay, two periods can both reach cert quorum on the same value — for example, cert votes in period p certify the block for some nodes while arriving past `DeadlineTimeout(p)` for the rest, who next-vote the block into p+1, soft-vote it, and certify it again in p+1 (`agreement/player.go`). Different nodes can therefore hold valid certificates from different periods, so the period count is not a consensus value without recording it in the block header. A sequential pool also creates a cliff when it runs out.

### 4.4 Registration

The Merkle root (32 bytes) replaces the VRF selection key in the key registration transaction. Because `R = VoteLast - VoteFirst + 1` comes from the existing validity fields and `P`, `ρ`, `M_min` and `R_max` are protocol constants, `d` and `M` are derived deterministically with no new keyreg fields. The existing first-valid and last-valid checks and the 320-round balance lookback apply unchanged, which ensures the root is fixed before any seed it will be combined with.

**Key-validity rules.** A hash-sortition key is valid only if all of the following hold:

- `VoteLast >= 1`;
- `VoteFirst <= VoteLast`;
- `VoteLast - VoteFirst <= R_max - 1`, compared before adding 1 so that `R` cannot overflow `uint64`.

`R_max = 2^24` is a constant of this scheme, not a reference to the consensus parameter `MaxKeyregValidPeriod`. It equals `MaxKeyregValidPeriod + 1` today, but the two must not be coupled: `MaxKeyregValidPeriod` can be 0 (which disables the keyreg check, and read as a bound would allow only one-round keys), and raising it would push `d` above 26 and invalidate the `allocbound`s of section 4.7. A consensus version that enables hash sortition MUST keep `MaxKeyregValidPeriod + 1 <= R_max` (or `MaxKeyregValidPeriod == 0`), so that keyreg never accepts a key that every verifier would then reject. Changing `R_max` is a consensus change that must also update the section 4.7 limits.

Every consumer of the key MUST enforce these itself: keyreg evaluation, genesis allocation, vote verification and `verifyProposer`. Keyreg alone is not enough, because its range check is skipped when `MaxKeyregValidPeriod == 0` and genesis accounts never pass through keyreg. Without the bound, `d` is not bounded by 26, which the section 4.7 limits assume.

**One root per account.** The tree is bound to `I`, so a Merkle root cannot be shared between accounts. This differs from ECVRF, where several accounts can register the same selection key, and matters for migration tooling.

### 4.5 Evaluation and verification

To claim selection for `(r, p, s)`, the participant publishes a credential made of 32-byte fields:

- `val`: the step secret `val_{i, s}`;
- `in_sib[0 .. inDepth(s)-1]`: the `inDepth(s)` sibling digests along the in-slot authentication path from leaf `(inDepth(s), inPos(s))` up to `leaf_i` at `(0, 0)`, ordered bottom-up (`in_sib[0]` is the sibling at level `inDepth(s)`, walking up to `in_sib[inDepth(s)-1]` at level `1`);
- `path[0 .. d-1]`: the `d` outer Merkle siblings from `leaf_i` to the root, bottom-up.

**Canonical encoding.** The credential is the single byte string `val || in_sib[0..inDepth(s)-1] || path[0..d-1]` with no internal length prefixes. Its exact length is `(1 + inDepth(s) + d) x 32` bytes:

| Steps | `inDepth(s)` | Total 32-byte fields | Bytes at `d = 19` | Bytes at `d = 24` | Bytes at `d = 26` |
|---|---|---|---|---|---|
| `Propose`, `Soft`, `Cert` (`0..2`) | 2 | `3 + d` | 704 | 864 | 928 |
| `Late` (`253`) | 4 | `5 + d` | 768 | 928 | 992 |
| `Redo`, `Down` (`254, 255`) | 5 | `6 + d` | 800 | 960 | 1,024 |
| `Next_0 .. Next_3` (`3..6`) | 6 | `7 + d` | 832 | 992 | 1,056 |
| `Next_4 .. Next_35` (`7..38`) | 9 | `10 + d` | 928 | 1,088 | 1,152 |

Any other length is rejected.

The verifier runs a single uniform opening check for every valid step:

1. rejects unless the voter's key satisfies the key-validity rules of section 4.4, `VoteFirst <= r <= VoteLast`, `s` is in `{0..38, 253, 254, 255}`, and the credential has exact length `(1 + inDepth(s) + d) x 32`;
2. computes the slot index `i` from `(r, p)` and the voter's registered root (`HSpl` when `p >= P`);
3. computes `cur = H("HSsl" || I || enc64(VoteFirst) || enc64(i) || enc8(s) || val)`, then walks up `k = 0 .. inDepth(s) - 1` from `(lvl = inDepth(s), pos = inPos(s))` using `in_sib[k]` and `HSin` (placing `cur` on the left if `pos` is even and on the right if odd, hashing at parent `(lvl - 1, pos / 2)`) to obtain `leaf_i'`, then walks up `lvl = 1 .. d` from `(leaf_i', i)` using `path[lvl - 1]` and `HSnd` and checks equality with the registered root;
4. computes `out = H("HSso" || val || I || Q || enc64(r) || enc64(p) || enc8(s))`, where `Q` is the seed from round `r - 2` (the root itself is also bound to `I`, so accounts cannot share a Merkle root);
5. runs the existing stake-weighted sortition on `out`. For the `propose` step with weight `w >= 1`, proposal tie-breaking computes `min_{iter=1..w} H("HStb" || val || I || Q || enc64(r) || enc64(p) || enc8(s) || enc64(iter))` — domain-separated from `out`, matching `Credential.lowestOutput` in go-algorand so tie-breaking is not biased by selection.

Steps 1 to 3 do not involve `Q`; [SECURITY.md](./SECURITY.md) calls them `VerifyOpening`.

Secret-derivation, step-leaf, in-slot, outer-Merkle, pool, and output hashes use 8 distinct 4-byte `HS*` domain separators with fixed-length encodings ([SECURITY.md](./SECURITY.md)).

### 4.6 Seed computation

Today the proposer publishes a second VRF proof (`SeedProof`), evaluated over `"SD" || Q_{r-2}` alone and independent of the proposal credential, with `alpha = H("PS" || msgpack({addr, vrf}))` for original period 0 and `alpha = H("SD" || Q_{r-2})` otherwise. This design keeps the structure but replaces that second VRF with the period-0 propose secret already committed in slot `(r, 0)`:

- **Original period 0:** `alpha = H("PS" || msgpack({addr: I, vrf: H("HSsd" || val || I || Q_{r-2} || enc64(r))}))` (matching `abft-messages.md`'s abstract `H(I || vrf)` notation, with `vrf` encoded as a 32-byte digest rather than ECVRF's 64-byte `VrfOutput`), where `I` is the proposer's address and `val = val_{i(r,0), Propose}` is its propose-step secret for slot `(r, 0)`. No separate slot or second secret is needed.
- **Original period > 0:** unchanged; `alpha = H("SD" || Q_{r-2})`, no proposer input.
- The rule keys on the proposal's *original* period, as in go-algorand. Because `unauthenticatedProposal` is validated standalone (`verifyProposer`), its `PriorVote` is replaced by the re-proposer's vote in later periods, and resync broadcasts omit `PriorVote`, `unauthenticatedProposal` still carries the slot-`(r, 0)` `Propose` opening (`val`, its 2 in-slot siblings, and `d`-element Merkle path: `(3 + d) x 32` bytes, i.e., 864 bytes at `d = 24` and 928 bytes at `d = 26`) in place of `SeedProof` when `OriginalPeriod == 0`. Under hash-based sortition, `verifyProposer` must also read `VoteFirstValid` and `VoteLastValid` from `proposerRecord`, apply the key-validity rules of section 4.4, and run `VerifyOpening` on the slot opening. Vote verification needs the same rules: `agreement/vote.go` today skips the upper bound when `VoteLastValid == 0`.
- The opening is not malleable. `proposalValue.EncodingDigest` hashes `unauthenticatedProposal` including this field, and there is exactly one valid opening per `(key, r, 0, Propose)` unless a hash collision is found ([SECURITY.md](./SECURITY.md), Corollary 1).
- Because `Propose` sits at an independent leaf of the in-slot mini-tree, period-0 `Soft`, `Cert`, `Next`, `Late`, `Redo`, and `Down` votes never expose `val_{i(r,0), Propose}` or `SeedOut` — matching ECVRF's secrecy for unselected and silent accounts. Even so, under hash-based sortition `verifyProposer` MUST also run sortition on the opened `val` (with `Q_{r-2}` and `OriginalProposer`'s balance at `BalanceRound(r)`) and reject the proposal unless `OriginalProposer` has propose weight >= 1. The check is cheap (one `HSso` hash, possible here because the seed opening is the proposal credential, unlike ECVRF's separate `SeedProof`) and provides clean defense-in-depth against maliciously disclosed or leaked openings of unselected accounts. For accounts actually selected to propose in period 0 whose opening was broadcast, preventing a fabricated re-proposal naming them from being committed still relies on `issueSoftVote` soft-voting a re-proposal only when it equals the value that reached a next-vote quorum in the previous period (`agreement/player.go`), so that rule must be preserved.
- Re-randomisation is unchanged: the final seed hashes `alpha` with the history digest (`Q = H("PS" || msgpack({alpha, hist}))`), where `hist` is the digest of block `r - 160` in rounds with `r mod 160 < 2` and zero otherwise.

The proposer's only influence remains withholding its proposal.

### 4.7 Network message limits

Credentials are up to 14.4 times larger than an ECVRF proof, so the limits that cover them change. The measurements behind these values are in section 6.

| Limit | Today | New value |
|---|---|---|
| `network.MaxMessageLength` | 6 MiB | 10 MiB (10,485,760) |
| `VoteBundleTagMaxSize` | 6 MiB | 10 MiB (10,485,760) |
| `TopicMsgRespTagMaxSize` (`TS`, websocket block-service response) | 6 MiB | 10 MiB (10,485,760) |
| `AgreementVoteTagMaxSize`, `VotePackedTagMaxSize` | 1,228 | `UnauthenticatedVoteMaxSize()` with a credential field bounded at `(10 + 26) * 32 = 1,152` bytes: 2,220 |
| `ProposalPayloadTagMaxSize` | 5,250,618 | `TransmittedPayloadMaxSize()` with the same credential bound (`1,152` bytes) and a seed opening bounded at `(3 + 26) * 32 = 928` bytes: 5,252,378 |

- The credential and seed-opening fields MUST carry an `allocbound` equal to the byte counts above (`1,152` and `928` bytes), so that a decoder rejects an oversize field before allocating. The exact length for the key's depth and step is then enforced by the verifier (section 4.5).
- Raising `network.MaxMessageLength` does not loosen any other message type. go-algorand enforces a per-tag limit on every received message (`Tag.MaxMessageSize()` in `protocol/tags.go`, applied in `wsPeer.readLoop`; unknown tags get 0), so only the two tags raised to 10 MiB above (`VB` / `VoteBundleTagMaxSize` and `TS` / `TopicMsgRespTagMaxSize`) can use the extra room above 6 MiB (`network.MaxMessageLength` is a connection-level limit, not a tag, and `AV`/`VP`/`PP` remain below 6 MiB). Peak per-peer read buffering rises from 6 to 10 MiB.
- 10 MiB is the value `fetcherMaxBlockBytes` already allows for HTTP block fetches. It covers the largest message in section 6 — a `Down` bundle at depth 26 in which every vote is an equivocation (`8.35 MiB`), as well as an all-equivocation `Next_4..35` bundle at depth 26 (`7.49 MiB`) and a full block with a weight-1 certificate (`6.34 MiB`).
- Nodes disconnect peers that send messages above their limit. The raised limits MUST therefore ship in a release that precedes the consensus upgrade enabling hash sortition, and that upgrade MUST NOT be supported by any release still carrying the old limits.
- The vote and proposal-payload values are fixed by `TestMaxSizesCorrect` and are to be re-read from the generated msgp code at integration time; the figures here assume no other change to those types.

## 5. Parameters and endurance

A pool slot is consumed each time a period `p >= P` is entered. `DeadlineTimeout(0)` is 4 s and `DeadlineTimeout(p)` is 17 s for `p > 0`, so the fastest sustained burn depends on `P`:

- **`P >= 2`.** Reaching the pool costs at least 4 s + 17 s within a round, and every further period costs 17 s. The tables in section 5.1 use one pool slot per 17 s, about 5,080 per day. This rate needs an adversary that controls message delivery.
- **`P = 1`.** Period 1 is already in the pool. An adversary that makes period 0 fail and lets period 1 commit consumes one slot per round, roughly every 4 s + 2.8 s, about 12,700 per day.
- **Withheld blocks (stake only).** An adversary with a fraction `a` of online stake holds the lowest proposal in about a fraction `a` of periods. It can send its proposal vote but withhold the block: nodes soft-vote the value (`issueSoftVote` in `agreement/player.go` does not wait for the payload) but cannot cert-vote it, so the period fails. This consumes `a^P / (1 - a)` pool slots per round. At `a = 0.20` and `R = 3M` that is about 750,000 slots over a key's life at `P = 1`, 150,000 at `P = 2` and 30,000 at `P = 3`.

### 5.1 Pool occupancy

After `n` overflow periods, the expected fraction of pool slots touched is about `1 - e^(-n/M)`. That is also the chance that a recovery period fixed in advance lands on a touched slot.

The tables are engineering estimates of pool occupancy, not security bounds:

- They overstate exposure, and do so differently by step. Because every step in a slot has an independent secret (zero cross-step leakage), only **same-step** pool collisions apply: revealing `Next_0` on an earlier use of a pool leaf never exposes `Propose`, `Soft`, or `Cert` on a later use of that leaf. Exposure therefore requires having been selected for the *same* step on the earlier use of that pool leaf. Large-stake accounts still reveal `Next_0` (and other large-committee steps) in most recovery periods, so their `Next_0` selection is predictable on reuse, whereas `Propose` exposure (committee size 20) is far smaller — a participant's `Propose` secret on a pool leaf is exposed only if it was actually selected to propose on the earlier use of that leaf.
- They assume a period chosen in advance. Pool indices are public, so an adversary can compute which future (r, p) collide for which account and, to the extent it controls how many periods a round takes, steer towards them.
- The quantity that matters for consensus is the fraction of online stake whose selection is predictable in a given period. Section 5.2 estimates it.

Protocol-constant presets evaluated at the recommended `R = 3M` rounds (with power-of-two fill):

| Preset | P | ρ | M_min | Derived M | Leaves (2^d) | Depth | Days of worst-case stall until 10% of pool used | until 50% used |
|---|---|---|---|---|---|---|---|---|
| Lean | 1 | 12 | 2^18 | 1.19M | 4.19M | 22 | ~10 | ~65 |
| Light | 2 | 6 | 2^18 | 2.39M | 8.39M | 23 | ~50 | ~326 |
| Balanced | 3 | 6 | 2^18 | 7.78M | 16.8M | 24 | ~161 | ~1,061 |
| Heavy | 3 | 1 | 2^20 | 24.6M | 33.6M | 25 | ~509 | ~3,349 |

The Lean row uses the `P = 1` burn rate; the other rows use 17 s per slot.

Behaviour of the recommended Balanced constants (`P = 3`, `ρ = 6`, `M_min = 2^18`) across key lifetimes:

| Key lifetime (R) | Normal duration | Derived M | Leaves (2^d) | Depth | Days until 10% used | until 50% used |
|---|---|---|---|---|---|---|
| 100k (short, floor active) | ~3.3 days | 749k | 1.05M | 20 | ~16 | ~102 |
| 3M (recommended) | ~100 days | 7.78M | 16.8M | 24 | ~161 | ~1,061 |
| 16.78M (`R_max`) | ~560 days | 16.8M | 67.1M | 26 | ~348 | ~2,288 |

- The figures are cumulative over the key's life.
- A partition without quorums consumes nothing.
- `P >= 2` keeps period 1 out of the pool, which removes the one-slot-per-round burn available at `P = 1`. A larger `P` does not slow a stuck round, but each step up cuts pool use by withheld blocks by a factor of `a`. `P = 3` means the adversary must hold the lowest proposal in three consecutive periods to reach the pool.
- A participant can re-register whenever blocks are being produced; the new key takes effect after 320 rounds. Pool use is public, so node software SHOULD re-register once a key's pool use passes a small threshold such as 1%. This needs no consensus change, but does not help while a round is stuck.

### 5.2 Predictable stake and committee bounds

A same-step pool repeat lets others predict an account's selection for that step once the seed is known. An adversary can use the warning in two ways:

- **Silence** the account. Honest votes are lost, which affects **liveness**. Quorums only get harder to reach, so the safety bounds do not change.
- **Compromise** the account and its voting key. The account's stake moves to the adversary, which affects **safety** as well.

[sim/](./sim/) combines the distribution of predictable stake with the committee-failure events of *Analyzing the Real-World Security of the Algorand Blockchain* ([ePrint 2023/1344](https://eprint.iacr.org/2023/1344)). The table uses a [mainnet snapshot](./sim/mainnet-stake-2026-12-30.csv) of online stake (sourced from <https://algotables.github.io/data/stake.csv>, 30 December 2026, 1,451 accounts, scaled to 80% honest) and an adversary with 20%, the most that the specification's honest-stake assumption allows. The middle columns are at the end of a key's life under sustained withheld blocks, or at the rotation point. B.1 and A.1 are failure probabilities; smaller is better, and "no bound" means the formula cannot rule out failure.

| Design (3M-round keys unless noted) | Pool used | Next votes miss quorum | Liveness, if silenced (B.1) | Safety, if compromised (A.1) | Stuck round: days to 10% misses |
|---|---|---|---|---|---|
| Nothing predictable | 0% | 0.5% | 2^-135 | 2^-128 | - |
| `P = 2`, depth 23 | 6.3% | 65% | no bound | 2^-30 | 6 |
| `P = 2`, depth 23, rotate at 1% use | 1.0% | 7.2% | 2^-114 | 2^-56 | 6 |
| `P = 2`, depth 23, 1.5M-round keys | 1.4% | 10.8% | 2^-104 | 2^-52 | 14 |
| `P = 2`, depth 24 | 1.4% | 10.8% | 2^-104 | 2^-52 | 27 |
| **`P = 3`, depth 24 (recommended)** | **0.4%** | **2.6%** | **2^-128** | **2^-67** | **20** |
| `P = 3`, depth 25 | 0.1% | 1.1% | 2^-133 | 2^-78 | 63 |
| Two pool slots per vote (`P = 2`, depth 23) | 6.3% | 10.7% | 2^-105 | 2^-52 | 29 |
| 2x committees (`P = 2`, depth 23) | 6.3% | 68% | no bound | 2^-33 | 7 |
| 2x committees, 0.72 thresholds (`P = 2`, depth 23) | 6.3% | 11.6% | 2^-72 | 2^-21 | 28 |

- `P = 3` was chosen because it brings liveness close to the level with nothing predictable, for one constant changed, one more tree level (32 bytes) and twice the key generation of `P = 2`. `d_max` stays 26, so the limits of section 4.7 are unaffected.
- A missed quorum is a delay and a retry, not a fork, and only affects periods `p >= P`.
- **The table overstates the difference from ECVRF.** It treats large accounts as unpredictable until a slot repeats, but size already gives them away: at 20% attacker stake, the 51 largest accounts hold 81% of honest stake and are each on the `Soft` committee at least 99% of the time. An adversary that can silence or compromise accounts on demand can target them today. Counting only accounts below 99%, the recommended design gives 0.5% missed next votes, B.1 of 2^-135 and A.1 of 2^-128, the same as ECVRF. An adversary limited to the `K` best accounts per period also gains almost nothing from repeated slots: for `K = 5`, A.1 is about 2^-36 with either scheme (`mise run pooltargeted`).
- Safety under compromise is not restored by any option in the table. It is driven by single large accounts repeating, and assumes the adversary takes over every predictable account between learning the seed and the vote.
- These are estimates, not a proof. The cited analysis does not cover selections known in advance, and the table does not cover an adversary that searches for unusually bad periods. [sim/README.md](./sim/README.md) lists the assumptions.

## 6. Costs

**Key generation.** 126 hashes per slot: 42 `HSsp` + 42 `HSsl` + 41 `HSin` = 125 in-slot hashes, plus ~1 `HSnd` outer Merkle tree hash (all single-block SHA-512/256 calls, `<= 110` bytes). Measured with `openssl speed` on a 2.1 GHz Xeon, one core, 64-byte inputs: SHA-512/256 about 3.2M hashes/s, BLAKE2b about 3.8M, SHA-256 with SHA-NI about 6.1M.

| Preset (at R = 3M) | Leaves (`2^d`) | Hashes | One core, SHA-512/256 |
|---|---|---|---|
| Lean | 4.19M (`2^22`) | ~528M | ~165 s |
| Light | 8.39M (`2^23`) | ~1.06B | ~330 s (~5.5 min) |
| Balanced | 16.78M (`2^24`) | ~2.11B | ~660 s (~11 min) |
| Heavy | 33.55M (`2^25`) | ~4.23B | ~1,320 s (~22 min) |

For Balanced across lifetimes (`126 x 2^d` hashes): ~132M hashes (~41 s) at `R = 100k` (`2^20`), ~2.11B (~11 min) at `R = 3M` (`2^24`), and ~8.46B (~44 min) at `R = 16.78M` (`2^26`) on one Xeon core. The work parallelises almost linearly.

Measured with the reference implementation in [ref/](./ref/) (Go standard-library SHA-512/256, `go1.27.4 linux/arm64`, 8 cores with SHA-512 instructions): `BenchmarkSlot` runs at `13.7 µs/slot` (`0 allocs/op`). For Balanced: `16.7 s` on one core and `2.3 s` on 8 cores at `R = 100k` (`d = 20`), and `36.2 s` on 8 cores (~258 s / ~4.3 min single-core, estimated; ~8.2M hashes/s per core) at `R = 3M` (`d = 24`).

**Storage.** The 32-byte master seed, plus an optional cache of the upper tree above 1,024-leaf subtrees (~1 MiB for Balanced at `R = 3M`: 32,767 nodes × 32 B = 1 MiB − 32 B, covering the 16,384 subtree roots and 16,383 upper internal nodes so the top 14 siblings are read off without hashing). Rebuilding one 1,024-leaf subtree on demand to produce a path takes ~129,000 hashes, still tens of milliseconds (~14 ms on arm64, ~40 ms on Xeon).

**Credential size.** 32 bytes for the revealed value, `inDepth(s) x 32` bytes of in-slot sibling data (64 bytes for `Propose`/`Soft`/`Cert`, 128 bytes for `Late`, 160 bytes for `Redo`/`Down`, 192 bytes for `Next_0..3`, 288 bytes for `Next_4..35`), and `d x 32` bytes for the outer Merkle path. At depth 24 that is 864 bytes for `Propose`/`Soft`/`Cert` (including stored cert votes), 928 bytes for `Late`, 960 bytes for `Redo`/`Down`, 992 bytes for `Next_0..3`, and 1,088 bytes for `Next_4..35`; at depth 26, 928 bytes for normal votes/certs, 1,024 bytes for `Redo`/`Down`, 1,056 bytes for `Next_0..3`, and 1,152 bytes for `Next_4..35`. An ECVRF proof is 80 bytes.

**Message-size limits.** Measured against go-algorand `b0c762393` by encoding the agreement wire types with the 80-byte proof replaced by a credential ([ref/_go-algorand/](./ref/_go-algorand/), `mise run sizes`). The "Today" column is the same worst case with 80-byte proofs; its vote and all-equivocation figures are derived from the measured per-vote overheads. Bundle figures are the worst case in which every voter has weight 1, so a bundle holds as many votes as its threshold. `VoteBundleTagMaxSize` and `network.MaxMessageLength` are both 6 MiB (6,291,456 bytes).

| | Today | d = 19 | d = 24 | d = 26 |
|---|---|---|---|---|
| Largest encoded vote (`Next_4..35`; Today: `Down`) | 591 B | 1,439 B | 1,599 B | 1,663 B |
| `UnauthenticatedVoteMaxSize()` (msgp bound) | 1,228 | 1,996 | 2,156 | 2,220 |
| `TransmittedPayloadMaxSize()` (msgp bound) | 5,250,618 | +1,312 | +1,632 | +1,760 |
| Cert bundle, 1,112 votes | 0.44 MiB | 1.10 MiB | 1.27 MiB | 1.34 MiB |
| Soft bundle, 2,267 votes | 0.90 MiB | 2.25 MiB | 2.60 MiB | 2.74 MiB |
| `Next_0..3` bundle, 3,838 votes | 1.52 MiB | 4.28 MiB | 4.86 MiB | 5.10 MiB |
| `Next_4..35` bundle, 3,838 votes | 1.52 MiB | 4.63 MiB | 5.22 MiB | 5.45 MiB |
| Down bundle, 4,560 votes | 1.81 MiB | 4.94 MiB | 5.64 MiB | 5.92 MiB |
| `Next_4..35` bundle, every vote an equivocation | 3.57 MiB (derived) | 6.67 MiB | 7.26 MiB | 7.49 MiB |
| Down bundle, every vote an equivocation | 4.24 MiB (derived) | 7.37 MiB | 8.07 MiB | 8.35 MiB |
| Full block (5 MiB) plus cert bundle | 5.44 MiB | 6.10 MiB | 6.27 MiB | 6.34 MiB |

What follows from the table:

- **Single votes.** `AgreementVoteTagMaxSize` and `VotePackedTagMaxSize` are pinned by `TestMaxSizesCorrect` to the msgp bound and rise from 1,228 to at most 2,220. The msgp bound for a fixed byte array counts two bytes per element, which is why today's bound is so far above a real vote; a variable-length credential field is bounded at its length plus a 5-byte prefix.
- **Proposal payloads.** `ProposalPayloadTagMaxSize` rises by at most 1,760 bytes (to 5,252,378): the period-0 `Propose` opening (928 bytes at `d = 26`) replaces `SeedProof`, and `PriorVote` carries a credential (up to 1,152 bytes).
- **Bundles without equivocation fit** under 6 MiB at every depth. The tightest is `Down` at depth 26 (`5.92 MiB`, with `0.08 MiB` to spare), followed by `Next_4..35` at depth 26 (`5.45 MiB`).
- **Bundles with equivocation can exceed 6 MiB.** Each equivocation vote costs 558 bytes more than a plain vote (a second signature and two proposal values). `makeBundle` packs plain votes first and adds equivocation votes only to reach the threshold. A weight-1 `Down` bundle exceeds 6 MiB once it holds more than 152 equivocation votes at depth 26 (3.3% of the 4,560 threshold), 675 at depth 24 (15%), or 1,983 at depth 19 (43%). A weight-1 `Next_0..3` bundle exceeds it above 1,693 at depth 26 (44% of the 3,838 threshold), 2,133 at depth 24 (56%), or 3,234 at depth 19 (84%); `Next_4..35` exceeds it above 1,033 at depth 26 (27%), 1,473 at depth 24 (38%), or 2,573 at depth 19 (67%). Compared against expected 20% adversarial committee weight under the 80% honest-stake assumption — 1,200 votes for `Down` (`DownCommitteeSize = 6,000`) and 1,000 votes for `Next` (`NextCommitteeSize = 5,000`) — both depth-26 (`152`) and depth-24 (`675`) `Down` fall below expected adversarial weight, depth-26 `Next_4..35` (`1,033`) sits near the boundary, and depth-19 `Down` (`1,983`) plus the remaining `Next` cases exceed expected adversarial weight.
- **Block plus certificate exceeds 6 MiB at every depth** when a full block meets a weight-1 certificate. The websocket block service answers a `UniEnsBlockReq` with both in one `TS` message, limited by `TopicMsgRespTagMaxSize` and `MaxMessageLength`, both 6 MiB. The HTTP block fetcher allows 10 MiB (`fetcherMaxBlockBytes`) and is not affected. With a full block, 1.0 MiB is left for the certificate, which holds about 1,007 weight-1 votes at depth 19, 873 at depth 24 and 828 at depth 26, against a threshold of 1,112.

Section 4.7 therefore raises `network.MaxMessageLength`, `VoteBundleTagMaxSize` and `TopicMsgRespTagMaxSize` to 10 MiB. That covers every row of the table without changing the certificate format or lowering the maximum depth. Path deduplication inside bundles then becomes a bandwidth optimisation and is not needed for correctness.

All-weight-1 committees are far from typical; a typical mainnet cert bundle has about 150 distinct voters (measured below). The typical cost is bandwidth and storage, covered next.

Canonical consensus votes and certificates remain self-contained (full paths), with typical sizes reduced outside consensus:

- **Gossip (transport layer).** go-algorand already runs stateful per-peer vote compression (`network/vpack`, `VP` tag) that reduces a normal vote from ~468 bytes to ~155 bytes. `vpack`'s per-connection table can cache each sender's last outer Merkle path. When `new_path` has the same length `d` as `cached_path`, the sender compares them from the top (root) down to find their longest common suffix (at most 26 digest comparisons), sets `n` to the number of differing bottom hashes, and transmits a delta frame carrying the one-byte count `n` and `new_path[0..n-1]`; the receiver rebuilds the path as `new_path[0..n-1] ++ cached_path[n..d-1]`. Neither sender nor receiver needs the leaf index or ledger state, which keeps `vpack` a pure transport codec usable by relays forwarding other validators' votes. Full-path frames (sent on a cache miss or when `d` changes on key rotation) are distinguished from delta frames on the wire so the receiver resets its cached path and depth `d`. Costs:
  - Same slot (same round and period, a different step): `n = 0`, sending `val` plus `in_sib` and the count byte — 96 bytes + count for `Propose`/`Soft`/`Cert`, 160 bytes for `Late`, 192 bytes for `Redo`/`Down`, 224 bytes for `Next_0..3`, and 320 bytes for `Next_4..35`.
  - The next round's period-0 slot at `P = 3`: 3.5 outer path hashes on average, about 208 bytes of credential for `Propose`/`Soft`/`Cert`.
  - There is no worst-case saving. Adjacent leaves on either side of an aligned subtree boundary (for example `2^22 - 1` and `2^22`) need the full path, and pool slots are effectively random. A cache miss or a key rotation that changes `d` also falls back to a full-path frame.
  - Memory and hit rate. `vpack`'s stateful tables are fixed-size 2-way set-associative LRU tables (`network/vpack/lru_table.go`), sized by `StatefulVoteCompressionTableSize` (default 2,048 entries per peer). A path cache keyed the same way holds `d x 32` bytes per entry: about 1.6 MB per peer per direction at depth 24 and 1.7 MB at depth 26, so roughly 3 MB per connection with both encoder and decoder. A relay with a few hundred peers would need several hundred MB to about a GB for path caches. When a connection carries more distinct voters than the table holds, entries are evicted and those votes fall back to the full path, so the saving shrinks on busy relays. The table size trades memory against hit rate and should be set from measurements once the codec extension exists (section 8).
- **Stored certificates.** A typical cert bundle (~150 distinct voters) grows from ~74 KB to ~193 KB at `d = 24` (~2.6x). Today's figures are medians over 60 mainnet certificates, sampled every 5,000 rounds from 68,103,481 to 68,398,481 (December 2026): 152 votes (range 80 to 196), at 486 bytes per vote on average. The new size is calculated by replacing each 80-byte proof with an 864-byte credential. These sizes reflect today's concentrated stake and would grow if stake spread out: at 500 voters, a cert would go from ~243 KB to ~635 KB, and in the worst case without equivocation (1,112 voters with one vote each) from ~540 KB to ~1.41 MB. The figures in this paragraph are higher than the cert row in the table above because released go-algorand (5.1.2) stores 69 bytes per vote for the unused `PKSigOld` field, which the pinned commit omits. Non-archival nodes prune old rounds (~1,000 rounds retained, ~193 MB) and sync via catchpoints and State Proofs. For archival storage and range catchup, batching consecutive certificates (e.g., per 256-round State Proof interval) and deduplicating repeated upper Merkle paths per active voter recovers ~50-70% of the overhead without changing the canonical certificate format; historical cert bundles can also be pruned once superseded by State Proofs.

**Verification.** At most 10 in-slot hashes (`HSsl` + up to 9 `HSin`) plus `d` outer Merkle hashes (up to 26 `HSnd`), plus `HSso` (and `HSpl` in pool periods): 28 hashes for normal votes at `d = 24` and at most 38 hashes at `d = 26` — roughly 8–12 microseconds at the Xeon rate above. Measured with the reference implementation at depth 19 on the arm64 core: 2.7 microseconds for `Propose` and `Cert`, 3.0 for `Down`, 3.2 for `Next_0`, and 3.6 for `Next_35` — faster than a 39-step hash chain (which took 8.4 microseconds for `Next_35`). The iVRF paper reports 0.02 ms for evaluation and verification, faster than ECVRF.

## 7. Security considerations

- **Uniqueness.** The root binds one value per (slot, step). Two valid openings for the same index require a hash collision. This is uniqueness of the credential and of the outputs derived from it (sortition output, tie-break, seed input). It is not uniqueness of the proposal: a selected proposer can still sign several block payloads with one credential, and that remains the business of agreement's equivocation handling.
- **Key rotation.** Each registration uses a fresh master seed, and `VoteFirst` is bound into every secret-bearing hash (section 4.1). The ROM pseudorandomness theorem in [SECURITY.md](./SECURITY.md) covers any number of registrations per account, including ones that repeat `(I, VoteFirst)`. The QROM theorem covers overlapping registrations with distinct `VoteFirst`; for repeated `(I, VoteFirst)` it is a proof sketch. Reusing a master seed is outside it and harms only the account that does so.
- **Secrecy before reveal.** Unselected participants reveal nothing. Paths expose only hashes of neighbouring leaves.
- **Grinding at registration.** Prevented by the balance lookback, as today.
- **Step independence (no cross-step leakage).** Every step in a slot has an independent secret committed under its own leaf of the unbalanced 42-leaf in-slot mini-tree. Revealing any step's credential never exposes any other step's secret: out-of-order steps (`Cert` before `Soft`), concurrent `Propose`/`Soft` handling, period-0 votes (`Soft`/`Cert`/`Next` vs. `SeedOut`), and cross-step recovery-pool collisions (e.g., revealing `Next_0` on an earlier use of a pool leaf) all leave every other step completely unexposed. Only **same-step** recovery-pool collisions remain (section 5).
- **Predictability from pool reuse.** Estimated, not bounded, by the tables in section 5, and limited to participants who revealed the *same* step in the earlier use of that pool leaf. Section 5.2 estimates the effect: a liveness risk if predictable accounts are silenced, and a safety risk only if they are compromised.
- **Own-credential foresight.** A participant can compute its own selection for any future period of a round once the seed is known. This is also true of the current VRF.
- **Fast recovery.** The same three values are reused every 300 seconds within a period, matching current behaviour.
- **Key compromise.** A stolen master seed exposes all future selections, as a stolen VRF key does today. A ratcheting derivation could give forward secrecy at the cost of harder path generation.
- **No dangerous state.** Unlike stateful hash-based signatures, revealing the same value twice is harmless.
- **Scope.** Vote signatures remain Ed25519. Full post-quantum security needs those replaced too.

## 8. Open questions

1. **External cryptographic review of [SECURITY.md](./SECURITY.md).** Its status by part:
   - Machine-checked in Lean 4 under [formal/](./formal/) (`mise run verify`): encodings and domain separation, completeness, malicious-key uniqueness, pool isolation.
   - Complete in prose, not mechanized: ROM pseudorandomness, single-challenge QROM pseudorandomness, and the ROM half of seed-chain composition (Theorem 4). These are candidates for EasyCrypt or qrhl-tool.
   - Proof sketches: the QROM multi-challenge bound, the QROM extension to repeated key identities, and the QROM half of seed-chain composition.
2. **Consensus-level security.** The cryptographic results do not by themselves show that Algorand's agreement and seed-lookback guarantees survive. Section 5.2 estimates the effect on committee bounds, but is not a proof. A proof needs a separate argument covering predictable recovery committees after **same-step** pool reuse (weighted by stake, since large-stake accounts still reveal large-committee steps such as `Next_0` in most recovery periods; section 5) and the re-proposal rule relied on in section 4.6, under the specification's assumption of at least 80% honest online stake.
3. **Message-size limits.** Section 4.7 sets the new limits from the measurements in section 6. Open: confirmation of the two msgp-derived constants against a real go-algorand integration, and a measurement of packed (`vpack`) votes, which needs the codec extension of section 6 to exist first.
4. **Independent implementations.** [ref/](./ref/) is checked against the Lean definitions with a toy hash across 12 cases covering all 5 in-slot depths (`2, 4, 5, 6, 9`, including the `Next_3`/`Next_4` boundary) and publishes SHA-512/256 vectors in `ref/testdata/vectors.json`, including both sides of a tree-depth boundary and every in-slot depth. A second implementation checked against those vectors is still needed, as is a go-algorand integration.
5. **Transition:** running ECVRF and the hash scheme side by side across a protocol upgrade.

## 9. References

- Esgin, Ersoy, Kuchta, Loss, Sakzad, Steinfeld, Yang, Zhao. *A New Look at Blockchain Leader Election: Simple, Efficient, Sustainable and Post-Quantum.* AsiaCCS 2023. https://eprint.iacr.org/2022/993
- Algorand Specifications, agreement chapters: https://specs.algorand.co/abft/abft-overview
  - Parameters: https://specs.algorand.co/abft/abft-parameters
  - Messages and seed: https://specs.algorand.co/abft/abft-messages
  - Player state: https://specs.algorand.co/abft/abft-player-state
  - State transitions: https://specs.algorand.co/abft/abft-state-transitions
  - Seed calculation: https://specs.algorand.co/abft/non-normative/abft-nn-seed-calculation
  - Fast recovery: https://specs.algorand.co/abft/non-normative/abft-nn-fast-recovery
