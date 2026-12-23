# Hash-based sortition for Algorand: replacing the VRF with a Merkle commit-reveal scheme

**Status:** design sketch, unreviewed. 18 December 2026.

## 1. Summary

Each participant replaces its VRF selection key with a Merkle root over pre-generated secret values, one per (round, period) slot. To claim selection, the participant reveals the slot's secret with a Merkle path; the secret is hashed with the round's seed to give the sortition output. Security rests only on hash-function assumptions.

This is an instance of an **indexed VRF (iVRF)**, introduced by Esgin et al. (AsiaCCS 2023) for exactly this setting. That paper should be the formal starting point; this document works through how the idea fits Algorand's round, period and step structure, where periods are unbounded.

Recommended parameters: protocol constants `P = 2` fixed slots per round, main-to-pool ratio `ρ = 6`, and pool floor `M_min = 2^18`, with `R` derived from the key registration's validity range. The leaf count `R x P + M_base` is rounded up to a power of two `2^d`, and `M = 2^d - R x P` is the number of pool slots that remain (section 4.3). For the recommended 3,000,000-round key validity, that gives a full depth-23 tree of 2^23 (~8.39 million) leaves (~2.39 million pool slots), about two minutes of key generation on one core, a credential of roughly 0.8 KB, and no new key registration fields.

## 2. Motivation

- **Post-quantum sortition.** The scheme depends only on hash functions, not on elliptic-curve assumptions.
- **Faster verification.** A credential check is a few dozen hashes (about 20 microseconds at measured speeds).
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

For account address `I` (32 bytes), the key's first valid round `VoteFirst`, and slot index `i`:

```
top_i   = H("HScp" || K || I || enc64(VoteFirst) || enc64(i))
fr_i[j] = H("HSfp" || K || I || enc64(VoteFirst) || enc64(i) || enc8(j))   j in {Late, Redo, Down}
```

Here and in every `enc8(j)` below, `j` is the step number itself: Late = 253, Redo = 254, Down = 255 (not 0, 1, 2).

Binding `VoteFirst` separates successive keys of one account. Slot indices are relative to `VoteFirst`, so without it two registrations of the same account would use the same hash tweaks, and a reused `K` would reproduce the same secrets for different rounds. With it, registrations with different `VoteFirst` never share a tweak. Two registrations with the same `(I, VoteFirst)` are allowed. They are separated by their fresh `K`. In the random-oracle model the security bound absorbs them with a negligible loss ([SECURITY.md](./SECURITY.md), Theorem 2); the quantum random-oracle version is only a proof sketch (SECURITY.md, extension after Theorem 3, and section 8). No consensus rule forbids repeating a `VoteFirst`; one would need new ledger state, since an account record holds only its current key. Reusing `K` is what must not happen: with the same `K`, the same `VoteFirst` and a different `VoteLast`, a pool leaf of one key is a main-region leaf of the other, so a reveal under one key makes the account's own selection under the other predictable.

### 4.2 Per-slot structure: steps

Each slot covers one period and must supply a separate value for each step. All secret-derivation, in-slot, and Merkle-tree hashes are tweaked with the account address `I` and their exact position (slot index `i` and step/level index), and the four secret-bearing ones (`HScp`, `HSfp`, `HSch`, `HSfl`) also with `VoteFirst`, to eliminate both per-key and cross-account multi-target preimage loss while still fitting in a single 128-byte SHA-512/256 compression block (<= 109 bytes; max 111 bytes before padding). Binding the tree to `I` disallows sharing one Merkle root across multiple accounts.

**Ordered steps (propose, soft, cert, next_0 .. next_35)** use a hash chain of length N = 39:

```
c_N = top_i
c_k = H("HSch" || I || enc64(VoteFirst) || enc64(i) || enc8(k) || c_{k+1})   k = N-1 .. 0
```

Ordered step `s` (0-indexed: propose = 0, soft = 1, cert = 2, next_j = 3 + j, used in `enc8(s)` for `HSso`/`HStb`) reveals chain value `c_k` at 1-indexed position `k = s + 1` (propose = 1, soft = 2, cert = 3, next_j = 4 + j). A verifier hashes `k` times to reach `c_0`. Revealing `c_k` exposes only lower-numbered (earlier) steps, never later ones.

**Fast-recovery steps** must not sit on the chain: they fire every 300 seconds, interleaved with next-steps, so a chain position above the next-steps would expose all of them. They get three independent values instead.

The slot's leaf commits to both:

```
fl_i[j]   = H("HSfl" || I || enc64(VoteFirst) || enc64(i) || enc8(j) || fr_i[j])   j in {Late, Redo, Down}
f1_i      = H("HSf1" || I || enc64(i) || fl_i[Redo] || fl_i[Down])
fr_root_i = H("HSf2" || I || enc64(i) || fl_i[Late] || f1_i)
leaf_i    = H("HSsl" || I || enc64(i) || c_0 || fr_root_i)
```

Internal nodes at level `lvl` (`1..d`) and index `pos` hash `H("HSnd" || I || enc8(lvl) || enc64(pos) || left || right)`. Full domain-separator table and formal security proofs are in [SECURITY.md](./SECURITY.md).

Steps 39 to 252 (next-steps beyond 35) have no chain position. Votes and bundles carrying such a step MUST be rejected in `unauthenticatedVote.wellFormed` and `unauthenticatedBundle.wellFormed`; go-algorand currently accepts every step up to 255. These steps are unreachable in practice (2^36 x 2 s is over 4,000 years), provided the timeout arithmetic does not overflow. go-algorand's `step.nextVoteRanges` (`agreement/types.go`) doubles a `time.Duration` (int64 nanoseconds) per step: `upper` wraps negative at `next_32`, about 272 years into a period, after which deadlines become negative or erratic and a node would advance through the remaining steps almost at once; around `next_54` the doubled interval wraps to exactly zero and the `% uint64(upper-lower)` in `player.go` panics. The integration MUST saturate `nextVoteRanges` (or stop advancing past `next_35`) so that the steps rejected here are genuinely unreachable.

*Alternatives considered:*

- **Hybrid (independent `propose`/`soft`/`cert` + chain for `next_0..next_35`).** Placing `propose`, `soft`, and `cert` as three independent leaves at depth 2 of the slot eliminates `next`-to-normal cross-step leakage (both in-flight and across pool reuse) for +32 bytes on normal votes and stored certs (832 bytes at depth 23) and ~12% more keygen work (~56 vs 50 hashes/slot). Not chosen as the default because it adds a third in-slot structure and costs 32 bytes on every normal vote/cert for a leak that `step <= cert` already makes negligible.
- **Full 42-leaf mini-tree (rejected).** Removes all cross-step leakage, but each leaf needs a secret-derivation hash, a leaf hash, and ~1 internal hash (~126 hashes/slot, ~2.5x keygen) and 6 in-slot siblings (+160 bytes on every normal vote and stored cert, 960 bytes at depth 23).

### 4.3 Slot indexing: rounds and periods

For a key valid over `R = VoteLast - VoteFirst + 1` rounds, the protocol fixes four constants: `P` (fixed slots per round), `ρ` (target `(R x P) / M` ratio), `M_min` (minimum pool size), and `R_max` (maximum key lifetime in rounds, `2^24`; section 4.4). The tree depth `d` and pool size `M` are derived deterministically:

```
M_base = max(M_min, floor(R * P / ρ))
d      = ceil(log2(R * P + M_base))
M      = 2^d - R * P
```

The tree is therefore always a full binary tree of `2^d = R x P + M` leaves (avoiding incomplete-tree hashing edge cases):

- **Main region, R x P leaves.** Round `r`, period `p < P` uses index `(r - VoteFirst) x P + p`. These slots are used at most once.
- **Pool region, M leaves.** Any period `p >= P` uses index `R x P + (uint256(H("HSpl" || address || enc64(r) || enc64(p))) mod M)`, interpreting the 32-byte hash as a big-endian unsigned integer.

The floor `M_min` ensures short-lived keys still have multi-day stall endurance (since a stall consumes periods by wall-clock time rather than rounds). Filling `M` up to `2^d - R x P` turns unused tree capacity into extra pool endurance at zero credential-size cost; the trade-off is an up-to-2x keygen jump when `R x P + M_base` barely crosses a power of two, which keygen tooling can avoid by choosing `VoteLast` so `R x P + M_base` lands near a power of two.

Pool indices are fixed by public data, so a participant cannot choose which leaf to use. Because the mapping is many-to-one, a pool slot can be used more than once over the key's life. Reuse cannot bias selection (the value was committed before either seed existed) but it makes that participant's selection predictable to anyone who saw the earlier reveal. Including the address means different participants collide at different times.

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

To claim selection for (r, p, s), the participant publishes a credential made of 32-byte fields:

- `val`: the step value (`c_k` or `fr_i[j]`);
- `sib_in`: the sibling data inside the slot, in this order:

| Step | `sib_in` | Fields |
|---|---|---|
| ordered (0..38) | `fr_root_i` | 1 |
| Late | `f1_i`, `c_0` | 2 |
| Redo | `fl_i[Down]`, `fl_i[Late]`, `c_0` | 3 |
| Down | `fl_i[Redo]`, `fl_i[Late]`, `c_0` | 3 |

- `path`: the `d` Merkle siblings from `leaf_i` to the root, bottom-up.

**Canonical encoding.** The credential is the single byte string `val || sib_in || path` with no internal length prefixes. Its length is exactly `(2 + d) x 32` bytes for ordered steps, `(3 + d) x 32` for Late, and `(4 + d) x 32` for Redo and Down. Any other length is rejected.

The verifier:

1. rejects unless the voter's key satisfies the key-validity rules of section 4.4, `VoteFirst <= r <= VoteLast`, `s` is in `{0..38, 253, 254, 255}`, and the credential has the exact length for `(s, d)`;
2. computes the slot index from (r, p) and the voter's address;
3. recomputes `leaf_i` from the revealed value and checks the path against the registered root;
4. computes `out = H("HSso" || value || address || Q || enc64(r) || enc64(p) || enc8(s))`, where `Q` is the seed from round r - 2 (the root itself is also bound to `address`, so accounts cannot share a Merkle root);
5. runs the existing stake-weighted sortition on `out`. For the `propose` step with weight `w >= 1`, proposal tie-breaking computes `min_{iter=1..w} H("HStb" || value || address || Q || enc64(r) || enc64(p) || enc8(s) || enc64(iter))` — domain-separated from `out`, matching `Credential.lowestOutput` in go-algorand so tie-breaking is not biased by selection.

Steps 1 to 3 do not involve `Q`; [SECURITY.md](./SECURITY.md) calls them `VerifyOpening`.

Leaf, chain and internal-node hashes use distinct 4-byte `HS*` domain separators with fixed-length encodings ([SECURITY.md](./SECURITY.md)).

### 4.6 Seed computation

Today the proposer publishes a second VRF proof (`SeedProof`), evaluated over `"SD" || Q_{r-2}` alone and independent of the proposal credential, with `alpha = H("PS" || msgpack({addr, vrf}))` for original period 0 and `alpha = H("SD" || Q_{r-2})` otherwise. This design keeps the structure but replaces that second VRF with the period-0 propose secret already committed in slot (r, 0):

- **Original period 0:** `alpha = H("PS" || msgpack({addr: I, vrf: H("HSsd" || c_1 || I || Q_{r-2} || enc64(r))}))` (matching `abft-messages.md`'s abstract `H(I || vrf)` notation, with `vrf` encoded as a 32-byte digest rather than ECVRF's 64-byte `VrfOutput`), where `I` is the proposer's address and `c_1` is its propose-step value for slot (r, 0). No separate slot or second secret is needed.
- **Original period > 0:** unchanged; `alpha = H("SD" || Q_{r-2})`, no proposer input.
- The rule keys on the proposal's *original* period, as in go-algorand. Because `unauthenticatedProposal` is validated standalone (`verifyProposer`), its `PriorVote` is replaced by the re-proposer's vote in later periods, and resync broadcasts omit `PriorVote`, `unauthenticatedProposal` still carries the slot-(r, 0) opening (`c_1`, its in-slot sibling, and Merkle path) in place of `SeedProof` when `OriginalPeriod == 0`. Under hash-based sortition, `verifyProposer` must also read `VoteFirstValid` and `VoteLastValid` from `proposerRecord`, apply the key-validity rules of section 4.4, and run `VerifyOpening` on the slot opening. Vote verification needs the same rules: `agreement/vote.go` today skips the upper bound when `VoteLastValid == 0`.
- The opening is not malleable. `proposalValue.EncodingDigest` hashes `unauthenticatedProposal` including this field, and there is exactly one valid opening per (key, r, 0) unless a hash collision is found ([SECURITY.md](./SECURITY.md), Corollary 1).
- A re-proposal's seed input still rests on an agreement rule, not on `verifyProposer` alone. Today, `verifyProposer` does not check that `OriginalProposer` was selected in period 0, and under this scheme the slot-(r, 0) opening of any account that cast an ordered-step vote in period 0 is public. Under hash-based sortition, `verifyProposer` MUST run sortition on the opened `c_1` (with `Q_{r-2}` and `OriginalProposer`'s balance at `BalanceRound(r)`) and reject the proposal unless `OriginalProposer` has propose weight >= 1. Under ECVRF a fabricated seed input needs the account's VRF key; here it needs only an opening that is public for every account that voted in period 0, so without this check any period-0 voter could be named. The check is cheap and possible here because the seed opening is the proposal credential, which is not true of ECVRF's separate `SeedProof`. It narrows fabrication to accounts actually selected to propose in period 0; preventing a fabricated re-proposal naming one of those selected accounts from being committed still relies on `issueSoftVote` soft-voting a re-proposal only when it equals the value that reached a next-vote quorum in the previous period (`agreement/player.go`), so that rule must be preserved.
- Re-randomisation is unchanged: the final seed hashes `alpha` with the history digest (`Q = H("PS" || msgpack({alpha, hist}))`), where `hist` is the digest of block r - 160 in rounds with `r mod 160 < 2` and zero otherwise.

The proposer's only influence remains withholding its proposal.

### 4.7 Network message limits

Credentials are up to twelve times larger than an ECVRF proof, so the limits that cover them change. The measurements behind these values are in section 6.

| Limit | Today | New value |
|---|---|---|
| `network.MaxMessageLength` | 6 MiB | 10 MiB (10,485,760) |
| `VoteBundleTagMaxSize` | 6 MiB | 10 MiB (10,485,760) |
| `TopicMsgRespTagMaxSize` (`TS`, websocket block-service response) | 6 MiB | 10 MiB (10,485,760) |
| `AgreementVoteTagMaxSize`, `VotePackedTagMaxSize` | 1,228 | `UnauthenticatedVoteMaxSize()` with a credential field bounded at `(4 + 26) * 32 = 960` bytes: 2,028 |
| `ProposalPayloadTagMaxSize` | 5,250,618 | `TransmittedPayloadMaxSize()` with the same credential bound and a seed opening bounded at `(2 + 26) * 32 = 896` bytes: 5,252,154 |

- The credential and seed-opening fields MUST carry an `allocbound` equal to the byte counts above, so that a decoder rejects an oversize field before allocating. The exact length for the key's depth is then enforced by the verifier (section 4.5).
- Raising `network.MaxMessageLength` does not loosen any other message type. go-algorand enforces a per-tag limit on every received message (`Tag.MaxMessageSize()` in `protocol/tags.go`, applied in `wsPeer.readLoop`; unknown tags get 0), so only the two tags raised to 10 MiB above (`VB` / `VoteBundleTagMaxSize` and `TS` / `TopicMsgRespTagMaxSize`) can use the extra room above 6 MiB (`network.MaxMessageLength` is a connection-level limit, not a tag, and `AV`/`VP`/`PP` remain below 6 MiB). Peak per-peer read buffering rises from 6 to 10 MiB.
- 10 MiB is the value `fetcherMaxBlockBytes` already allows for HTTP block fetches. It covers the largest message in section 6, a Down bundle at depth 26 in which every vote is an equivocation (8.07 MiB), and a full block with a weight-1 certificate (6.31 MiB).
- Nodes disconnect peers that send messages above their limit. The raised limits MUST therefore ship in a release that precedes the consensus upgrade enabling hash sortition, and that upgrade MUST NOT be supported by any release still carrying the old limits.
- The vote and proposal-payload values are fixed by `TestMaxSizesCorrect` and are to be re-read from the generated msgp code at integration time; the figures here assume no other change to those types.

## 5. Parameters and endurance

A pool slot is consumed each time a period `p >= P` is entered. `DeadlineTimeout(0)` is 4 s and `DeadlineTimeout(p)` is 17 s for `p > 0`, so the fastest sustained burn depends on `P`:

- **`P >= 2`.** Reaching the pool costs 4 s + 17 s within a round, and every further period costs 17 s. The tables use one pool slot per 17 s, about 5,080 per day.
- **`P = 1`.** Period 1 is already in the pool. An adversary that makes period 0 fail and lets period 1 commit consumes one slot per round, roughly every 4 s + 2.8 s, about 12,700 per day.

After `n` overflow periods, the expected fraction of pool slots touched is about `1 - e^(-n/M)`. That is also the chance that a recovery period fixed in advance lands on a touched slot.

The tables are engineering estimates of pool occupancy, not security bounds:

- They overstate exposure for small accounts. A touched slot is predictable only for a participant that revealed a step value there, which requires having been selected in the earlier period. They do not overstate it much for large-stake accounts: an account holding a large share of stake is selected for next-votes in almost every period, so it reveals in nearly every pool slot it touches. Because any next-step reveal also exposes the slot's propose value (section 7, chain ordering leak), predictable proposers after pool reuse are concentrated among the highest-stake accounts, which are also the likeliest proposers.
- They assume a period chosen in advance. Pool indices are public, so an adversary can compute which future (r, p) collide for which account and, to the extent it controls how many periods a round takes, steer towards them.
- The quantity that matters for consensus is the fraction of online stake whose selection is predictable in a given period. That is not analysed here (section 8).

Protocol-constant presets evaluated at the recommended `R = 3M` rounds (with power-of-two fill):

| Preset | P | ρ | M_min | Derived M | Leaves (2^d) | Depth | Days of worst-case stall until 10% of pool used | until 50% used |
|---|---|---|---|---|---|---|---|---|
| Lean | 1 | 12 | 2^18 | 1.19M | 4.19M | 22 | ~10 | ~65 |
| Balanced | 2 | 6 | 2^18 | 2.39M | 8.39M | 23 | ~50 | ~326 |
| Heavy | 2 | 2 | 2^20 | 10.8M | 16.8M | 24 | ~223 | ~1,470 |

The Lean row uses the `P = 1` burn rate; the other rows use 17 s per slot.

Behaviour of the recommended Balanced constants (`P = 2`, `ρ = 6`, `M_min = 2^18`) across key lifetimes:

| Key lifetime (R) | Normal duration | Derived M | Leaves (2^d) | Depth | Days until 10% used | until 50% used |
|---|---|---|---|---|---|---|
| 100k (short, floor active) | ~3.3 days | 324k | 524k | 19 | ~7 | ~44 |
| 3M (recommended) | ~100 days | 2.39M | 8.39M | 23 | ~50 | ~326 |
| 16.78M (`R_max`) | ~560 days | 33.6M | 67.1M | 26 | ~696 | ~4,576 |

- The figures are cumulative over the key's life.
- A partition without quorums consumes nothing.
- `P >= 2` keeps period 1 out of the pool, which removes the one-slot-per-round burn available at `P = 1`. Beyond that, a larger `P` adds index stability for the first retries, not endurance.
- A participant can re-register whenever blocks are being produced; the new key takes effect after 320 rounds.

## 6. Costs

**Key generation.** About 50 hashes per slot (chain, fast-recovery values, leaf, tree node). Measured with `openssl speed` on a 2.1 GHz Xeon, one core, 64-byte inputs: SHA-512/256 about 3.2M hashes/s, BLAKE2b about 3.8M, SHA-256 with SHA-NI about 6.1M.

| Preset (at R = 3M) | Hashes | One core, SHA-512/256 |
|---|---|---|
| Lean | ~210M | ~65 s |
| Balanced | ~420M | ~130 s |
| Heavy | ~840M | ~260 s |

For Balanced across lifetimes: ~8 s at `R = 100k`, ~130 s at `R = 3M`, ~17.5 min at `R = 16.78M` on one core. The work parallelises almost linearly.

Measured with the reference implementation in [ref/](./ref/) (Go standard-library SHA-512/256, Apple arm64 core with SHA-512 instructions), Balanced: 4.2 s at `R = 100k` and 64 s at `R = 3M` on one core, 9.3 s at `R = 3M` on eight cores. That is about 6.5M hashes/s per core, twice the Xeon estimate above.

**Storage.** The 32-byte master seed, plus an optional cache of subtree roots (256 KB for Balanced at `R = 3M` with 1,024-leaf subtrees). Rebuilding one subtree to produce a path takes on the order of 50,000 hashes, tens of milliseconds.

**Credential size.** 32 bytes for the revealed value, 32 bytes of in-slot sibling data for ordered steps (64 bytes for Late, 96 bytes for Redo and Down), and 32 bytes per tree level. At depth 23 that is 800 bytes for ordered steps (including stored cert votes) and 864 bytes for Redo and Down; at depth 26, 896 and 960 bytes. An ECVRF proof is 80 bytes.

**Message-size limits.** Measured against go-algorand `b0c762393` by encoding the agreement wire types with the 80-byte proof replaced by a credential ([ref/_go-algorand/](./ref/_go-algorand/), `mise run sizes`). The "Today" column is the same worst case with 80-byte proofs; its vote and all-equivocation figures are derived from the measured per-vote overheads. Bundle figures are the worst case in which every voter has weight 1, so a bundle holds as many votes as its threshold. `VoteBundleTagMaxSize` and `network.MaxMessageLength` are both 6 MiB (6,291,456 bytes).

| | Today | d = 19 | d = 23 | d = 26 |
|---|---|---|---|---|
| Largest encoded vote (Down) | 591 B | 1,248 B | 1,376 B | 1,472 B |
| `UnauthenticatedVoteMaxSize()` (msgp bound) | 1,228 | 1,804 | 1,932 | 2,028 |
| `TransmittedPayloadMaxSize()` (msgp bound) | 5,250,618 | +1,088 | +1,344 | +1,536 |
| Cert bundle, 1,112 votes | 0.44 MiB | 1.07 MiB | 1.21 MiB | 1.31 MiB |
| Soft bundle, 2,267 votes | 0.90 MiB | 2.18 MiB | 2.46 MiB | 2.67 MiB |
| Next bundle, 3,838 votes | 1.52 MiB | 3.69 MiB | 4.16 MiB | 4.51 MiB |
| Down bundle, 4,560 votes | 1.81 MiB | 4.67 MiB | 5.22 MiB | 5.64 MiB |
| Down bundle, every vote an equivocation | 4.24 MiB (derived) | 7.09 MiB | 7.65 MiB | 8.07 MiB |
| Full block (5 MiB) plus cert bundle | 5.44 MiB | 6.07 MiB | 6.21 MiB | 6.31 MiB |

What follows from the table:

- **Single votes.** `AgreementVoteTagMaxSize` and `VotePackedTagMaxSize` are pinned by `TestMaxSizesCorrect` to the msgp bound and rise from 1,228 to at most 2,028. The msgp bound for a fixed byte array counts two bytes per element, which is why today's bound is so far above a real vote; a variable-length credential field is bounded at its length plus a 5-byte prefix.
- **Proposal payloads.** `ProposalPayloadTagMaxSize` rises by at most 1,536 bytes: the period-0 opening replaces `SeedProof`, and `PriorVote` carries a credential.
- **Bundles without equivocation fit** under 6 MiB at every depth. The tightest is Down at depth 26, with 0.36 MiB to spare.
- **Bundles with equivocation can exceed 6 MiB.** Each equivocation vote costs 558 bytes more than a plain vote (a second signature and two proposal values). `makeBundle` packs plain votes first and adds equivocation votes only to reach the threshold. A weight-1 Down bundle exceeds the limit once it holds more than 675 equivocation votes at depth 26 (15% of the threshold), 1,460 at depth 23 (32%), or 2,506 at depth 19 (55%). A weight-1 Next bundle exceeds it above 2,793 at depth 26 and never at depth 19. Under the 80% honest-stake assumption the depth-23 and depth-19 cases need more equivocating weight than the adversary is expected to hold; the depth-26 Down case does not.
- **Block plus certificate exceeds 6 MiB at every depth** when a full block meets a weight-1 certificate. The websocket block service answers a `UniEnsBlockReq` with both in one `TS` message, limited by `TopicMsgRespTagMaxSize` and `MaxMessageLength`, both 6 MiB. The HTTP block fetcher allows 10 MiB (`fetcherMaxBlockBytes`) and is not affected. With a full block, 1.0 MiB is left for the certificate, which holds about 1,039 weight-1 votes at depth 19, 922 at depth 23 and 850 at depth 26, against a threshold of 1,112.

Section 4.7 therefore raises `network.MaxMessageLength`, `VoteBundleTagMaxSize` and `TopicMsgRespTagMaxSize` to 10 MiB. That covers every row of the table without changing the certificate format or lowering the maximum depth. Path deduplication inside bundles then becomes a bandwidth optimisation and is not needed for correctness.

All-weight-1 committees are far from typical; a typical bundle has about 500 distinct voters. The typical cost is bandwidth and storage, covered next.

Canonical consensus votes and certificates remain self-contained (full paths), with typical sizes reduced outside consensus:

- **Gossip (transport layer).** go-algorand already runs stateful per-peer vote compression (`network/vpack`, `VP` tag) that reduces a normal vote from ~468 bytes to ~155 bytes. `vpack`'s per-connection table can cache each sender's last path. When `new_path` has the same length `d` as `cached_path`, the sender compares them from the top (root) down to find their longest common suffix (at most 26 digest comparisons), sets `n` to the number of differing bottom hashes, and transmits a delta frame carrying the one-byte count `n` and `new_path[0..n-1]`; the receiver rebuilds the path as `new_path[0..n-1] ++ cached_path[n..d-1]`. Neither sender nor receiver needs the leaf index or ledger state, which keeps `vpack` a pure transport codec usable by relays forwarding other validators' votes. Full-path frames (sent on a cache miss or when `d` changes on key rotation) are distinguished from delta frames on the wire so the receiver resets its cached path and depth `d`. Costs:
  - Same slot (same round and period, a different step): `n = 0`, so 64 bytes of credential plus the count.
  - The next round's period-0 slot at `P = 2`: three path hashes on average, about 160 bytes of credential.
  - There is no worst-case saving. Adjacent leaves on either side of an aligned subtree boundary (for example `2^22 - 1` and `2^22`) need the full path, and pool slots are effectively random. A cache miss or a key rotation that changes `d` also falls back to a full-path frame.
  - Memory and hit rate. `vpack`'s stateful tables are fixed-size 2-way set-associative LRU tables (`network/vpack/lru_table.go`), sized by `StatefulVoteCompressionTableSize` (default 2,048 entries per peer). A path cache keyed the same way holds `d x 32` bytes per entry: about 1.5 MB per peer per direction at depth 23 and 1.7 MB at depth 26, so roughly 3 MB per connection with both encoder and decoder. A relay with a few hundred peers would need several hundred MB to about a GB for path caches. When a connection carries more distinct voters than the table holds, entries are evicted and those votes fall back to the full path, so the saving shrinks on busy relays. The table size trades memory against hit rate and should be set from measurements once the codec extension exists (section 8).
- **Stored certificates.** A typical cert bundle (~500 distinct voters) grows from ~190 KB to ~550 KB (~2.9x). Non-archival nodes prune old rounds (~1,000 rounds retained, ~550 MB) and sync via catchpoints and State Proofs. For archival storage and range catchup, batching consecutive certificates (e.g., per 256-round State Proof interval) and deduplicating repeated upper Merkle paths per active voter recovers ~50-70% of the overhead without changing the canonical certificate format; historical cert bundles can also be pruned once superseded by State Proofs.

**Verification.** At most about 40 chain hashes plus about 25 tree hashes: roughly 20 microseconds at the Xeon rate above. Measured with the reference implementation at depth 19 on the arm64 core: 3.2 microseconds for a proposal credential, 3.4 for cert, 3.3 for Down, and 8.4 for `next_35`, the longest chain. The iVRF paper reports 0.02 ms for evaluation and verification, faster than ECVRF.

## 7. Security considerations

- **Uniqueness.** The root binds one value per (slot, step). Two valid openings for the same index require a hash collision. This is uniqueness of the credential and of the outputs derived from it (sortition output, tie-break, seed input). It is not uniqueness of the proposal: a selected proposer can still sign several block payloads with one credential, and that remains the business of agreement's equivocation handling.
- **Key rotation.** Each registration uses a fresh master seed, and `VoteFirst` is bound into every secret-bearing hash (section 4.1). The ROM pseudorandomness theorem in [SECURITY.md](./SECURITY.md) covers any number of registrations per account, including ones that repeat `(I, VoteFirst)`. The QROM theorem covers overlapping registrations with distinct `VoteFirst`; for repeated `(I, VoteFirst)` it is a proof sketch. Reusing a master seed is outside it and harms only the account that does so.
- **Secrecy before reveal.** Unselected participants reveal nothing. Paths expose only hashes of neighbouring leaves.
- **Grinding at registration.** Prevented by the balance lookback, as today.
- **Predictability from pool reuse.** Estimated, not bounded, by the tables in section 5, and limited to participants who revealed in the earlier use.
- **Own-credential foresight.** A participant can compute its own selection for any future period of a round once the seed is known. This is also true of the current VRF.
- **Chain ordering leak.** Revealing a higher ordered step value exposes lower-numbered steps for the same period. Both the spec (`abft-broadcast-rules.md`) and go-algorand (`agreement/player.go`) only cast cert votes while `step <= cert`, so an honest participant never casts a cert vote after entering `next_0` (within-period `next`-to-`cert` exposure is limited to identifying a cert selection while an already-sent cert vote is still in flight). Conversely, an honest node *can* cast `cert` (`k = 3`) before `soft` (`k = 2`) if it observes a `soft` quorum bundle before `FilterTimeout(p)` fires (`player.go` keeps `step = soft <= cert` without advancing `step` in `issueCertVote`), and `propose`/`soft` run on separate goroutines (`pseudonode.go`); this is benign because `issueCertVote` only triggers after a `soft` quorum bundle already exists for that period. On a pool-slot collision, revealing `next_0` on the earlier use also exposes `propose`/`soft`/`cert` for that slot even if the participant was not selected for them the first time. Pool reuse is rare per slot, but the exposure is stake-weighted: large-stake accounts reveal next-step values in most recovery periods and are the likeliest proposers, so after reuse it is mostly their proposer selection that becomes predictable (section 5). Mitigated for normal steps by the hybrid alternative or removed entirely by a full mini-tree.
- **Fast recovery.** The same three values are reused every 300 seconds within a period, matching current behaviour.
- **Key compromise.** A stolen master seed exposes all future selections, as a stolen VRF key does today. A ratcheting derivation could give forward secrecy at the cost of harder path generation.
- **No dangerous state.** Unlike stateful hash-based signatures, revealing the same value twice is harmless.
- **Scope.** Vote signatures remain Ed25519. Full post-quantum security needs those replaced too.

## 8. Open questions

1. **External cryptographic review of [SECURITY.md](./SECURITY.md).** Its status by part:
   - Machine-checked in Lean 4 under [formal/](./formal/) (`mise run verify`): encodings and domain separation, completeness, malicious-key uniqueness, pool isolation.
   - Complete in prose, not mechanized: ROM pseudorandomness and single-challenge QROM pseudorandomness. These are candidates for EasyCrypt or qrhl-tool.
   - Proof sketches: the QROM multi-challenge bound and the QROM half of seed-chain composition.
2. **Consensus-level security.** The cryptographic results do not by themselves show that Algorand's agreement and seed-lookback guarantees survive. That needs a separate argument covering predictable recovery committees after pool reuse (weighted by stake, since large-stake accounts reveal in most recovery periods and so make up most of the predictable proposers; section 5), the chain-ordering leak, and the re-proposal rule relied on in section 4.6, under the specification's assumption of at least 80% honest online stake.
3. **Message-size limits.** Section 4.7 sets the new limits from the measurements in section 6. Open: confirmation of the two msgp-derived constants against a real go-algorand integration, and a measurement of packed (`vpack`) votes, which needs the codec extension of section 6 to exist first.
4. **Independent implementations.** [ref/](./ref/) is checked against the Lean definitions with a toy hash and publishes SHA-512/256 vectors in `ref/testdata/vectors.json`, including both sides of a tree-depth boundary and every fast-recovery opening. A second implementation checked against those vectors is still needed, as is a go-algorand integration.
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
