# Hash-based sortition for Algorand: replacing the VRF with a Merkle commit-reveal scheme

**Status:** design sketch, unreviewed. 18 December 2026.

## 1. Summary

Each participant replaces its VRF selection key with a Merkle root over pre-generated secret values, one per (round, period) slot. To claim selection, the participant reveals the slot's secret with a Merkle path; the secret is hashed with the round's seed to give the sortition output. Security rests only on hash-function assumptions.

This is an instance of an **indexed VRF (iVRF)**, introduced by Esgin et al. (AsiaCCS 2023) for exactly this setting. That paper should be the formal starting point; this document works through how the idea fits Algorand's round, period and step structure, where periods are unbounded.

Recommended parameters: protocol constants `P = 2` fixed slots per round, main-to-pool ratio `k = 6`, and pool floor `M_min = 2^18`, with `R` derived from the key registration's validity range and `M` filled up to the next power of two. For the recommended 3,000,000-round key validity, that gives a full depth-23 tree of 2^23 (~8.39 million) leaves (~2.39 million pool slots), about two minutes of key generation on one core, a credential of roughly 0.8 KB, and no new key registration fields.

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
| Next-step timeouts double: `next_0` fires at `DeadlineTimeout(p)`; `next_j` (j >= 1) fires in `[DeadlineTimeout(p) + (2^j - 1) lambda, DeadlineTimeout(p) + (2^(j+1) - 1) lambda)` (spec text: `DeadlineTimeout(p) + 2^s lambda + u`) | lambda = 2 s | About 36 next-steps span thousands of years |
| A new period begins on a quorum (a bundle after Cert in p-1, a soft bundle in p, or in go-algorand a future-period cert bundle without the payload) | | A partition with no quorum does not consume periods |
| DeadlineTimeout(p) for p > 0 | 17 s | Estimated ceiling of about 5,080 periods per day under attack |
| Fast recovery repeats every lambda_f on the same (r, p, step) | 300 s | Recovery committees are already re-selected with the same credential |
| Seed lookback, refresh interval, balance lookback | 2, 80, 320 rounds | Keys registered through the normal path are fixed before the seed is known |
| Seed takes proposer input only if the proposal's *original* period is 0 | | Only the period-0 proposer contributes a reveal to the seed; a period-0 block re-proposed in a later period still carries it |
| Committee sizes | Propose 20; Soft 2,990; Cert 1,500; Next 5,000; Late 500; Redo 2,400; Down 6,000 | Credential size matters most in recovery |
| Sortition output | `H("CR" \|\| msgpack({v: VRF(sk, "AS" \|\| msgpack(selector)), m: address}))` (domain-separated since v16), selector = (seed of r - 2, r, p, s); proposal tie-breaking hashes the same struct with counter `i = 1..weight` | The address is hashed in so that accounts sharing a key are not selected together; tie-breaking must be domain-separated from weight selection |
| Seed contribution | A second VRF proof (`SeedProof`) over `"SD" \|\| Q_{r-2}` alone; `alpha = H("PS" \|\| msgpack({addr, vrf}))` for p = 0 or `H("SD" \|\| Q_{r-2})` for p > 0; final `Q = H("PS" \|\| msgpack({alpha, hist}))` | Separate from the proposal credential today |
| ECVRF sizes | proof 80 bytes, output 64 bytes, public key 32 bytes | |
| Key validity | `MaxKeyregValidPeriod` = 16,777,215 rounds (go-algorand enforces `VoteLast - VoteFirst <= 16,777,215`; spec writes `<`); recommended maximum 3,000,000 rounds | |

Sources: `abft-parameters.md`, `abft-messages.md`, `abft-player-state.md`, `abft-state-transitions.md`, `abft-broadcast-rules.md`, `keys-vrf.md`, `ledger-parameters.md`, `ledger-txn-keyreg.md`; go-algorand `agreement/types.go`, `agreement/selector.go`, `agreement/proposal.go`, `agreement/player.go`, `agreement/vote.go`, `agreement/bundle.go`, `data/committee/credential.go`, `data/transactions/keyreg.go`, `crypto/vrf.go`, `config/consensus.go`.

## 4. Construction

### 4.1 Slot secrets

The participant holds a 32-byte master seed `K`. Every secret is derived from it, so nothing else needs to be stored.

For account address `I` (32 bytes) and slot index `i`:

```
top_i   = H("HScp" || K || I || enc64(i))
fr_i[j] = H("HSfp" || K || I || enc64(i) || enc8(j))   j in {Late, Redo, Down}
```

### 4.2 Per-slot structure: steps

Each slot covers one period and must supply a separate value for each step. All secret-derivation, in-slot, and Merkle-tree hashes are tweaked with the account address `I` and their exact position (slot index `i` and step/level index) to eliminate both per-key and cross-account multi-target preimage loss while still fitting in a single 128-byte SHA-512/256 compression block (<= 109 bytes; max 111 bytes before padding). Binding the tree to `I` disallows sharing one Merkle root across multiple accounts.

**Ordered steps (propose, soft, cert, next_0 .. next_35)** use a hash chain of length N = 39:

```
c_N = top_i
c_k = H("HSch" || I || enc64(i) || enc8(k) || c_{k+1})   k = N-1 .. 0
```

Ordered step `s` (0-indexed: propose = 0, soft = 1, cert = 2, next_j = 3 + j, used in `enc8(s)` for `HSso`/`HStb`) reveals chain value `c_k` at 1-indexed position `k = s + 1` (propose = 1, soft = 2, cert = 3, next_j = 4 + j). A verifier hashes `k` times to reach `c_0`. Revealing `c_k` exposes only lower-numbered (earlier) steps, never later ones.

**Fast-recovery steps** must not sit on the chain: they fire every 300 seconds, interleaved with next-steps, so a chain position above the next-steps would expose all of them. They get three independent values instead.

The slot's leaf commits to both:

```
fl_i[j]   = H("HSfl" || I || enc64(i) || enc8(j) || fr_i[j])   j in {Late, Redo, Down}
f1_i      = H("HSf1" || I || enc64(i) || fl_i[Redo] || fl_i[Down])
fr_root_i = H("HSf2" || I || enc64(i) || fl_i[Late] || f1_i)
leaf_i    = H("HSsl" || I || enc64(i) || c_0 || fr_root_i)
```

Internal nodes at level `lvl` (`1..d`) and index `pos` hash `H("HSnd" || I || enc8(lvl) || enc64(pos) || left || right)`. Full domain-separator table and formal security proofs are in [SECURITY.md](./SECURITY.md).

Next-steps beyond 35 are unreachable in practice (2^36 x 2 s is over 4,000 years) and can be declared invalid.

*Alternatives considered:*

- **Hybrid (independent `propose`/`soft`/`cert` + chain for `next_0..next_35`).** Placing `propose`, `soft`, and `cert` as three independent leaves at depth 2 of the slot eliminates `next`-to-normal cross-step leakage (both in-flight and across pool reuse) for +32 bytes on normal votes and stored certs (832 bytes at depth 23) and ~12% more keygen work (~56 vs 50 hashes/slot). Not chosen as the default because it adds a third in-slot structure and costs 32 bytes on every normal vote/cert for a leak that `step <= cert` already makes negligible.
- **Full 42-leaf mini-tree (rejected).** Removes all cross-step leakage, but each leaf needs a secret-derivation hash, a leaf hash, and ~1 internal hash (~126 hashes/slot, ~2.5x keygen) and 6 in-slot siblings (+160 bytes on every normal vote and stored cert, 960 bytes at depth 23).

### 4.3 Slot indexing: rounds and periods

For a key valid over `R = VoteLast - VoteFirst + 1` rounds, the protocol fixes three constants: `P` (fixed slots per round), `k` (target `(R x P) / M` ratio), and `M_min` (minimum pool size). The tree depth `d` and pool size `M` are derived deterministically:

```
M_base = max(M_min, floor(R * P / k))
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

The Merkle root (32 bytes) replaces the VRF selection key in the key registration transaction. Because `R = VoteLast - VoteFirst + 1` comes from the existing validity fields and `P`, `k`, and `M_min` are protocol constants, `d` and `M` are derived deterministically with no new keyreg fields. The existing first-valid and last-valid checks and the 320-round balance lookback apply unchanged, which ensures the root is fixed before any seed it will be combined with.

### 4.5 Evaluation and verification

To claim selection for (r, p, s), the participant publishes:

- the step value (`c_k` or `fr[j]`),
- the sibling data inside the slot (one hash for ordered steps, two for Late, three for Redo or Down),
- the Merkle path from `leaf_i` to the root.

The verifier:

1. computes the slot index from (r, p) and the voter's address;
2. recomputes `leaf_i` from the revealed value and checks the path against the registered root;
3. computes `out = H("HSso" || value || address || Q || enc64(r) || enc64(p) || enc8(s))`, where `Q` is the seed from round r - 2 (the root itself is also bound to `address`, so accounts cannot share a Merkle root);
4. runs the existing stake-weighted sortition on `out`. For the `propose` step with weight `w >= 1`, proposal tie-breaking computes `min_{iter=1..w} H("HStb" || value || address || Q || enc64(r) || enc64(p) || enc8(s) || enc64(iter))` — domain-separated from `out`, matching `Credential.lowestOutput` in go-algorand so tie-breaking is not biased by selection.

Leaf, chain and internal-node hashes use distinct 4-byte `HS*` domain separators with fixed-length encodings ([SECURITY.md](./SECURITY.md)).

### 4.6 Seed computation

Today the proposer publishes a second VRF proof (`SeedProof`), evaluated over `"SD" || Q_{r-2}` alone and independent of the proposal credential, with `alpha = H("PS" || msgpack({addr, vrf}))` for original period 0 and `alpha = H("SD" || Q_{r-2})` otherwise. This design keeps the structure but replaces that second VRF with the period-0 propose secret already committed in slot (r, 0):

- **Original period 0:** `alpha = H("PS" || msgpack({addr: I, vrf: H("HSsd" || c_1 || I || Q_{r-2} || enc64(r))}))` (matching `abft-messages.md`'s abstract `H(I || vrf)` notation, with `vrf` encoded as a 32-byte digest rather than ECVRF's 64-byte `VrfOutput`), where `I` is the proposer's address and `c_1` is its propose-step value for slot (r, 0). No separate slot or second secret is needed.
- **Original period > 0:** unchanged; `alpha = H("SD" || Q_{r-2})`, no proposer input.
- The rule keys on the proposal's *original* period, as in go-algorand. Because `unauthenticatedProposal` is validated standalone (`verifyProposer`), its `PriorVote` is replaced by the re-proposer's vote in later periods, and resync broadcasts omit `PriorVote`, `unauthenticatedProposal` still carries the slot-(r, 0) opening (`c_1`, its in-slot sibling, and Merkle path) in place of `SeedProof` when `OriginalPeriod == 0`. Under hash-based sortition, `verifyProposer` must also read `VoteFirstValid` and `VoteLastValid` from `proposerRecord` (rejecting `VoteLastValid == 0` or out-of-range keys) to derive `(d, M)` and verify the slot opening.
- Re-randomisation is unchanged: the final seed hashes `alpha` with the history digest (`Q = H("PS" || msgpack({alpha, hist}))`), where `hist` is the digest of block r - 160 in rounds with `r mod 160 < 2` and zero otherwise.

The proposer's only influence remains withholding its proposal.

## 5. Parameters and endurance

Worst-case burn rate is taken as one period per 17 s, about 5,080 per day. This is an estimate; real attacks would be slower. After `n` overflow periods, the chance that a new recovery period lands on a used pool slot is about `1 - e^(-n/M)`.

Protocol-constant presets evaluated at the recommended `R = 3M` rounds (with power-of-two fill):

| Preset | P | k | M_min | Derived M | Leaves (2^d) | Depth | Days of worst-case stall until 10% of pool used | until 50% used |
|---|---|---|---|---|---|---|---|---|
| Lean | 1 | 12 | 2^18 | 1.19M | 4.19M | 22 | ~25 | ~163 |
| Balanced | 2 | 6 | 2^18 | 2.39M | 8.39M | 23 | ~50 | ~326 |
| Heavy | 2 | 2 | 2^20 | 10.8M | 16.8M | 24 | ~223 | ~1,470 |

Behaviour of the recommended Balanced constants (`P = 2`, `k = 6`, `M_min = 2^18`) across key lifetimes:

| Key lifetime (R) | Normal duration | Derived M | Leaves (2^d) | Depth | Days until 10% used | until 50% used |
|---|---|---|---|---|---|---|
| 100k (short, floor active) | ~3.3 days | 324k | 524k | 19 | ~7 | ~44 |
| 3M (recommended) | ~100 days | 2.39M | 8.39M | 23 | ~50 | ~326 |
| 16.78M (`MaxKeyregValidPeriod` + 1) | ~560 days | 33.6M | 67.1M | 26 | ~696 | ~4,576 |

- The figures are cumulative over the key's life.
- A partition without quorums consumes nothing.
- `P` adds index stability for the first retries, not endurance.
- A participant can re-register whenever blocks are being produced; the new key takes effect after 320 rounds.

## 6. Costs

**Key generation.** About 50 hashes per slot (chain, fast-recovery values, leaf, tree node). Measured with `openssl speed` on a 2.1 GHz Xeon, one core, 64-byte inputs: SHA-512/256 about 3.2M hashes/s, BLAKE2b about 3.8M, SHA-256 with SHA-NI about 6.1M.

| Preset (at R = 3M) | Hashes | One core, SHA-512/256 |
|---|---|---|
| Lean | ~210M | ~65 s |
| Balanced | ~420M | ~130 s |
| Heavy | ~840M | ~260 s |

For Balanced across lifetimes: ~8 s at `R = 100k`, ~130 s at `R = 3M`, ~17.5 min at `R = 16.78M` on one core. The work parallelises almost linearly.

**Storage.** The 32-byte master seed, plus an optional cache of subtree roots (256 KB for Balanced at `R = 3M` with 1,024-leaf subtrees). Rebuilding one subtree to produce a path takes on the order of 50,000 hashes, tens of milliseconds.

**Credential size, gossip, and stored certificates.** 32 bytes for the revealed value, 32 bytes of in-slot sibling data for ordered steps (64 bytes for Late, 96 bytes for Redo and Down), and 32 bytes per tree level: 800 bytes for ordered steps (including stored cert votes) and up to 864 bytes for fast recovery at depth 23, against 80 bytes for an ECVRF proof (note that `go-algorand/protocol/tags.go` currently sets `AgreementVoteTagMaxSize = 1228`, which will need to be raised to accommodate full fast-recovery votes—~1,252 bytes at depth 23, up to ~1,348 bytes at depth 26). Canonical consensus votes and certificates remain self-contained (full paths), with size mitigated outside consensus:

- **Gossip (transport layer).** go-algorand already runs stateful per-peer vote compression (`network/vpack`, `VP` tag) that reduces a normal vote from ~468 bytes to ~155 bytes. Extending `vpack`'s per-connection LRU table to cache each sender's last `(leaf_index, path)` lets peers send only the bottom `k = bit_length(idx ^ prev_idx)` path hashes and reconstruct the canonical vote on receipt (0 path hashes / 64-byte credential within the same round, <= 192 bytes within 32 rounds at `P = 2`, falling back to full paths on cache miss or pool slots). Keeping this in `vpack` avoids consensus cache rules and fallback protocols.
- **Stored certificates.** A cert bundle (~500 distinct voters) grows from ~190 KB to ~550 KB (~2.9x). Non-archival nodes prune old rounds (~1,000 rounds retained, ~550 MB) and sync via catchpoints and State Proofs. For archival storage and range catchup, batching consecutive certificates (e.g., per 256-round State Proof interval) and deduplicating repeated upper Merkle paths per active voter recovers ~50-70% of the overhead without changing the canonical certificate format; historical cert bundles can also be pruned once superseded by State Proofs.

**Verification.** At most about 40 chain hashes plus about 25 tree hashes: roughly 20 microseconds at the measured rate. The iVRF paper reports 0.02 ms for evaluation and verification, faster than ECVRF.

## 7. Security considerations

- **Uniqueness.** The root binds one value per (slot, step). Two valid openings for the same index require a hash collision.
- **Secrecy before reveal.** Unselected participants reveal nothing. Paths expose only hashes of neighbouring leaves.
- **Grinding at registration.** Prevented by the balance lookback, as today.
- **Predictability from pool reuse.** Bounded by the table in section 5 and limited to participants who revealed in the earlier use.
- **Own-credential foresight.** A participant can compute its own selection for any future period of a round once the seed is known. This is also true of the current VRF.
- **Chain ordering leak.** Revealing a higher ordered step value exposes lower-numbered steps for the same period. Both the spec (`abft-broadcast-rules.md`) and go-algorand (`agreement/player.go`) only cast cert votes while `step <= cert`, so an honest participant never casts a cert vote after entering `next_0` (within-period `next`-to-`cert` exposure is limited to identifying a cert selection while an already-sent cert vote is still in flight). Conversely, an honest node *can* cast `cert` (`k = 3`) before `soft` (`k = 2`) if it observes a `soft` quorum bundle before `FilterTimeout(p)` fires (`player.go` keeps `step = soft <= cert` without advancing `step` in `issueCertVote`), and `propose`/`soft` run on separate goroutines (`pseudonode.go`); this is benign because `issueCertVote` only triggers after a `soft` quorum bundle already exists for that period. On a pool-slot collision, revealing `next_0` on the earlier use also exposes `propose`/`soft`/`cert` for that slot even if the participant was not selected for them the first time. Low impact given rare pool reuse; mitigated for normal steps by the hybrid alternative or removed entirely by a full mini-tree.
- **Fast recovery.** The same three values are reused every 300 seconds within a period, matching current behaviour.
- **Key compromise.** A stolen master seed exposes all future selections, as a stolen VRF key does today. A ratcheting derivation could give forward secrecy at the cost of harder path generation.
- **No dangerous state.** Unlike stateful hash-based signatures, revealing the same value twice is harmless.
- **Scope.** Vote signatures remain Ed25519. Full post-quantum security needs those replaced too.

## 8. Open questions

1. External cryptographic review of [SECURITY.md](./SECURITY.md) (whose algebraic, completeness, malicious-key uniqueness, and pool-isolation proofs are machine-checked in Lean 4 under [formal/](./formal/) via `mise run verify`; ROM/QROM game hops are complete in prose and candidates for EasyCrypt/qrhl-tool mechanization).
2. Transition: running ECVRF and the hash scheme side by side across a protocol upgrade.

## 9. References

- Esgin, Ersoy, Kuchta, Loss, Sakzad, Steinfeld, Yang, Zhao. *A New Look at Blockchain Leader Election: Simple, Efficient, Sustainable and Post-Quantum.* AsiaCCS 2023. https://eprint.iacr.org/2022/993
- Algorand Specifications, agreement chapters: https://specs.algorand.co/abft/abft-overview
  - Parameters: https://specs.algorand.co/abft/abft-parameters
  - Messages and seed: https://specs.algorand.co/abft/abft-messages
  - Player state: https://specs.algorand.co/abft/abft-player-state
  - State transitions: https://specs.algorand.co/abft/abft-state-transitions
  - Seed calculation: https://specs.algorand.co/abft/non-normative/abft-nn-seed-calculation
  - Fast recovery: https://specs.algorand.co/abft/non-normative/abft-nn-fast-recovery
