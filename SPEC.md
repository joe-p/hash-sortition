# Hash-based sortition for Algorand: replacing the VRF with a Merkle commit-reveal scheme

**Status:** design sketch, unreviewed. 18 December 2026.

## 1. Summary

Each participant replaces its VRF selection key with a Merkle root over pre-generated secret values, one per (round, period) slot. To claim selection, the participant reveals the slot's secret with a Merkle path; the secret is hashed with the round's seed to give the sortition output. Security rests only on hash-function assumptions.

This is an instance of an **indexed VRF (iVRF)**, introduced by Esgin et al. (AsiaCCS 2023) for exactly this setting. That paper should be the formal starting point; this document works through how the idea fits Algorand's round, period and step structure, where periods are unbounded.

Recommended parameters: a key valid for 3,000,000 rounds, 2 fixed slots per round, and a shared pool of 2^20 slots for recovery periods. That is about 7 million leaves, under two minutes of key generation on one core, and a credential of roughly 0.8 KB.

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
| Next-step timeouts double: next_j fires in [DeadlineTimeout(p) + (2^j - 1) lambda, DeadlineTimeout(p) + (2^(j+1) - 1) lambda] (spec text: DeadlineTimeout(p) + 2^s lambda + u) | lambda = 2 s | About 36 next-steps span thousands of years |
| A new period begins on a quorum (a bundle after Cert in p-1, or a soft bundle in p) | | A partition with no quorum does not consume periods |
| DeadlineTimeout(p) for p > 0 | 17 s | Estimated ceiling of about 5,080 periods per day under attack |
| Fast recovery repeats every lambda_f on the same (r, p, step) | 300 s | Recovery committees are already re-selected with the same credential |
| Seed lookback, refresh interval, balance lookback | 2, 80, 320 rounds | Keys registered through the normal path are fixed before the seed is known |
| Seed takes proposer input only if the proposal's *original* period is 0 | | Only the period-0 proposer contributes a reveal to the seed; a period-0 block re-proposed in a later period still carries it |
| Committee sizes | Soft 2,990; Cert 1,500; Next 5,000; Late 500; Redo 2,400; Down 6,000 | Credential size matters most in recovery |
| Sortition output | `H(VRF(sk, selector) \|\| address)`, selector = (seed of r - 2, r, p, s) | The address is hashed in so that accounts sharing a key are not selected together |
| Seed contribution | A second VRF proof over `Q_{r-2}` alone, `alpha = H(address, VRF(sk, Q_{r-2}))` | Separate from the proposal credential today |
| ECVRF sizes | proof 80 bytes, output 64 bytes, public key 32 bytes | |
| Key validity | `MaxKeyregValidPeriod` = 16,777,215 rounds | |

Sources: `abft-parameters.md`, `abft-messages.md`, `keys-vrf.md`, `ledger-parameters.md`; go-algorand `agreement/types.go`, `agreement/selector.go`, `agreement/proposal.go`, `data/committee/credential.go`, `crypto/vrf.go`, `config/consensus.go`.

Not verified: the 3,000,000-round recommended key validity, which comes from the developer documentation, not the specs or the code.

## 4. Construction

### 4.1 Slot secrets

The participant holds a 32-byte master seed `K`. Every secret is derived from it, so nothing else needs to be stored.

For slot index `i`:

```
top_i   = PRF(K, "chain" || i)
fr_i[j] = PRF(K, "fr" || i || j)        j in {Late, Redo, Down}
```

### 4.2 Per-slot structure: steps

Each slot covers one period and must supply a separate value for each step.

**Ordered steps (propose, soft, cert, next_0 .. next_35)** use a hash chain of length N = 39:

```
c_N = top_i
c_k = H("chain" || c_{k+1})             k = N-1 .. 0
```

Step number `k` reveals `c_k`, with propose = 1, soft = 2, cert = 3, next_j = 4 + j. A verifier hashes `k` times to reach `c_0`. Revealing `c_k` exposes only lower-numbered (earlier) steps, never later ones.

**Fast-recovery steps** must not sit on the chain: they fire every 300 seconds, interleaved with next-steps, so a chain position above the next-steps would expose all of them. They get three independent values instead.

The slot's leaf commits to both:

```
leaf_i = H("slot" || c_0 || H(H(fr_i[Late]) || H(H(fr_i[Redo]) || H(fr_i[Down]))))
```

Next-steps beyond 35 are unreachable in practice (2^36 x 2 s is over 4,000 years) and can be declared invalid.

*Alternative:* replace the chain with a small Merkle tree of about 42 values per slot. It removes all ordering concerns (section 7) at the price of roughly 190 more bytes per credential and about twice the keygen work.

### 4.3 Slot indexing: rounds and periods

The tree has `R x P + M` leaves:

- **Main region, R x P leaves.** Round `r`, period `p < P` uses index `(r - firstValid) x P + p`. These slots are used at most once.
- **Pool region, M leaves.** Any period `p >= P` uses index `R x P + (H("pool" || address || r || p) mod M)`.

Pool indices are fixed by public data, so a participant cannot choose which leaf to use. Because the mapping is many-to-one, a pool slot can be used more than once over the key's life. Reuse cannot bias selection (the value was committed before either seed existed) but it makes that participant's selection predictable to anyone who saw the earlier reveal. Including the address means different participants collide at different times.

There is no exhaustion point and no fallback rule: secrecy in recovery periods degrades gradually as the pool fills (section 5).

*Rejected alternative: sequential pool with an on-chain counter.* Indexing the pool by a running count of overflow periods avoids reuse entirely, but needs every node to agree on how many periods each past round consumed. Certificates do not appear to be unique: `Certificate.Authenticate` checks the step, round and proposal but not the period (go-algorand `agreement/certificate.go`), and the block header records no period. A node can therefore hold a valid certificate from any period in which the value reached a cert quorum, so that count is not a consensus value without further machinery. It also creates a cliff when the pool runs out. Whether two periods can reach cert quorum on the same value in practice is not yet demonstrated.

### 4.4 Registration

The Merkle root (32 bytes) replaces the VRF selection key in the key registration transaction, together with `R`, `P` and `M` (or protocol-fixed values). The existing first-valid and last-valid fields and the 320-round balance lookback apply unchanged, which ensures the root is fixed before any seed it will be combined with.

### 4.5 Evaluation and verification

To claim selection for (r, p, s), the participant publishes:

- the step value (`c_k` or `fr[j]`),
- the sibling data inside the slot (one or two hashes),
- the Merkle path from `leaf_i` to the root.

The verifier:

1. computes the slot index from (r, p) and the voter's address;
2. recomputes `leaf_i` from the revealed value and checks the path against the registered root;
3. computes `out = H("sortition" || value || address || Q || r || p || s)`, where `Q` is the seed from round r - 2. The address is included for the same reason go-algorand hashes it into the VRF output: two accounts that register the same root must not be selected together;
4. runs the existing stake-weighted sortition on `out`.

Leaf, chain and internal-node hashes must use distinct domain separators.

### 4.6 Seed computation

Today the proposer publishes a second VRF proof (`SeedProof`), evaluated over `Q_{r-2}` alone and independent of the proposal credential, and `alpha = H(address || VRF(sk, Q_{r-2}))`. This design keeps the structure but replaces that second proof with a value already revealed:

- **Original period 0:** `alpha = H(I || H("seed" || c_1 || Q_{r-2}))`, where `I` is the proposer's address and `c_1` is its propose-step value for slot (r, 0). `c_1` is already revealed in the proposal, so no extra slot or proof is needed.
- **Original period > 0:** unchanged; `alpha = H(Q_{r-2})`, no proposer input.
- The rule keys on the proposal's *original* period, as in go-algorand. A period-0 block re-proposed and certified in a later period still carries its period-0 seed input, so `c_1` and its path from slot (r, 0) must remain verifiable then.
- Re-randomisation is unchanged: in rounds where `r mod 160 < 2`, the digest of block r - 160 is mixed in.

The proposer's only influence remains withholding its proposal.

## 5. Parameters and endurance

Worst-case burn rate is taken as one period per 17 s, about 5,080 per day. This is an estimate; real attacks would be slower. After `n` overflow periods, the chance that a new recovery period lands on a used pool slot is about `1 - e^(-n/M)`.

| Config | R | P | M | Leaves | Depth | Days of worst-case stall until 10% of pool used | until 50% used |
|---|---|---|---|---|---|---|---|
| Lean | 3M | 1 | 2^18 | 3.26M | 22 | ~5 | ~36 |
| Balanced | 3M | 2 | 2^20 | 7.05M | 23 | ~22 | ~143 |
| Heavy | 3M | 2 | 2^22 | 10.2M | 24 | ~87 | ~572 |

- The figures are cumulative over the key's life (about 100 days of normal operation for R = 3M).
- A partition without quorums consumes nothing.
- `P` adds index stability for the first retries, not endurance.
- A participant can re-register whenever blocks are being produced; the new key takes effect after 320 rounds.

## 6. Costs

**Key generation.** About 50 hashes per slot (chain, fast-recovery values, leaf, tree node). Measured with `openssl speed` on a 2.1 GHz Xeon, one core, 64-byte inputs: SHA-512/256 about 3.2M hashes/s, BLAKE2b about 3.8M, SHA-256 with SHA-NI about 6.1M.

| Config | Hashes | One core, SHA-512/256 |
|---|---|---|
| Lean | ~165M | ~50 s |
| Balanced | ~350M | ~110 s |
| Heavy | ~510M | ~160 s |

The work parallelises almost linearly.

**Storage.** The 32-byte master seed, plus an optional cache of subtree roots (about 220 KB for Balanced with 1,024-leaf subtrees). Rebuilding one subtree to produce a path takes on the order of 50,000 hashes, tens of milliseconds.

**Credential size.** 32 bytes for the revealed value, 64 bytes of in-slot siblings, and 32 bytes per tree level: about 830 bytes at depth 23, against 80 bytes for an ECVRF proof. This is added to every vote and to stored certificates. Verifiers could cache upper tree levels per participant to shorten gossip messages; stored certificates would still carry full paths.

**Verification.** At most about 40 chain hashes plus about 25 tree hashes: roughly 20 microseconds at the measured rate. The iVRF paper reports 0.02 ms for evaluation and verification, faster than ECVRF.

## 7. Security considerations

- **Uniqueness.** The root binds one value per (slot, step). Two valid openings for the same index require a hash collision.
- **Secrecy before reveal.** Unselected participants reveal nothing. Paths expose only hashes of neighbouring leaves.
- **Grinding at registration.** Prevented by the balance lookback, as today.
- **Predictability from pool reuse.** Bounded by the table in section 5 and limited to participants who revealed in the earlier use.
- **Own-credential foresight.** A participant can compute its own selection for any future period of a round once the seed is known. This is also true of the current VRF.
- **Chain ordering leak.** Revealing a next-step value exposes that participant's soft and cert values for the same period. If cert votes can be cast after next-steps begin, late cert voters become identifiable. Low impact; removed entirely by the mini-tree alternative.
- **Fast recovery.** The same three values are reused every 300 seconds within a period, matching current behaviour.
- **Key compromise.** A stolen master seed exposes all future selections, as a stolen VRF key does today. A ratcheting derivation could give forward secrecy at the cost of harder path generation.
- **No dangerous state.** Unlike stateful hash-based signatures, revealing the same value twice is harmless.
- **Scope.** Vote signatures remain Ed25519. Full post-quantum security needs those replaced too.

## 8. Open questions

1. Certificate period appears non-unique across nodes (section 4.3). Confirm that two periods can actually certify the same value; this decides between the hashed pool and a sequential one.
2. Chain or mini-tree per slot?
3. Should upper-path caching be specified for gossip, and how do stored certificates stay compact?
4. Should `R`, `P`, `M` be protocol constants or per-key choices?
5. Formal mapping of this construction onto the iVRF security definitions (modified uniqueness and pseudorandomness).
6. Transition: running ECVRF and the hash scheme side by side across a protocol upgrade.

## 9. References

- Esgin, Ersoy, Kuchta, Loss, Sakzad, Steinfeld, Yang, Zhao. *A New Look at Blockchain Leader Election: Simple, Efficient, Sustainable and Post-Quantum.* AsiaCCS 2023. https://eprint.iacr.org/2022/993
- Algorand Specifications, agreement chapters: https://specs.algorand.co/abft/abft-overview
  - Parameters: https://specs.algorand.co/abft/abft-parameters
  - Messages and seed: https://specs.algorand.co/abft/abft-messages
  - Player state: https://specs.algorand.co/abft/abft-player-state
  - State transitions: https://specs.algorand.co/abft/abft-state-transitions
  - Seed calculation: https://specs.algorand.co/abft/non-normative/abft-nn-seed-calculation
  - Fast recovery: https://specs.algorand.co/abft/non-normative/abft-nn-fast-recovery
