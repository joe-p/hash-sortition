# Hash-Based Sortition for Algorand

**Status:** design & formalization draft, unreviewed.

A post-quantum, hash-only replacement for Algorand's ECVRF sortition based on an **indexed VRF (iVRF)** (Esgin et al., AsiaCCS 2023). Each participant replaces its 32-byte VRF selection key with a 32-byte Merkle root over pre-generated per-slot secrets derived from a single 32-byte master seed using SHA-512/256. To claim committee selection, the participant reveals the step secret and its Merkle authentication path; the secret is hashed with the round seed to produce the sortition output.

No elliptic-curve arithmetic, lattice assumptions, or zero-knowledge proofs are required.

## Comparison with VRF Schemes

| Scheme | Post-Quantum | Usage Model | Public Key (`vk`) | Proof Size | Proving | Verifying | Security & Composability Model |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **ECVRF** (RFC 9381, Ed25519) | No (DL/CDH) | Stateless | 32 B | 80 B (+64 B out) | < 1 ms | < 1 ms | Classical UC-secure (ROM); unbiasable under malicious keys |
| **LB-VRF** (FC 2021) | Yes (MSIS/MLWE) | Few-time (key rotation) | ~3.3 KB | ~4.9–5 KB (+84 B out) | ~3 ms | ~1 ms | Standalone game-based (ROM); no quantum composability proof |
| **LaV** (CRYPTO 2023) | Yes (MSIS/MLWR) | Stateless | ~5.81 KB | ~10.27 KB | — | — | Standalone game-based (ROM); computational uniqueness (~128-bit) |
| **BMR26 Baseline** (ZKB++ + Unruh, Cat. 1) | Yes (NTRU + Sym) | Stateless | 1,170 B | 150.8 MB | 6.46 s | 4.69 s | Proven composable (Quantum AC / QROM); unbiasable under malicious keys |
| **BMR26 + VOLEitH** (FAEST v2, Cat. 1) | Conjectured | Stateless | 1,170 B | 2.7 MB | 0.74 s | 0.40 s | Classical ROM only; adaptive QROM soundness open |
| **BMR26 Registered-Key** (ZKB++ / VOLEitH, Cat. 1) | Yes / Conjectured | Stateless (1× on-chain reg) | 1,170 B + `C` | 8.7 MB / 43 KB | 230 ms (ZKB++) | 136 ms (ZKB++) | Composable registry proof (and VOLEitH QROM proof) open |
| **Hash Sortition** (this repo, iVRF / SHA-512/256) | Yes (Hash only) | Indexed / finite-lifetime (key rotation; stateless eval) | 32 B | 864 B (d=24; 704–1,152 B; 32 B out) | ~14–40 µs (or ~14–40 ms w/ ~1 MiB cache)* | ~3–12 µs | Malicious-key CR uniqueness (Lean 4); game-based MU-PR (ROM & 1-chal QROM); seed-chain comp. (ROM; QROM sketch); full UC/consensus proof open |

\* **Hash Sortition proving cache (per local validator key, `d = 24` / `R = 3M` rounds):** Only the node holding a key's secret caches tree data (other participants only publish a 32 B root on-chain, and verification is always ~3–12 µs with zero cache). Storing the full outer tree (\~1 GiB/key) gives \~14–40 µs proving (rebuilding 1 slot = 125 hashes: \~14 µs on arm64, \~40 µs on Xeon); storing only the \~1 MiB upper tree above 1,024-leaf subtrees (32,767 nodes × 32 B = 1 MiB − 32 B, covering the 16,384 subtree roots and 16,383 upper internal nodes) reads the top 14 siblings directly and rebuilds that leaf's 1,024-leaf subtree on demand (\~129k hashes ≈ 14 ms on arm64, \~40 ms on Xeon). In normal sequential rounds, keeping the active 1,024-leaf subtree in RAM (\~64 KiB/key) amortizes that rebuild over ~341 rounds, and checking selection without building a proof is 2 hashes (< 1 µs). One-time key generation at `R = 3M` takes \~36 s on 8 arm64 cores (~11 min on 1 Xeon core).

## Repository Layout

| Path | Description |
| --- | --- |
| [SPEC.md](./SPEC.md) | Full protocol design, parameters, recovery-pool endurance tables, message-size analysis (`go-algorand` limits), and open questions |
| [SECURITY.md](./SECURITY.md) | Formal iVRF mapping, ROM & QROM pseudorandomness proofs, malicious-key uniqueness, seed-chain composition, and comparison with Esgin et al. |
| [formal/](./formal/) | Machine-checked Lean 4 proofs (`Domain`, `Spec`, `Completeness`, `Uniqueness`, `PoolIsolation`) and deterministic vector generator (`Vectors.lean`) |
| [ref/](./ref/) | Readable Go reference implementation, cross-checks against Lean vectors, pinned SHA-512/256 test vectors, benchmarks, and `go-algorand` message-size harness |
| [sim/](./sim/) | Committee-failure bounds when recovery-pool reuse makes some stake predictable, and a comparison of parameter choices |
| [presentation.html](./presentation.html) | Slide deck for engineers |
| `algorand-specs/`, `go-algorand/` | Pinned git submodules referenced by the spec, `HashID` prefix-freeness check, and message-size measurements |

## Running Proofs, Tests, and Benchmarks

Tasks are configured in [mise.toml](./mise.toml):

```bash
# Install pinned Lean toolchain and machine-check all Lean 4 proofs + HashID check
mise install
mise run verify

# Regenerate Lean toy-hash vectors, diff against Go reference, and run all Go tests
mise run ref

# Measure worst-case serialized message sizes in a temporary go-algorand worktree
mise run sizes

# Committee-failure bounds under recovery-pool reuse
mise run poolbounds

# Benchmarks (slot generation & verification) and keygen timing
cd ref && go test -run XXX -bench .
cd ref && HS_TIMING=3000000 go test -run TestKeyGenTiming -v .
```
