# Formal Security Mapping: Hash-Based Sortition as an Indexed VRF

**Status:** formalization draft, unreviewed. Companion to [SPEC.md](./SPEC.md). By part:

- **Machine-checked (Lean 4, Section 6.1):** encodings and domain separation, completeness (Proposition 1), malicious-key uniqueness (Theorem 1, Corollary 1), pool isolation (Lemma 2).
- **Complete in prose, not mechanized:** ROM pseudorandomness (Theorem 2) and single-challenge QROM pseudorandomness (Lemma 1, Theorem 3).
- **Proof sketches:** the QROM multi-challenge bound (Corollary 2), the QROM extension to repeated key identities, and the QROM half of seed-chain composition (Theorem 4).
- **Not established here:** preservation of Algorand's consensus-level guarantees (Section 4.3).

This document maps the hash-based sortition construction in [SPEC.md](./SPEC.md) onto the **indexed Verifiable Random Function (iVRF)** framework of Esgin et al. (AsiaCCS 2023, ePrint 2022/993), proves **completeness** and **malicious-key uniqueness** (in the standard model from collision resistance), argues **multi-user adaptive-corruption pseudorandomness** in both the **Random Oracle Model (ROM)** and the **Quantum Random Oracle Model (QROM)**, and relates the seed inputs to an ideal VRF (**seed-chain composition**). The status of each part is listed above.

---

## 1. Primitives, Parameters, and Domain Separation

Let $\lambda = 256$ be the security parameter and $H : \{0,1\}^* \to \{0,1\}^\lambda$ be a single cryptographic hash function (SHA-512/256 in Algorand). All secret derivation, chain hashing, Merkle commitments, pool indexing, and sortition/seed outputs are instantiated from $H$ under mutually disjoint domain separators; no separate PRF primitive is required.

### 1.1 Public parameters
Protocol constants $(P, \rho, M_{\min}, R_{\max})$ are fixed by the consensus version subject to $P \ge 1$, $\rho \ge 1$, $M_{\min} \ge 1$, $R_{\max} \ge 1$, and $d_{\max} = \lceil \log_2(R_{\max} \cdot P + \max(M_{\min}, \lfloor R_{\max} \cdot P / \rho \rfloor)) \rceil \le 63$, so that the $2^d$ leaf count and every leaf index fit in an unsigned 64-bit integer (recommended: $P = 2$, $\rho = 6$, $M_{\min} = 2^{18}$, $R_{\max} = 2^{24}$, giving $d_{\max} = 26$). $R_{\max}$ is a constant of this scheme: it equals $\mathsf{MaxKeyregValidPeriod} + 1$ today but is not defined by it ([SPEC.md](./SPEC.md) §4.4). The Lean development assumes the same $d_{\max} \le 63$ (`Params.hdMax`). The ordered chain length is $N = 39$, covering steps $\mathsf{Propose}\ (0)$, $\mathsf{Soft}\ (1)$, $\mathsf{Cert}\ (2)$, and $\mathsf{Next}_0 \dots \mathsf{Next}_{35}\ (3 \dots 38)$. Fast-recovery steps are $\mathcal{F} = \{\mathsf{Late}\ (253), \mathsf{Redo}\ (254), \mathsf{Down}\ (255)\}$. The valid step set is $\mathcal{S} = \{0, \dots, 38\} \cup \{253, 254, 255\}$.

For a key registered for account $I \in \{0,1\}^{256}$ over inclusive rounds $[r_{\mathrm{fv}}, r_{\mathrm{lv}}] \subseteq \{0, \dots, 2^{64}-1\}$ with $r_{\mathrm{lv}} \ge 1$, $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$ and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$:

$$
\begin{aligned}
R &= r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \\
M_{\mathrm{base}} &= \max\!\left(M_{\min},\ \left\lfloor \frac{R \cdot P}{\rho} \right\rfloor\right) \\
d &= \lceil \log_2(R \cdot P + M_{\mathrm{base}}) \rceil \\
M &= 2^d - R \cdot P
\end{aligned}
$$

The Merkle tree is always a full binary tree of $L = 2^d = R \cdot P + M$ leaves. Under the recommended parameters and $R \le 2^{24}$, $d \le 26$ and $M < 2^{26}$.

### 1.2 Domain separators and fixed-length encoding
Let $\mathsf{enc}_{64}(\cdot)$ denote 8-byte big-endian unsigned integer encoding and $\mathsf{enc}_8(\cdot)$ denote 1-byte unsigned integer encoding. All domain tags are 4 ASCII bytes starting with `HS`—mutually distinct, fixed-length, and prefix-free with respect to every existing Algorand `HashID` prefix (`algorand-specs/src/crypto/crypto-domain-separators.md`):

| Tag | Role | Input format (fixed length) | Bytes | SHA-512/256 blocks |
|---|---|---|---|---|
| `HScp` | Master-seed derivation for chain top | `"HScp" \|\| K \|\| I \|\| enc64(r_fv) \|\| enc64(i)` | 84 | 1 |
| `HSfp` | Master-seed derivation for fast-recovery secret | `"HSfp" \|\| K \|\| I \|\| enc64(r_fv) \|\| enc64(i) \|\| enc8(j)` | 85 | 1 |
| `HSch` | Hash-chain step (account-, key- and position-tweaked) | `"HSch" \|\| I \|\| enc64(r_fv) \|\| enc64(i) \|\| enc8(k) \|\| c_{k+1}` | 85 | 1 |
| `HSfl` | Fast-recovery leaf hash (account-, key- and position-tweaked) | `"HSfl" \|\| I \|\| enc64(r_fv) \|\| enc64(i) \|\| enc8(j) \|\| fr_i[j]` | 85 | 1 |
| `HSf1` | Fast-recovery internal (`Redo`, `Down`) | `"HSf1" \|\| I \|\| enc64(i) \|\| fl_i[Redo] \|\| fl_i[Down]` | 108 | 1 |
| `HSf2` | Fast-recovery root (`Late`, `f1`) | `"HSf2" \|\| I \|\| enc64(i) \|\| fl_i[Late] \|\| f1_i` | 108 | 1 |
| `HSsl` | Slot leaf commitment | `"HSsl" \|\| I \|\| enc64(i) \|\| c_0 \|\| fr\_root_i` | 108 | 1 |
| `HSnd` | Outer Merkle internal node | `"HSnd" \|\| I \|\| enc8(lvl) \|\| enc64(pos) \|\| left \|\| right` | 109 | 1 |
| `HSpl` | Pool index mapping | `"HSpl" \|\| I \|\| enc64(r) \|\| enc64(p)` | 52 | 1 |
| `HSso` | Sortition output | `"HSso" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s)` | 117 | 2 |
| `HStb` | Proposal tie-breaking (`iter` $\in \{1 \dots w\}$) | `"HStb" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s) \|\| enc64(iter)` | 125 | 2 |
| `HSsd` | Period-0 seed input | `"HSsd" \|\| c_1 \|\| I \|\| Q \|\| enc64(r)` | 108 | 1 |

> **Key-identity binding:** The four secret-bearing keygen domains (`HScp`, `HSfp`, `HSch`, `HSfl`) also include $\mathsf{enc}_{64}(r_{\mathrm{fv}})$, the key's first valid round. Slot indices $i$ are relative to $r_{\mathrm{fv}}$, so without it two registrations of one account would share every tweak. We call $(I, r_{\mathrm{fv}})$ the **key identity**. The tree domains (`HSf1`, `HSf2`, `HSsl`, `HSnd`) carry no secret and stay bound to $I$ only, which keeps them in one block.

> **Injective encoding (machine-checked):** The map from (domain, field tuple) to hash input is injective across all 12 domains (`HashInput.encode_injective` in `Domain.lean`). A hash input therefore determines its domain and every field, and inputs from different domains never coincide. The step encoding $\mathsf{enc}_8(s)$ is injective on $\mathcal{S}$ (`Step.toUInt8_injective`).

> **Account-bound multi-target tweaking:** Every keygen, chain, and tree hash includes the 32-byte account address $I$ alongside its slot/step/node position, while remaining $\le 109$ bytes—within a single 128-byte SHA-512/256 compression block (maximum 111 bytes before 17-byte SHA-512 padding). Binding the Merkle root to $I$ disallows sharing a single root across multiple accounts, and in return eliminates **both** the $O(N \cdot 2^d)$ per-key multi-target loss **and** the $O(U)$ cross-account multi-user loss in the ROM and QROM proofs (Sections 3.3–3.4).

---

## 2. Syntax: Mapping to an Indexed VRF

An Algorand sortition key instantiates an account-bound indexed VRF tuple $(\mathsf{KeyGen}, \mathsf{Map}, \mathsf{Eval}, \mathsf{Verify})$, together with deterministic auxiliary outputs $(\mathsf{TieBreak}, \mathsf{SeedOut})$ derived from the same revealed secret at `Propose`.

### 2.1 Public key validity, index space, and slot mapping $\mathsf{Map}$
A public key is a tuple $\mathsf{pk} = (\mathsf{root}, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$. We say $\mathsf{pk}$ is **well-formed** iff $\mathsf{root} \in \{0,1\}^{256}$, $I \in \{0,1\}^{256}$, $r_{\mathrm{fv}}, r_{\mathrm{lv}} \in \{0, \dots, 2^{64}-1\}$, $r_{\mathrm{lv}} \ge 1$, $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$, and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$. An implementation on 64-bit integers must test $r_{\mathrm{lv}} - r_{\mathrm{fv}} \le R_{\max} - 1$ before adding 1, so that $R$ cannot overflow. The condition $r_{\mathrm{lv}} \ge 1$ excludes the legacy "no expiry" encoding $r_{\mathrm{lv}} = 0$. For a well-formed key, $d \le d_{\max} \le 63$, so leaf indices, node positions and levels fit their $\mathsf{enc}_{64}$ / $\mathsf{enc}_8$ fields without wrapping (`deriveTreeParams_d_le_63`, `nodePos_toUInt64_faithful`, `level_toUInt8_faithful` in `Spec.lean`).

A logical query index is $\mathsf{idx} = (r, p, s)$ with $r \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$, $p \in \{0, \dots, 2^{64}-1\}$, and $s \in \mathcal{S}$. Define the public deterministic map $\mathsf{Map}(\mathsf{pk}, \mathsf{idx}) \to (i, \tau)$ where $i \in \{0, \dots, 2^d - 1\}$ is the leaf index and $\tau$ is the in-slot position:

$$
i = \begin{cases}
(r - r_{\mathrm{fv}}) \cdot P + p & \text{if } p < P \\
R \cdot P + \big(\mathsf{uint}_{256}\!\big(H(\text{"HSpl"} \parallel I \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p))\big) \bmod M\big) & \text{if } p \ge P
\end{cases}
$$

$$
\tau = \begin{cases}
(\mathsf{ord},\ s + 1) & \text{if } s \in \{0, \dots, 38\} \\
(\mathsf{fr},\ s) & \text{if } s \in \{253, 254, 255\}
\end{cases}
$$

Here $\mathsf{uint}_{256}(\cdot)$ interprets a 32-byte digest as a big-endian unsigned integer. Note that $\mathsf{Map}$ is injective on the main region ($p < P$, which maps to $[0, R \cdot P)$) and many-to-one on the pool region ($p \ge P$, which maps to $[R \cdot P, 2^d)$). The two regions are strictly disjoint.

### 2.2 Algorithms
- **$\mathsf{KeyGen}(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}}) \to (\mathsf{pk}, \mathsf{sk})$:**
  1. Verify $r_{\mathrm{fv}}, r_{\mathrm{lv}} \in \{0, \dots, 2^{64}-1\}$, $r_{\mathrm{lv}} \ge 1$, $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$, and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$; compute $(d, M)$ from $(R, P, \rho, M_{\min})$.
  2. Sample $K \xleftarrow{\$} \{0,1\}^\lambda$, fresh and independent for every invocation. $K$ is never reused across registrations.
  3. For each $i \in \{0, \dots, 2^d - 1\}$:
     - $c_{i, N} \gets H(\text{"HScp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i))$; for $k = N - 1$ down to $0$, $c_{i, k} \gets H(\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel c_{i, k+1})$.
     - For $j \in \mathcal{F}$, $\mathsf{fr}_i[j] \gets H(\text{"HSfp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j))$ and $\mathsf{fl}_i[j] \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_i[j])$.
     - $f_{1, i} \gets H(\text{"HSf1"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{fl}_i[\mathsf{Redo}] \parallel \mathsf{fl}_i[\mathsf{Down}])$, $\mathsf{fr\_root}_i \gets H(\text{"HSf2"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{fl}_i[\mathsf{Late}] \parallel f_{1, i})$.
     - $\mathsf{leaf}_i \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel c_{i, 0} \parallel \mathsf{fr\_root}_i)$.
  4. Build the depth-$d$ binary Merkle tree bottom-up: set $v_{0, i} = \mathsf{leaf}_i$; for $\mathsf{lvl} = 1, \dots, d$ and $\mathsf{pos} = 0, \dots, 2^{d-\mathsf{lvl}} - 1$, compute
     $$v_{\mathsf{lvl}, \mathsf{pos}} \gets H(\text{"HSnd"} \parallel I \parallel \mathsf{enc}_8(\mathsf{lvl}) \parallel \mathsf{enc}_{64}(\mathsf{pos}) \parallel v_{\mathsf{lvl}-1, 2\mathsf{pos}} \parallel v_{\mathsf{lvl}-1, 2\mathsf{pos}+1}).$$
     Set $\mathsf{root} = v_{d, 0}$.
  5. Return $\mathsf{pk} = (\mathsf{root}, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$ and $\mathsf{sk} = K$.

- **$\mathsf{Eval}(\mathsf{sk}, \mathsf{pk}, \mathsf{idx}, Q) \to (y, \pi)$:**
  1. Compute $(i, \tau) \gets \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$.
  2. Derive the revealed value $\mathsf{val}$ and canonical in-slot sibling tuple $\mathsf{sib}_{\mathrm{in}}$:
     - If $\tau = (\mathsf{ord}, k)$: $\mathsf{val} = c_{i, k}$ and $\mathsf{sib}_{\mathrm{in}} = (\mathsf{fr\_root}_i) \in (\{0,1\}^\lambda)^1$.
     - If $\tau = (\mathsf{fr}, \mathsf{Late})$: $\mathsf{val} = \mathsf{fr}_i[\mathsf{Late}]$ and $\mathsf{sib}_{\mathrm{in}} = (f_{1, i}, c_{i, 0}) \in (\{0,1\}^\lambda)^2$.
     - If $\tau = (\mathsf{fr}, \mathsf{Redo})$: $\mathsf{val} = \mathsf{fr}_i[\mathsf{Redo}]$ and $\mathsf{sib}_{\mathrm{in}} = (\mathsf{fl}_i[\mathsf{Down}], \mathsf{fl}_i[\mathsf{Late}], c_{i, 0}) \in (\{0,1\}^\lambda)^3$.
     - If $\tau = (\mathsf{fr}, \mathsf{Down})$: $\mathsf{val} = \mathsf{fr}_i[\mathsf{Down}]$ and $\mathsf{sib}_{\mathrm{in}} = (\mathsf{fl}_i[\mathsf{Redo}], \mathsf{fl}_i[\mathsf{Late}], c_{i, 0}) \in (\{0,1\}^\lambda)^3$.
  3. Collect the $d$-element Merkle authentication path $\mathsf{path}_i = (w_1, \dots, w_d) \in (\{0,1\}^\lambda)^d$, where $w_{\mathsf{lvl}} = v_{\mathsf{lvl}-1, \lfloor i / 2^{\mathsf{lvl}-1} \rfloor \oplus 1}$.
  4. Compute $y \gets H(\text{"HSso"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$ and $\pi \gets (\mathsf{val}, \mathsf{sib}_{\mathrm{in}}, \mathsf{path}_i)$.
  5. Return $(y, \pi)$.

- **Auxiliary outputs (for $s = \mathsf{Propose}$, where $\mathsf{val} = c_{i, 1}$):**
  - $\mathsf{TieBreak}(\mathsf{val}, I, Q, \mathsf{idx}, \mathsf{iter}) \coloneqq H(\text{"HStb"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s) \parallel \mathsf{enc}_{64}(\mathsf{iter}))$ for $\mathsf{iter} \in \{1, \dots, w\}$ (with $w < 2^{64}$).
  - $\mathsf{SeedOut}(\mathsf{val}, I, Q, r) \coloneqq H(\text{"HSsd"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r))$ (used only when $p = 0$).

- **$\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y, \pi) \to \{0, 1\}$:**
  1. Check that $\mathsf{pk}$ is well-formed, $Q \in \{0,1\}^{256}$, $r_{\mathrm{fv}} \le r \le r_{\mathrm{lv}}$, $p \in \{0, \dots, 2^{64}-1\}$, and $s \in \mathcal{S}$; otherwise return $0$. Compute $(d, M)$ and $(i, \tau) \gets \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$.
  2. Enforce canonical proof parsing: check $\mathsf{val} \in \{0,1\}^\lambda$, $|\mathsf{path}_i| = d$ with each $w_{\mathsf{lvl}} \in \{0,1\}^\lambda$, and $|\mathsf{sib}_{\mathrm{in}}| = 1$ if $\tau = (\mathsf{ord}, k)$, $2$ if $\tau = (\mathsf{fr}, \mathsf{Late})$, or $3$ if $\tau \in \{(\mathsf{fr}, \mathsf{Redo}), (\mathsf{fr}, \mathsf{Down})\}$; otherwise return $0$.
  3. Recompute $\mathsf{leaf}_i'$ deterministically from $(\mathsf{val}, \mathsf{sib}_{\mathrm{in}})$:
     - If $\tau = (\mathsf{ord}, k)$ with $\mathsf{sib}_{\mathrm{in}} = (\tilde{f})$: set $u_k = \mathsf{val}$; for $t = k - 1$ down to $0$, set $u_t \gets H(\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(t) \parallel u_{t+1})$; set $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel u_0 \parallel \tilde{f})$.
     - If $\tau = (\mathsf{fr}, \mathsf{Late})$ with $\mathsf{sib}_{\mathrm{in}} = (\tilde{f}_1, \tilde{c}_0)$: compute $\tilde{\ell} \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(\mathsf{Late}) \parallel \mathsf{val})$, $\tilde{f}_2 \gets H(\text{"HSf2"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{\ell} \parallel \tilde{f}_1)$, $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{c}_0 \parallel \tilde{f}_2)$.
     - If $\tau = (\mathsf{fr}, \mathsf{Redo})$ (resp. $\mathsf{Down}$) with $\mathsf{sib}_{\mathrm{in}} = (\tilde{s}_1, \tilde{s}_2, \tilde{c}_0)$: compute $\tilde{\ell} \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{val})$, $\tilde{f}_1 \gets H(\text{"HSf1"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{\ell} \parallel \tilde{s}_1)$ (resp. $\tilde{s}_1 \parallel \tilde{\ell}$), $\tilde{f}_2 \gets H(\text{"HSf2"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{s}_2 \parallel \tilde{f}_1)$, $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{c}_0 \parallel \tilde{f}_2)$.
  4. Recompute $\mathsf{root}'$ from $(\mathsf{leaf}_i', \mathsf{path}_i)$: set $h_0 = \mathsf{leaf}_i'$ and $\mathsf{cur}_0 = i$. For $\mathsf{lvl} = 1, \dots, d$:
     - Let $\mathsf{pos} = \lfloor \mathsf{cur}_{\mathsf{lvl}-1} / 2 \rfloor$ and $b_{\mathsf{lvl}} = \mathsf{cur}_{\mathsf{lvl}-1} \bmod 2$.
     - Set $(\mathsf{left}, \mathsf{right}) = (h_{\mathsf{lvl}-1}, w_{\mathsf{lvl}})$ if $b_{\mathsf{lvl}} = 0$, else $(w_{\mathsf{lvl}}, h_{\mathsf{lvl}-1})$.
     - Compute $h_{\mathsf{lvl}} \gets H(\text{"HSnd"} \parallel I \parallel \mathsf{enc}_8(\mathsf{lvl}) \parallel \mathsf{enc}_{64}(\mathsf{pos}) \parallel \mathsf{left} \parallel \mathsf{right})$ and set $\mathsf{cur}_{\mathsf{lvl}} = \mathsf{pos}$.
     - Set $\mathsf{root}' = h_d$.
  5. Return $1$ iff $\mathsf{root}' = \mathsf{root}$ and $y = H(\text{"HSso"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$.

- **$\mathsf{VerifyOpening}(\mathsf{pk}, \mathsf{idx}, \pi) \to \{0, 1\}$:** steps 1–4 of $\mathsf{Verify}$ (without the check on $Q$) followed by the test $\mathsf{root}' = \mathsf{root}$. It involves neither $Q$ nor $y$, and $\mathsf{Verify}$ accepts iff $\mathsf{VerifyOpening}$ accepts and $y$ is the `HSso` hash of $\mathsf{val}$. `verifyProposer` runs $\mathsf{VerifyOpening}$ on the slot-$(r, 0)$ opening that replaces `SeedProof` (and, per [SPEC.md](./SPEC.md) §4.6, also computes `HSso` to enforce period-0 propose weight $\ge 1$).

**Wire encoding and modelling boundary.** On the wire, $\pi$ is the byte string $\mathsf{val} \parallel \mathsf{sib}_{\mathrm{in}} \parallel \mathsf{path}_i$ of exactly $(2 + d)$, $(3 + d)$ or $(4 + d)$ 32-byte fields ([SPEC.md](./SPEC.md) §4.5); since $d$ and $\tau$ are fixed by $(\mathsf{pk}, \mathsf{idx})$, this encoding is a bijection with the structured proof. The definitions and theorems here, and the Lean development, are stated over the structured proof and a typed step $s \in \mathcal{S}$. They do not model the byte parser.

---

## 3. Formal Security Definitions and Proofs

### 3.1 Completeness (Correctness)

**Proposition 1 (Perfect Completeness).** *For every account $I \in \{0,1\}^{256}$, every valid range $[r_{\mathrm{fv}}, r_{\mathrm{lv}}]$ with $r_{\mathrm{lv}} \ge 1$ and $1 \le r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$, every $\mathsf{idx} = (r, p, s)$ with $r \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$, $p \in \{0, \dots, 2^{64}-1\}$, $s \in \mathcal{S}$, and every $Q \in \{0,1\}^{256}$:*

$$
\Pr\!\left[
\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y, \pi) = 1
\ :\
\begin{array}{l}
(\mathsf{pk}, \mathsf{sk}) \gets \mathsf{KeyGen}(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}}), \\
(y, \pi) \gets \mathsf{Eval}(\mathsf{sk}, \mathsf{pk}, \mathsf{idx}, Q)
\end{array}
\right] = 1.
$$

*Proof.* By definition of $d$ and $M$, $R \cdot P + M = 2^d$ with $M \ge M_{\mathrm{base}} \ge M_{\min} > 0$, so $\mathsf{Map}(\mathsf{pk}, \mathsf{idx})$ always yields $i \in \{0, \dots, 2^d - 1\}$. In step 3 of $\mathsf{Verify}$, the chain or fast-recovery hashes match the exact inputs used in $\mathsf{KeyGen}$, giving $\mathsf{leaf}_i' = \mathsf{leaf}_i = v_{0, i}$. By induction on $\mathsf{lvl} = 1, \dots, d$, $\mathsf{cur}_{\mathsf{lvl}-1} = \lfloor i / 2^{\mathsf{lvl}-1} \rfloor$, so $w_{\mathsf{lvl}} = v_{\mathsf{lvl}-1, \mathsf{cur}_{\mathsf{lvl}-1} \oplus 1}$ is placed on the right iff $\mathsf{cur}_{\mathsf{lvl}-1}$ is even and on the left iff it is odd, yielding $h_{\mathsf{lvl}} = v_{\mathsf{lvl}, \mathsf{pos}}$ and hence $\mathsf{root}' = v_{d, 0} = \mathsf{root}$. Finally, $\mathsf{Eval}$ and $\mathsf{Verify}$ evaluate the identical `HSso` hash on $\mathsf{val}$. $\square$

---

### 3.2 Modified Uniqueness (Malicious-Key)

**Definition (Malicious-Key Uniqueness).** An iVRF satisfies *malicious-key uniqueness* if for every efficient adversary $\mathcal{A}$, the following advantage is negligible:

$$
\mathsf{Adv}^{\mathrm{uniq}}_{\mathcal{A}}(\lambda) = \Pr\!\left[
\begin{array}{l}
(\mathsf{pk}, \mathsf{idx}, Q, (y_1, \pi_1), (y_2, \pi_2)) \gets \mathcal{A}(1^\lambda) : \\
y_1 \neq y_2 \ \land\ \mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_1, \pi_1) = 1 \ \land\ \mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_2, \pi_2) = 1
\end{array}
\right].
$$

Here $\mathsf{pk}$ is chosen arbitrarily by $\mathcal{A}$ (no honest $\mathsf{KeyGen}$), and uniqueness holds uniformly over both the main region ($p < P$) and the pool region ($p \ge P$).

**Theorem 1 (Uniqueness from Collision Resistance).** *For any adversary $\mathcal{A}$ against malicious-key uniqueness running in time $t_{\mathcal{A}}$, there exists an explicit collision-finding adversary $\mathcal{B}$ running in time $t_{\mathcal{B}} = t_{\mathcal{A}} + O(N + d)$ hash evaluations such that:*

$$
\mathsf{Adv}^{\mathrm{uniq}}_{\mathcal{A}}(\lambda) \le \mathsf{Adv}^{\mathrm{CR}}_{H, \mathcal{B}}(\lambda) \coloneqq \Pr\!\left[(m_1, m_2) \gets \mathcal{B}(1^\lambda) : m_1 \neq m_2 \ \land\ H(m_1) = H(m_2)\right].
$$

*Proof.* Construct $\mathcal{B}(1^\lambda)$ as follows:
1. Run $(\mathsf{pk}, \mathsf{idx}, Q, (y_1, \pi_1), (y_2, \pi_2)) \gets \mathcal{A}(1^\lambda)$.
2. Run $\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_1, \pi_1)$ and $\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_2, \pi_2)$. If either returns $0$ or $y_1 = y_2$, abort and output $\bot$.
3. Otherwise, both verifications succeed on the same well-formed $\mathsf{pk}$ and valid $\mathsf{idx}$, so both compute the exact same $(d, M)$ and $(i, \tau) = \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$, and both proofs parse with identical canonical lengths.
4. Record the deterministic sequence of $T$ hash inputs and outputs computed in steps 3–4 of $\mathsf{Verify}$ for proof $\beta \in \{1, 2\}$, denoted $(m^{(\beta)}_1, \dots, m^{(\beta)}_T)$ and $h^{(\beta)}_t = H(m^{(\beta)}_t)$ for $t = 1, \dots, T$:
   - If $\tau = (\mathsf{ord}, k)$: $T = k + 1 + d$ ($k$ calls to `HSch` from $k-1$ down to $0$, one `HSsl`, and $d$ calls to `HSnd`).
   - If $\tau = (\mathsf{fr}, \mathsf{Late})$: $T = 3 + d$ (`HSfl`, `HSf2`, `HSsl`, and $d$ calls to `HSnd`).
   - If $\tau \in \{(\mathsf{fr}, \mathsf{Redo}), (\mathsf{fr}, \mathsf{Down})\}$: $T = 4 + d$ (`HSfl`, `HSf1`, `HSf2`, `HSsl`, and $d$ calls to `HSnd`).
5. Find the smallest index $t^* \in \{1, \dots, T\}$ such that $h^{(1)}_{t^*} = h^{(2)}_{t^*}$, and output $(m^{(1)}_{t^*}, m^{(2)}_{t^*})$.

We verify that $\mathcal{B}$ succeeds whenever $\mathcal{A}$ wins:
- Because $y_1 \neq y_2$ and both equal $H(\text{"HSso"} \parallel \mathsf{val}_\beta \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$ with identical $(I, Q, r, p, s)$, we must have $\mathsf{val}_1 \neq \mathsf{val}_2$.
- At step $t = 1$, $\mathsf{val}_\beta$ occupies the final 32 bytes of the fixed-length input $m^{(\beta)}_1$ (`HSch` or `HSfl`), so $\mathsf{val}_1 \neq \mathsf{val}_2 \implies m^{(1)}_1 \neq m^{(2)}_1$.
- At step $t = T$, both verifications accept, so $h^{(1)}_T = \mathsf{root} = h^{(2)}_T$. Hence the set $\{t \in \{1, \dots, T\} : h^{(1)}_t = h^{(2)}_t\}$ is non-empty, and its minimum $t^*$ is well-defined.
- If $t^* = 1$, we already have $m^{(1)}_1 \neq m^{(2)}_1$ and $H(m^{(1)}_1) = H(m^{(2)}_1)$.
- If $t^* > 1$, minimality of $t^*$ implies $h^{(1)}_{t^*-1} \neq h^{(2)}_{t^*-1}$. At step $t^*$, both verifications use the exact same domain tag, account $I$, indices, and bit direction $b_{\mathsf{lvl}}$, and embed $h^{(\beta)}_{t^*-1}$ into the exact same fixed-length byte slice of $m^{(\beta)}_{t^*}$. Therefore $h^{(1)}_{t^*-1} \neq h^{(2)}_{t^*-1} \implies m^{(1)}_{t^*} \neq m^{(2)}_{t^*}$, while $H(m^{(1)}_{t^*}) = h^{(1)}_{t^*} = h^{(2)}_{t^*} = H(m^{(2)}_{t^*})$.

In all cases $\mathcal{B}$ outputs a valid collision for $H$ whenever $\mathcal{A}$ wins. $\square$

*Corollary 1 ($Q$-independent opening and auxiliary-output uniqueness).* Suppose an adversary outputs $(\mathsf{pk}, \mathsf{idx}, \pi_1, \pi_2)$ with $\pi_1 \neq \pi_2$ such that $\mathsf{VerifyOpening}(\mathsf{pk}, \mathsf{idx}, \pi_1) = 1$ and $\mathsf{VerifyOpening}(\mathsf{pk}, \mathsf{idx}, \pi_2) = 1$. This covers any pair accepted by $\mathsf{Verify}$ under seeds $Q_1, Q_2$, equal or not, and the openings accepted by `verifyProposer`. Because steps 3–4 of $\mathsf{Verify}$ do not depend on $Q$ and inject every field of $(\mathsf{val}, \mathsf{sib}_{\mathrm{in}}, \mathsf{path}_i)$ into a distinct fixed-length byte slice of some hash input $m_t$ ($t \in \{1, \dots, T\}$), $\pi_1 \neq \pi_2$ implies there exists at least one index $t_0 \in \{1, \dots, T\}$ with $m^{(1)}_{t_0} \neq m^{(2)}_{t_0}$. Since $h^{(1)}_T = \mathsf{root} = h^{(2)}_T$, the minimum $t^* = \min\{t \ge t_0 : h^{(1)}_t = h^{(2)}_t\}$ is well-defined and satisfies $m^{(1)}_{t^*} \neq m^{(2)}_{t^*}$ (directly if $t^* = t_0$, or from $h^{(1)}_{t^*-1} \neq h^{(2)}_{t^*-1}$ if $t^* > t_0$), yielding a collision in $H$ under the same reduction runtime. In particular, the entire opening $(\mathsf{val}, \mathsf{sib}_{\mathrm{in}}, \mathsf{path}_i)$ is uniquely bound to $(\mathsf{pk}, \mathsf{idx})$ across all $Q$, and for any fixed $(\mathsf{pk}, \mathsf{idx}, Q)$ all tie-breaking digests $\mathsf{TieBreak}(\mathsf{val}, \dots, \mathsf{iter})$ and the period-0 seed input $\mathsf{SeedOut}(\mathsf{val}, I, Q, r)$ are uniquely bound except with collision probability.

*Scope.* Theorem 1 and Corollary 1 bind the **credential**: the opening and the outputs derived from it. They do not bind a proposal. A proposer can sign any number of block payloads with one credential; that is equivocation, handled by agreement, and nothing in the Merkle commitment prevents it.

---

### 3.3 Multi-User Adaptive-Corruption Pseudorandomness (ROM)

In vanilla iVRF (Esgin et al.), the challenge index $\mathsf{idx}^*$ must simply never have been queried to $\mathsf{Eval}$. Because our construction uses a hash chain inside each slot (so querying $k$ reveals $c_1 \dots c_{k-1}$), a many-to-one pool map (so two recovery periods can share a leaf $i$), and auxiliary `Propose` outputs (`HStb`/`HSsd`), we define a **multi-user, adaptive-corruption, partial-order & pool-aware pseudorandomness** game.

**Keys, not accounts.** Accounts rotate keys, so the game is over registered keys, and an account may register any number of them. Each registration samples a fresh master seed. A key has a key identity $(I, r_{\mathrm{fv}})$, and several keys may share one: nothing on the ledger prevents an account from re-registering with a first valid round it used before. To keep notation light, a subscript or oracle argument written $I$ in Sections 3.3–3.4 stands for one registered key: $K_I$, $\mathsf{pk}_I$, $c_{I, i, k}$, $\mathcal{U}$, $\mathcal{C}$ and $\mathcal{Q}_{\mathrm{eval}}[I]$ are all per key, and every `HScp`/`HSfp`/`HSch`/`HSfl` input carries that key's $r_{\mathrm{fv}}$. Three quantities measure rotation:

- $m_{\mathrm{id}} \ge 1$: the largest number of registered keys sharing one key identity;
- $m_{\mathrm{ov}} \ge 1$: the largest number of registered keys of one account whose validity ranges contain a common round. Keys sharing an identity all contain round $r_{\mathrm{fv}}$, so $m_{\mathrm{id}} \le m_{\mathrm{ov}}$;
- $n_{\mathrm{pair}}$: the number of unordered pairs of registered keys that share a key identity ($n_{\mathrm{pair}} = 0$ when identities are distinct, and $n_{\mathrm{pair}} \le U (m_{\mathrm{id}} - 1) / 2$ in general).

Define the coincidence term
$$\varepsilon_{\mathrm{coll}} \coloneqq \frac{n_{\mathrm{pair}} \cdot \big(L_{\max} (N + 3) + 1\big)}{2^\lambda}, \qquad L_{\max} = 2^{d_{\max}},$$
which bounds the probability that two keys sharing an identity hold the same master seed or the same secret at the same position. Under the recommended parameters $L_{\max}(N + 3) + 1 < 2^{32}$, so $\varepsilon_{\mathrm{coll}} < n_{\mathrm{pair}} \cdot 2^{-224}$.

**Definition (Unexposed Challenge).** Given $\mathsf{pk}_I$, a challenge index $\mathsf{idx}^*$, and the set $\mathcal{Q}_{\mathrm{eval}}[I]$ of indices queried to $\mathcal{O}_{\mathrm{eval}}$ for account $I$, let $(i^*, \tau^*) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx}^*)$. We say $\mathsf{Unexposed}(\mathsf{pk}_I, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I]) = 1$ iff for every $\mathsf{idx} \in \mathcal{Q}_{\mathrm{eval}}[I]$ with $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx})$ and $i = i^*$:
- if $\tau^* = (\mathsf{ord}, k^*)$, then $\tau$ is **not** $(\mathsf{ord}, k)$ with $k \ge k^*$ *(earlier ordered steps $k < k^*$ and fast-recovery steps on $i^*$ remain allowed)*;
- if $\tau^* = (\mathsf{fr}, j^*)$, then $\tau \neq (\mathsf{fr}, j^*)$ *(ordered steps and the other two fast-recovery steps on $i^*$ remain allowed)*.

**Definition (Multi-User Adaptive-Corruption Pseudorandomness).** Fix a random oracle $H$ and bit $b \in \{0, 1\}$. The experiment $\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ runs with an adversary $\mathcal{A}$ making at most $q_H$ queries to $H$, registering up to $U$ honest keys, and making adaptive queries to the following oracles:

- **$\mathcal{O}_{\mathrm{keygen}}(I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$:** If $r_{\mathrm{fv}}, r_{\mathrm{lv}} \in \{0, \dots, 2^{64}-1\}$, $r_{\mathrm{lv}} \ge 1$, and $1 \le r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$, run $(\mathsf{pk}_I, K_I) \gets \mathsf{KeyGen}^H(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$, add $I$ to the registered set $\mathcal{U}$, initialize $\mathcal{Q}_{\mathrm{eval}}[I] \gets \emptyset$, and return $\mathsf{pk}_I$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{corrupt}}(I)$:** If $I \in \mathcal{U}$, add $I$ to the corrupted set $\mathcal{C}$ and return the master seed $K_I$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{eval}}(I, \mathsf{idx}, Q)$:** If $I \in \mathcal{U}$, $Q \in \{0,1\}^{256}$, and $\mathsf{idx}$ is valid for $\mathsf{pk}_I$, record $\mathsf{idx} \in \mathcal{Q}_{\mathrm{eval}}[I]$ and return $\mathsf{Eval}^H(K_I, \mathsf{pk}_I, \mathsf{idx}, Q)$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$** *(callable once)*: Verify $I^* \in \mathcal{U}$, $Q^* \in \{0,1\}^{256}$, $\mathsf{idx}^* = (r^*, p^*, s^*)$ is valid for $\mathsf{pk}_{I^*}$, and $w^* \in \{0, \dots, w_{\max}\}$ with $w_{\max} < 2^{64}$ (the number of `HStb` tie-breaking hashes requested when $s^* = \mathsf{Propose}$). Let $(i^*, \tau^*) \gets \mathsf{Map}^H(\mathsf{pk}_{I^*}, \mathsf{idx}^*)$ and let $\mathsf{val}^*$ be user $I^*$'s secret at $(i^*, \tau^*)$.
  - If $b = 0$: compute $y^* \gets H(\text{"HSso"} \parallel \mathsf{val}^* \parallel I^* \parallel Q^* \parallel \mathsf{enc}_{64}(r^*) \parallel \mathsf{enc}_{64}(p^*) \parallel \mathsf{enc}_8(s^*))$. If $s^* = \mathsf{Propose}$, also compute $t^*_{\mathsf{iter}} \gets \mathsf{TieBreak}^H(\mathsf{val}^*, I^*, Q^*, \mathsf{idx}^*, \mathsf{iter})$ for $\mathsf{iter} = 1, \dots, w^*$, and if $p^* = 0$, compute $z^* \gets \mathsf{SeedOut}^H(\mathsf{val}^*, I^*, Q^*, r^*)$.
  - If $b = 1$: sample $y^* \xleftarrow{\$} \{0,1\}^\lambda$ (and each $t^*_{\mathsf{iter}} \xleftarrow{\$} \{0,1\}^\lambda$ if $s^* = \mathsf{Propose}$, and $z^* \xleftarrow{\$} \{0,1\}^\lambda$ if $s^* = \mathsf{Propose} \land p^* = 0$) independently and uniformly.
  - Return $(y^*, (t^*_1, \dots, t^*_{w^*}), z^*)$ (omitting auxiliary fields when not applicable).

At the end of the execution, $\mathcal{A}$ outputs a bit $b' \in \{0, 1\}$. The experiment outputs $b'$ if $\mathcal{O}_{\mathrm{chal}}$ was called once, $I^* \notin \mathcal{C}$, and $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 1$; otherwise it outputs $0$. Define the distinguishing advantage:

$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \coloneqq \left|\Pr\!\left[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, 0}_{\mathcal{A}}(\lambda) = 1\right] - \Pr\!\left[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, 1}_{\mathcal{A}}(\lambda) = 1\right]\right|.
$$

*(Note: Returning $0$ on freshness violation prevents trivial adversaries from inflating advantage via invalid queries; for a legitimate adversary that always preserves freshness, $\frac{1}{2}\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) = \left|\Pr[b' = b] - \frac{1}{2}\right|$.)*

**Theorem 2 (Multi-User Adaptive-Corruption Pseudorandomness in the ROM).** *Model $H$ as a random oracle. For any adversary $\mathcal{A}$ making at most $q_H$ queries to $H$ and any number of user registrations, corruptions, and evaluation queries:*

$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \le \frac{2\, m_{\mathrm{ov}}\, q_H + 2\,(m_{\mathrm{ov}} - 1)}{2^\lambda} + 2\,\varepsilon_{\mathrm{coll}}
\qquad\text{(equivalently, } \left|\Pr[b' = b] - \tfrac{1}{2}\right| \le \frac{m_{\mathrm{ov}}\, q_H + m_{\mathrm{ov}} - 1}{2^\lambda} + \varepsilon_{\mathrm{coll}}\text{ for legitimate } \mathcal{A}\text{).}
$$

*The bound is independent of the number of keys $U$, the tree size $L = 2^d$, the chain length $N$, and the number of evaluation/corruption queries. It depends on key rotation only through $m_{\mathrm{ov}}$, the number of one account's keys that are valid in the same round, and through $\varepsilon_{\mathrm{coll}}$. When an account's validity ranges do not overlap, $m_{\mathrm{ov}} = 1$ and $\varepsilon_{\mathrm{coll}} = 0$, and the bound is $2 q_H / 2^\lambda$.*

*Proof.* Fix $b \in \{0, 1\}$. Without loss of generality, modify $\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ so that the challenger immediately halts and outputs $0$ upon the first **freshness violation**, namely:
- calling $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ when $I^* \in \mathcal{C}$ or $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 0$ already holds (halting *before* computing or sampling the challenge response);
- calling $\mathcal{O}_{\mathrm{corrupt}}(I^*)$ after $\mathcal{O}_{\mathrm{chal}}$; or
- calling $\mathcal{O}_{\mathrm{eval}}(I^*, \mathsf{idx}, Q)$ after $\mathcal{O}_{\mathrm{chal}}$ such that $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 0$.

Because the original experiment outputs $0$ whenever freshness is violated, halting immediately leaves $\Pr[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda) = 1]$ strictly unchanged.

We bridge $G_0^b = \mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ directly to a single ideal game $G_1^b$ in one identical-until-bad hop (avoiding summing adaptive query-count random variables across separate games). In $G_0^b$, $H$ is implemented via a lazy table $T_H$; because the encoding of hash inputs is injective across all 12 domains (`HashInput.encode_injective`), queries from different domains never collide in $T_H$ (in particular, `HSpl` queries inside $\mathsf{Map}$ never overlap with any secret-bearing domain).

**Game $G_1^b$ (Deferred programming of all unrevealed secrets and ideal challenge).**
Modify $G_0^b$ as follows:
1. During $\mathcal{O}_{\mathrm{keygen}}(I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$, sample $K_I \xleftarrow{\$} \{0,1\}^\lambda$, **all** chain values $c_{I, i, N}, \dots, c_{I, i, 0} \xleftarrow{\$} \{0,1\}^\lambda$, and **all** fast-recovery pairs $(\mathsf{fr}_{I, i}[j], \mathsf{fl}_{I, i}[j]) \xleftarrow{\$} \{0,1\}^\lambda \times \{0,1\}^\lambda$ independently uniformly at random, **without** inserting any `HScp`, `HSfp`, `HSch`, or `HSfl` entries into $T_H$. Compute $f_{1, i}, \mathsf{fr\_root}_i, \mathsf{leaf}_i$, and the Merkle tree `HSnd` normally using $T_H$ (which only read the public values $c_{I, i, 0}$ and $\mathsf{fl}_{I, i}[j]$). Initialize $\mathsf{max\_ord}[I, i] \gets 0$ and $\mathsf{rev\_fr}[I, i] \gets \emptyset$ for all $i$.
2. On $\mathcal{O}_{\mathrm{eval}}(I, \mathsf{idx}, Q)$ with $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx})$ (if not halted):
   - If $\tau = (\mathsf{ord}, k)$ and $k > \mathsf{max\_ord}[I, i]$, retroactively program $T_H[\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(t) \parallel c_{I, i, t+1}] \gets c_{I, i, t}$ for $t = \mathsf{max\_ord}[I, i], \dots, k - 1$ (without overwriting existing entries) and set $\mathsf{max\_ord}[I, i] \gets k$.
   - If $\tau = (\mathsf{fr}, j)$ and $j \notin \mathsf{rev\_fr}[I, i]$, retroactively program $T_H[\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_{I, i}[j]] \gets \mathsf{fl}_{I, i}[j]$ (without overwriting) and add $j$ to $\mathsf{rev\_fr}[I, i]$.
   - Compute $y$ via $T_H$ on `HSso` and return $(y, \pi)$.
3. On $\mathcal{O}_{\mathrm{corrupt}}(I)$ (if not halted): retroactively program all remaining unprogrammed `HScp`, `HSfp`, `HSch`, and `HSfl` transitions of user $I$ into $T_H$ (without overwriting), set $\mathsf{max\_ord}[I, i] \gets N$ and $\mathsf{rev\_fr}[I, i] \gets \mathcal{F}$ for all $i$, and return $K_I$.
4. On $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ (if not halted): **regardless of $b$**, sample $y^*$ (and each $t^*_{\mathsf{iter}}$ and $z^*$, when applicable) independently and uniformly from $\{0,1\}^\lambda$, without reading or modifying $T_H$.

Define $\mathsf{Coll}$ as the event that two registered keys sharing a key identity have equal master seeds, equal chain values $c_{\cdot, i, k}$ at the same $(i, k)$ with $1 \le k \le N$, or equal fast-recovery secrets $\mathsf{fr}_{\cdot, i}[j]$ at the same $(i, j)$. These are exactly the values that enter a keygen-domain hash input, so if $\mathsf{Coll}$ does not occur, all keygen-domain inputs of all registered keys are pairwise distinct and the retroactive programming below never targets the same point twice.

Define $\mathsf{Coll}_{\mathrm{out}}$ as the event that, on a non-halting $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ call, some other registered key $\mathsf{pk}'$ of the same account whose validity range contains $r^*$ (registered before or after the challenge) holds, at $\mathsf{Map}(\mathsf{pk}', \mathsf{idx}^*)$, a secret equal to $\mathsf{val}^*$. The output domains name the account but not the key, so this is exactly when an $\mathcal{O}_{\mathrm{eval}}$ query on $\mathsf{pk}'$ at $(\mathsf{idx}^*, Q^*)$ would evaluate the challenge `HSso` input.

Define the combined bad event $\mathsf{Bad}$ as the event that some RO query $x$ of $\mathcal{A}$ (out of at most $q_H$ queries) hits an unrevealed secret of a registered user $I$ (either queried *after* $\mathcal{O}_{\mathrm{keygen}}(I)$ while still unrevealed, or queried *before* $\mathcal{O}_{\mathrm{keygen}}(I)$ and later matching the freshly sampled secret when $\mathcal{O}_{\mathrm{keygen}}(I)$ runs):
- `HScp` / `HSfp`: $x = \text{"HScp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i)$ or $\text{"HSfp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j)$ with $I \notin \mathcal{C}$ at the time of the query and $K = K_I$;
- `HSch`: $x = \text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel v$ with $v = c_{I, i, k+1}$ unrevealed ($I \notin \mathcal{C}$ and either $I \notin \mathcal{U}$ yet or $k + 1 > \mathsf{max\_ord}[I, i]$);
- `HSfl`: $x = \text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel v$ with $v = \mathsf{fr}_{I, i}[j]$ unrevealed ($I \notin \mathcal{C}$ and either $I \notin \mathcal{U}$ yet or $j \notin \mathsf{rev\_fr}[I, i]$);
- `HSso` / `HStb` / `HSsd`: $x$ parses as one of the three output domains for account $I$ and index $(r, p, s)$ (taking $(r, 0, \mathsf{Propose})$ for `HSsd`), with $I \notin \mathcal{C}$ at the time of the query, and $v$ equals the unrevealed secret at $(i, \tau) = \mathsf{Map}(\mathsf{pk}, (r, p, s))$ for some key $\mathsf{pk}$ of that account whose validity range contains $r$, whether that key is already registered at query time or is registered later.

**Identical-until-$(\mathsf{Bad} \lor \mathsf{Coll} \lor \mathsf{Coll}_{\mathrm{out}})$ equivalence.** Conditioned on $\neg\mathsf{Bad} \land \neg\mathsf{Coll} \land \neg\mathsf{Coll}_{\mathrm{out}}$:
1. In $G_0^b$, all `HScp`, `HSfp`, `HSch`, and `HSfl` inputs evaluated across all $\mathcal{O}_{\mathrm{keygen}}$ calls are pairwise distinct (the encoding is injective, so inputs of keys with different identities differ in the $(I, r_{\mathrm{fv}})$ fields and inputs at different positions differ in $(i, k/j)$; for two keys sharing an identity, the `HScp`/`HSfp` inputs differ in $K$ and the `HSch`/`HSfl` inputs at the same position differ in the embedded secret, which is what $\neg\mathsf{Coll}$ states), and no pre-query by $\mathcal{A}$ hits them; hence by induction from $K_I$ down through $k = N, \dots, 0$ and $j \in \mathcal{F}$, every $c_{I, i, k}$, $\mathsf{fr}_{I, i}[j]$, and $\mathsf{fl}_{I, i}[j]$ is freshly uniform and mutually independent—matching $G_1^b$.
2. Every retroactive programming in $G_1^b$ during $\mathcal{O}_{\mathrm{eval}}$ or $\mathcal{O}_{\mathrm{corrupt}}$ writes to an unqueried slot of $T_H$.
3. On a non-halting $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ call (for $b = 0$), freshness guarantees that $\mathsf{val}^*$ has not been revealed and will not be revealed before halting, no prior or subsequent $\mathcal{O}_{\mathrm{eval}}$ query hits the exact challenge `HSso` input (a key of a different account differs in the address field; another key $\mathsf{pk}'$ of the same account differs in the `val` field unless $\mathsf{Coll}_{\mathrm{out}}$ occurs; the challenged key itself with $\mathsf{Unexposed} = 1$ has $(i, \tau) \neq (i^*, \tau^*)$, hence $\mathsf{idx} \neq \mathsf{idx}^*$), and $\mathcal{O}_{\mathrm{eval}}$ never queries `HStb` or `HSsd`. Moreover, the `HSso`, `HStb` (for distinct $\mathsf{iter} \in \{1 \dots w^*\}$ with $w^* < 2^{64}$), and `HSsd` inputs are pairwise distinct. Thus, conditioned on $\neg\mathsf{Bad} \land \neg\mathsf{Coll}_{\mathrm{out}}$, all challenge outputs in $G_0^0$ are freshly uniform and independent of $\mathcal{A}$'s view—identical to $G_1^0$ (and for $b = 1$, challenge outputs are already uniform in both games).

Therefore $G_0^b$ and $G_1^b$ produce the identical output unless $\mathsf{Bad}$, $\mathsf{Coll}$ or $\mathsf{Coll}_{\mathrm{out}}$ occurs, so $|\Pr[G_0^b = 1] - \Pr[G_1^b = 1]| \le \Pr_{G_1^b}[\mathsf{Bad}] + \Pr_{G_1^b}[\mathsf{Coll}] + \Pr_{G_1^b}[\mathsf{Coll}_{\mathrm{out}}]$.

**Bounding $\Pr_{G_1^b}[\mathsf{Coll}_{\mathrm{out}}]$.** In $G_1^b$, $\mathsf{val}^*$ is unrevealed when $\mathcal{O}_{\mathrm{chal}}$ is called, so it is uniform and independent of $\mathcal{A}$'s view, of the adaptive choice of $(I^*, \mathsf{idx}^*)$, and of every other key's secrets (each key samples its own). At most $m_{\mathrm{ov}} - 1$ other keys of the account contain $r^*$, and each holds one secret at $\mathsf{Map}(\mathsf{pk}', \mathsf{idx}^*)$. A union bound gives $\Pr_{G_1^b}[\mathsf{Coll}_{\mathrm{out}}] \le (m_{\mathrm{ov}} - 1) / 2^\lambda$; it is $0$ when $m_{\mathrm{ov}} = 1$. (For a key $\mathsf{pk}'$ sharing the challenged key's identity, a coincidence at the same position is already part of $\mathsf{Coll}$; the union bound covers it regardless.)

**Bounding $\Pr_{G_1^b}[\mathsf{Coll}]$.** In $G_1^b$ all secrets of all keys are sampled independently and uniformly. A pair of keys sharing an identity has one master seed, at most $L_{\max} N$ chain positions and at most $3 L_{\max}$ fast-recovery positions in common, each coinciding with probability $2^{-\lambda}$. A union bound over the $n_{\mathrm{pair}}$ pairs gives $\Pr_{G_1^b}[\mathsf{Coll}] \le \varepsilon_{\mathrm{coll}}$.

**Bounding $\Pr_{G_1^b}[\mathsf{Bad}]$.** In $G_1^b$, every unrevealed secret ($K_I$, $c_{I, i, k}$ for $k > \mathsf{max\_ord}[I, i]$, $\mathsf{fr}_{I, i}[j]$ for $j \notin \mathsf{rev\_fr}[I, i]$) is information-theoretically independent of $\mathcal{A}$'s view at every query time $t \in \{1, \dots, q_H\}$. For each fixed query $x_t$:
- Its 4-byte domain tag selects at most one of the 7 secret-bearing domains (`HScp`, `HSfp`, `HSch`, `HSfl`, `HSso`, `HStb`, `HSsd`).
- **Keygen domains (`HScp`, `HSfp`, `HSch`, `HSfl`).** By injectivity of the encoding, $x_t$ names one key identity $(I, r_{\mathrm{fv}})$ and one position. At most $m_{\mathrm{id}}$ keys, registered before or after the query, have that identity, and each holds one secret at that position, uniform and independent of $x_t$. A union bound gives probability at most $m_{\mathrm{id}} / 2^\lambda \le m_{\mathrm{ov}} / 2^\lambda$.
- **Output domains (`HSso`, `HStb`, `HSsd`).** $x_t$ names an account address and a round $r$ but not $r_{\mathrm{fv}}$. At most $m_{\mathrm{ov}}$ keys of that account, registered before or after the query, have $r$ in their validity range, and for each of them $\mathsf{Map}$ fixes one $(i, \tau)$ and so one secret. A union bound gives probability at most $m_{\mathrm{ov}} / 2^\lambda$.

By a union bound over all $t \in \{1, \dots, q_H\}$ (holding for arbitrary adaptive $\mathcal{A}$):
$$\Pr_{G_1^b}[\mathsf{Bad}] \le \frac{m_{\mathrm{ov}}\, q_H}{2^\lambda}, \qquad\text{hence}\qquad \left|\Pr[G_0^b = 1] - \Pr[G_1^b = 1]\right| \le \frac{m_{\mathrm{ov}}\, q_H + m_{\mathrm{ov}} - 1}{2^\lambda} + \varepsilon_{\mathrm{coll}}.$$

**Final step.** In $G_1^b$, the bit $b$ is never used anywhere in the experiment, so $\Pr[G_1^0 = 1] = \Pr[G_1^1 = 1]$. By the triangle inequality:
$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda)
= \left|\Pr[G_0^0 = 1] - \Pr[G_0^1 = 1]\right|
\le \left|\Pr[G_0^0 = 1] - \Pr[G_1^0 = 1]\right| + \left|\Pr[G_1^1 = 1] - \Pr[G_0^1 = 1]\right|
\le \frac{2\, m_{\mathrm{ov}}\, q_H + 2\,(m_{\mathrm{ov}} - 1)}{2^\lambda} + 2\,\varepsilon_{\mathrm{coll}}. \quad \square
$$

> **Remark on key rotation.** Binding $r_{\mathrm{fv}}$ into the four keygen domains means keys with different first valid rounds never share a tweak, so ordinary rotation costs nothing in those domains. The factor $m_{\mathrm{ov}}$ arises in three places: the output domains name the account and round but not the key (so an adversary query, and the honest evaluation of another key of the account at the challenge index, can each test several keys' secrets), and keys that repeat a key identity share keygen tweaks. All are handled by the union bounds above; the evaluation term $\mathsf{Coll}_{\mathrm{out}}$ is charged once per challenge, not per evaluation query. Repeating an identity is therefore covered, at the cost of $m_{\mathrm{id}} \le m_{\mathrm{ov}}$ and the negligible $\varepsilon_{\mathrm{coll}}$, and no consensus rule against it is needed. Such a rule would in any case need new ledger state, since an account record holds only its current key.
>
> **What the theorem requires: a fresh $K$ per registration.** The game samples $K$ independently for every key, and no protocol check can enforce that. If the same $K$ is used for two registrations with the same key identity and different $r_{\mathrm{lv}}$, the keys share slot secrets while $\mathsf{Map}$ differs: a pool leaf of the shorter key has the index of a main-region leaf of the longer one, so a reveal under one key exposes a future slot of the other. The damage is confined to the account that reused $K$ (its own selection becomes predictable; uniqueness is unaffected), which makes this a requirement on key-generation tooling ([SPEC.md](./SPEC.md) §4.1). With different $r_{\mathrm{fv}}$, a reused $K$ still yields unrelated secrets, since $r_{\mathrm{fv}}$ is hashed in.

---

### 3.4 Multi-User Adaptive-Corruption Pseudorandomness in the QROM

Because post-quantum security is the primary motivation for replacing ECVRF, we analyze both uniqueness and multi-user adaptive-corruption pseudorandomness against quantum adversaries $\mathcal{A}$ granted quantum superposition access $U_H : |x, y\rangle \mapsto |x, y \oplus H(x)\rangle$ (up to $q_H$ queries) alongside adaptive **classical** access to $\mathcal{O}_{\mathrm{keygen}}, \mathcal{O}_{\mathrm{corrupt}}, \mathcal{O}_{\mathrm{eval}}, \mathcal{O}_{\mathrm{chal}}$.

- **Quantum uniqueness:** Theorem 1 is a black-box reduction to collision resistance of $H$ and holds directly against quantum adversaries (against generic quantum collision search on 256-bit SHA-512/256, query complexity is $\Theta(2^{256/3}) \approx 2^{85}$ in the BHT model, or higher under realistic memory-cost models).

For pseudorandomness, we avoid both a factor-$L$ challenge-index guessing loss and any factor-$N$ chain-induction loss by proving a direct dynamic-set telescoping lemma (a self-contained linear-algebraic variant of One-Way to Hiding, Ambainis–Hamburg–Unruh CRYPTO 2019) combined with Fourier-basis / compressed-oracle challenge reprogramming (Zhandry CRYPTO 2019; Grilo–Hövelmanns–Hülsing–Majenz EUROCRYPT 2021).

**Lemma 1 (Dynamic-Set Quantum Oracle Telescoping).** *Consider a quantum adversary $\mathcal{A}$ making $q$ quantum queries to an oracle and interleaved classical oracle calls and measurements, purified onto a joint register $\mathcal{H}_A \otimes \mathcal{H}_C$ where $\mathcal{H}_C$ records the classical transcript $|c_t\rangle$ (written via CNOTs and never uncomputed). Let $\{O_t\}_{t=1}^q$ and $\{O'_t\}_{t=1}^q$ be two transcript-dependent oracle families on input domain $X$ such that:*
1. *all local unitaries and classical oracle transitions $W_t$ between queries are identical in both worlds (for each fixed realization of the underlying randomness);*
2. *at query $t$, $O_t(c_t)$ and $O'_t(c_t)$ agree on every $x \notin S_t(c_t)$ for a transcript-dependent subset $S_t(c_t) \subseteq X$.*

*Let $|\phi_t\rangle$ be the purified state immediately before query $t$ in the $\{O'_t\}$ world, and let $\Pi_t = \sum_{c_t} |c_t\rangle\langle c_t|_C \otimes P_{S_t(c_t)}$ project onto query inputs in $S_t(c_t)$. Then for any binary output event $E$:*

$$
\left|\Pr[\mathcal{A}^{\{O_t\}} \in E] - \Pr[\mathcal{A}^{\{O'_t\}} \in E]\right|
\le 2 \sum_{t=1}^{q} \sqrt{\mathbb{E}\!\left[\left\|\Pi_t |\phi_t\rangle\right\|^2\right]}.
$$

*Proof.* Let $|\psi_1\rangle = |\phi_1\rangle$ be the initial state, $|\psi_{q+1}\rangle = W_q U_{O_q} \cdots W_1 U_{O_1} |\psi_1\rangle$, and $|\phi_{q+1}\rangle = W_q U_{O'_q} \cdots W_1 U_{O'_1} |\phi_1\rangle$. By exact telescoping:
$$
|\psi_{q+1}\rangle - |\phi_{q+1}\rangle = \sum_{t=1}^{q} \left(W_q U_{O_q} \cdots W_t\right)\left(U_{O_t} - U_{O'_t}\right) |\phi_t\rangle.
$$
Because $O_t(c_t)$ and $O'_t(c_t)$ agree outside $S_t(c_t)$, we have $(U_{O_t} - U_{O'_t})(I - \Pi_t) = 0$, so $(U_{O_t} - U_{O'_t}) |\phi_t\rangle = (U_{O_t} - U_{O'_t}) \Pi_t |\phi_t\rangle$. Since every $W_q U_{O_q} \cdots W_t$ is unitary and $\|U_{O_t} - U_{O'_t}\|_{\mathrm{op}} \le \|U_{O_t}\|_{\mathrm{op}} + \|U_{O'_t}\|_{\mathrm{op}} = 2$:
$$
D_{\mathrm{tr}}(|\psi_{q+1}\rangle, |\phi_{q+1}\rangle)
= \sqrt{1 - |\langle\psi_{q+1}|\phi_{q+1}\rangle|^2}
\le \left\|\,|\psi_{q+1}\rangle - |\phi_{q+1}\rangle\,\right\|
\le 2 \sum_{t=1}^{q} \left\|\Pi_t |\phi_t\rangle\right\|.
$$
Taking expectation over the oracle/secret randomness and applying Jensen's inequality ($\mathbb{E}[\sqrt{X}] \le \sqrt{\mathbb{E}[X]}$) yields the stated bound. $\square$

**Theorem 3 (Multi-User Adaptive-Corruption Pseudorandomness in the QROM).** *Model $H$ as a quantum random oracle, and suppose no two registered keys share a key identity ($m_{\mathrm{id}} = 1$; the general case is treated in the extension after the proof). For any quantum adversary $\mathcal{A}$ making at most $q_H$ quantum queries to $H$ and any number of classical adaptive user registrations, corruptions, and evaluation queries:*

$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \le \frac{6 q_H + 2\sqrt{q_H} + 3\sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}}
\qquad\left(\text{and } \le \frac{8 q_H}{2^{\lambda/2}} \text{ for all } q_H \ge 1 \text{ when } m_{\mathrm{ov}} = 1\right).
$$

*Equivalently, in the guessing-game normalization $\frac{1}{2}\mathsf{Adv}$, advantage is at most $(3 q_H + \sqrt{q_H} + \tfrac{3}{2}\sqrt{m_{\mathrm{ov}} - 1}) / 2^{\lambda/2}$. The bound is completely independent of the number of users $U$, the tree size $L = 2^d$, the chain length $N$, and the number of classical queries. The $m_{\mathrm{ov}}$ term accounts for other keys of the challenged account with distinct first valid rounds, whose evaluations at $\mathsf{idx}^*$ share the challenge's output-domain inputs except for the `val` field; it vanishes when validity ranges do not overlap.*

*Proof.* Without loss of generality, modify $\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ so that the challenger immediately halts and outputs $0$ upon the first **freshness violation**:
- calling $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ when $I^* \in \mathcal{C}$ or $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 0$ already holds (halting *before* reading or sampling the challenge response);
- calling $\mathcal{O}_{\mathrm{corrupt}}(I^*)$ after $\mathcal{O}_{\mathrm{chal}}$; or
- calling $\mathcal{O}_{\mathrm{eval}}(I^*, \mathsf{idx}, Q)$ after $\mathcal{O}_{\mathrm{chal}}$ such that $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 0$.

On any halted branch in the purified transcript register $\mathcal{H}_C$, all remaining oracle queries act identically as the identity operator ($S_t(c_t) = \emptyset$). Halting immediately leaves $\Pr[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda) = 1]$ strictly unchanged.

**Exact pre-sampled representation of $G_0^b$.** Fix a finite input domain $X = \{0,1\}^{\le \ell_{\max}}$ covering $\mathcal{A}$'s maximum query length (with $\ell_{\max} \ge 125$ bytes, the longest protocol input `HStb`) and let $L_{\max} = 2^{d_{\max}}$ ($2^{26}$ under the recommended parameters and $R \le R_{\max}$). Sample an independent uniform base oracle $H_{\mathrm{base}} : X \to \{0,1\}^\lambda$, and independently for every key identity $(I, r_{\mathrm{fv}}) \in \{0,1\}^{256} \times \{0, \dots, 2^{64}-1\}$ (written $I$ below), $i \in \{0, \dots, L_{\max}-1\}$, $k \in \{0, \dots, N\}$, and $j \in \mathcal{F}$, sample uniform strings $K_I, c_{I, i, k}, \mathsf{fr}_{I, i}[j], \mathsf{fl}_{I, i}[j] \xleftarrow{\$} \{0,1\}^\lambda$. Define the static oracle $H_{\mathrm{prog}} : X \to \{0,1\}^\lambda$ to equal $H_{\mathrm{base}}$ everywhere except on the finite set $P \subseteq X$ of secret-bearing internal inputs (of constant cardinality $|P| = 2^{320} L_{\max} (N + 7)$), where:
$$
\begin{aligned}
H_{\mathrm{prog}}(\text{"HScp"} \parallel K_I \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i)) &\coloneqq c_{I, i, N}, \\
H_{\mathrm{prog}}(\text{"HSfp"} \parallel K_I \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j)) &\coloneqq \mathsf{fr}_{I, i}[j], \\
H_{\mathrm{prog}}(\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel c_{I, i, k+1}) &\coloneqq c_{I, i, k} \quad (k = 0 \dots N-1), \\
H_{\mathrm{prog}}(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(r_{\mathrm{fv}}) \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_{I, i}[j]) &\coloneqq \mathsf{fl}_{I, i}[j].
\end{aligned}
$$
Every point in $P$ carries a globally unique fixed-position tuple $(\text{tag}, I, r_{\mathrm{fv}}, i)$ or $(\text{tag}, I, r_{\mathrm{fv}}, i, k/j)$, so no two programmed points can ever collide. Moreover, for any fixed $\{K_I\}$ and any target function $h \in (\{0,1\}^\lambda)^X$, evaluating $h$ down each chain from $K_I$ uniquely recovers $\{c_{I, i, k}, \mathsf{fr}_{I, i}[j], \mathsf{fl}_{I, i}[j]\}$ and $P$, leaving $H_{\mathrm{base}}|_{X \setminus P} = h|_{X \setminus P}$ uniquely determined while $H_{\mathrm{base}}|_P$ varies freely over $(\{0,1\}^\lambda)^P$. Thus $(H_{\mathrm{base}}, \{c, \mathsf{fr}, \mathsf{fl}\}) \mapsto H_{\mathrm{prog}}$ is an exact $2^{\lambda |P|}$-to-1 surjection onto $(\{0,1\}^\lambda)^X$, so $(H_{\mathrm{prog}}, \{K_I\})$ has the **exact** uniform joint distribution of $(H, \{K_I\})$ in $G_0^b$, with zero statistical error.

For any non-halted classical transcript $c_t$ up to query $t$, let $S_t^{\mathrm{int}}(c_t) \subseteq P$ be the subset of inputs in $P$ whose embedded secret ($K_I$, $c_{I, i, k+1}$, or $\mathsf{fr}_{I, i}[j]$) is still **unrevealed** in $c_t$ (i.e., $I \notin \mathcal{C}_t$, and for `HSch` $k+1 > \mathsf{max\_ord}_t[I, i]$, for `HSfl` $j \notin \mathsf{rev\_fr}_t[I, i]$). Notice that $S_t^{\mathrm{int}}(c_t)$ is well-defined even for unregistered key identities (since `HScp`/`HSfp`/`HSch`/`HSfl` depend on $(I, r_{\mathrm{fv}})$ but not on $r_{\mathrm{lv}}$), and shrinks monotonically ($S_1^{\mathrm{int}} \supseteq \dots \supseteq S_{q_H}^{\mathrm{int}}$) along every execution path. Define the dynamic lazily-programmed oracle $H_t(c_t)$ by:
$$
H_t(c_t)(x) \coloneqq \begin{cases} H_{\mathrm{base}}(x) & \text{if } x \in S_t^{\mathrm{int}}(c_t), \\ H_{\mathrm{prog}}(x) & \text{if } x \notin S_t^{\mathrm{int}}(c_t). \end{cases}
$$
Observe that $H_t$ agrees with $H_{\mathrm{base}}$ on every `HSso`, `HStb`, `HSsd`, `HSpl`, `HSf1`, `HSf2`, `HSsl`, and `HSnd` input, and never depends on any secret still unrevealed at time $t$. Also observe that all classical oracles $\mathcal{O}_{\mathrm{keygen}}$ (which only reads $c_{I, i, 0}, \mathsf{fl}_{I, i}[j]$ and evaluates $H_{\mathrm{base}}$ on `HSf1`/`HSf2`/`HSsl`/`HSnd`), $\mathcal{O}_{\mathrm{corrupt}}$, and $\mathcal{O}_{\mathrm{eval}}$ (which reads `HSpl` and `HSso` from $H_{\mathrm{base}}$) behave identically whether the quantum oracle is $H_{\mathrm{prog}}$ or $H_t$.

We now bridge $G_0^0$ and $G_0^1$ through a common ideal game $G_3$ via four hops:

- **Game $G_1$ (Pre-challenge lazy internal oracle):** Identical to $G_0^0$, except that for every query $t$ made **before** $\mathcal{O}_{\mathrm{chal}}$ is invoked ($\mathsf{chal\_done}(c_t) = 0$), $\mathcal{A}$ queries $H_t(c_t)$ instead of $H_{\mathrm{prog}}$. Once a non-halting $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ call occurs, it returns $H_{\mathrm{base}}(X_{\mathrm{chal}}) = H_{\mathrm{prog}}(X_{\mathrm{chal}})$—where $X_{\mathrm{chal}}$ consists of the $1$ (if $s^* \neq \mathsf{Propose}$), $1 + w^*$ (if $s^* = \mathsf{Propose} \land p^* > 0$), or $2 + w^*$ (if $s^* = \mathsf{Propose} \land p^* = 0$) challenge inputs on `HSso`/`HStb`/`HSsd` with secret $\mathsf{val}^*$—and all subsequent non-halted queries ($\mathsf{chal\_done}(c_t) = 1$) use $H_{\mathrm{prog}}$.
  - **Hop 1 ($G_0^0 \to G_1$):** Apply Lemma 1 with $O_t = H_{\mathrm{prog}}$ (on non-halted branches), $O'_t = H_t$ when $\mathsf{chal\_done}(c_t) = 0$, and $O'_t = H_{\mathrm{prog}}$ when $\mathsf{chal\_done}(c_t) = 1$. The difference set is $S_t(c_t) = S_t^{\mathrm{int}}(c_t)$ when $\mathsf{chal\_done}(c_t) = 0$ and $\emptyset$ otherwise. Because $\mathcal{H}_C$ is write-only, for every fixed classical transcript $c_t$ with $\mathsf{chal\_done}(c_t) = 0$, the unnormalized branch state $|\phi_{t, c_t}^{G_1}\rangle$ is a deterministic function of $H_{\mathrm{base}}$, $c_{I,i,0}, \mathsf{fl}_{I,i}[j]$, and secrets already revealed in $c_t$—completely independent of all unrevealed secrets defining $S_t^{\mathrm{int}}(c_t)$ (by monotonicity $S_1^{\mathrm{int}} \supseteq \dots \supseteq S_t^{\mathrm{int}}$). Because every fixed input $x$ specifies at most one $(I, i, k/j)$ tuple, each basis entry $|x\rangle$ falls in $S_t^{\mathrm{int}}(c_t)$ with probability at most $2^{-\lambda}$ over the independent unrevealed secrets. Averaging over all $c_t$ gives $\mathbb{E}[\|\Pi_t |\phi_t^{G_1}\rangle\|^2] \le 2^{-\lambda}$ for each $t \in \{1, \dots, q_H\}$, and hence:
    $$\left|\Pr[G_0^0 = 1] - \Pr[G_1 = 1]\right| \le \frac{2 q_H}{2^{\lambda/2}}.$$

- **Game $G_2$ (Adaptive challenge reprogramming at $\mathcal{O}_{\mathrm{chal}}$):** Identical to $G_1$ before $\mathcal{O}_{\mathrm{chal}}$. On a non-halting $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ call, instead of returning $H_{\mathrm{base}}(X_{\mathrm{chal}})$, sample fresh independent uniform outputs $Y^* = (y^*, (t^*_1, \dots, t^*_{w^*}), z^*)$, return $Y^*$, and answer all subsequent non-halted queries ($\mathsf{chal\_done}(c_t) = 1$) using $H_{\mathrm{prog}, X_{\mathrm{chal}} \mapsto Y^*}$ (i.e., $H_{\mathrm{prog}}$ overwritten at $X_{\mathrm{chal}}$ with $Y^*$).
  - **Hop 2 ($G_1 \to G_2$):** Purify $H_{\mathrm{base}}$ on the finite `HSso`/`HStb`/`HSsd` subdomains of $X$ in Zhandry's Fourier basis $\mathcal{H}_{\mathrm{out}} = \bigotimes_x \mathcal{H}_x$, initialized in $|0_{\mathrm{Fourier}}\rangle^{\otimes} = |+\rangle^{\otimes}$. Condition on the pre-challenge classical transcript $c_{\mathrm{pre}}$ up to the moment $\mathcal{O}_{\mathrm{chal}}$ is invoked (generated with the exact same distribution in $G_1$ and $G_2$, fixing the adaptive stopping time $t_{\mathrm{chal}} \le q_H$ and the challenge query $(I^*, \mathsf{idx}^*, Q^*, w^*)$; branches that never invoke $\mathcal{O}_{\mathrm{chal}}$ or halt on a pre-challenge freshness violation contribute $0$ distance). On any non-halting branch $c_{\mathrm{pre}}$, both games reach the identical pure state $|\Psi\rangle$. Each quantum query to $H_t$ modifies at most one register $\mathcal{H}_x$ away from $|0_{\mathrm{Fourier}}\rangle$, and each prior classical $\mathcal{O}_{\mathrm{eval}}$ query modifies at most one `HSso` register. Non-halting guarantees $I^* \notin \mathcal{C}$ and $\mathsf{Unexposed} = 1$, so no prior $\mathcal{O}_{\mathrm{eval}}$ query evaluated the challenged key at $\mathsf{idx}^*$, and $\mathcal{O}_{\mathrm{eval}}$ never touches `HStb`/`HSsd`. A prior $\mathcal{O}_{\mathrm{eval}}$ query on another key $\mathsf{pk}'$ of the same account at $(\mathsf{idx}^*, Q^*)$ does touch a register of the same shape, which lies in $X_{\mathrm{chal}}$ exactly when $\mathsf{pk}'$'s secret there equals $\mathsf{val}^*$; there are at most $m_{\mathrm{ov}} - 1$ such registers, one per other key. Thus every Fourier-basis database state $|D\rangle$ in the support of $|\Psi\rangle$ contains at most $t_{\mathrm{chal}} \le q_H$ non-zero `HSso`/`HStb`/`HSsd` entries from adversary queries, plus at most $m_{\mathrm{ov}} - 1$ entries from evaluations of other keys of the challenged account that could have the challenge's shape.
  - Let $\Pi_{\mathrm{empty}}$ project onto databases $D$ with $D \cap X_{\mathrm{chal}} = \emptyset$, and write $|\Psi_0\rangle = \Pi_{\mathrm{empty}} |\Psi\rangle$ and $\epsilon = \|(I - \Pi_{\mathrm{empty}}) |\Psi\rangle\|$. On $|\Psi_0\rangle$, every register $x \in X_{\mathrm{chal}}$ is still in the untouched state $|+\rangle$, so measuring $\mathcal{H}_{X_{\mathrm{chal}}}$ in the computational basis (CPTP map $\mathcal{E}_1$ of $G_1$) and discarding $\mathcal{H}_{X_{\mathrm{chal}}}$ and preparing fresh uniform $|Y^*\rangle$ (CPTP map $\mathcal{E}_2$ of $G_2$) produce the **exact same state**: $\mathcal{E}_1(|\Psi_0\rangle\langle\Psi_0|) = \mathcal{E}_2(|\Psi_0\rangle\langle\Psi_0|)$. Since $\frac{1}{2}\||\Psi\rangle\langle\Psi| - |\Psi_0\rangle\langle\Psi_0|\|_1 = \frac{\epsilon\sqrt{4 - 3\epsilon^2}}{2} \le \epsilon$, contractivity of the trace norm $\|\cdot\|_1$ under $\mathcal{E}_1, \mathcal{E}_2$ (and all subsequent post-challenge operations, which are identical in $G_1$ and $G_2$) yields, after averaging over $c_{\mathrm{pre}}$:
    $$\left|\Pr[G_1 = 1] - \Pr[G_2 = 1]\right| \le 2\,\mathbb{E}\!\left[\|(I - \Pi_{\mathrm{empty}})|\Psi\rangle\|\right] \le 2\sqrt{\mathbb{E}\!\left[\|(I - \Pi_{\mathrm{empty}})|\Psi\rangle\|^2\right]}.$$
  - Because $H_t$ before $\mathcal{O}_{\mathrm{chal}}$ never touches any unrevealed secret, $(c_{\mathrm{pre}}, |\Psi\rangle)$ is information-theoretically independent of $\mathsf{val}^* \xleftarrow{\$} \{0,1\}^\lambda$. The other keys' secrets are sampled independently of $\mathsf{val}^*$ ($m_{\mathrm{id}} = 1$, so no other key shares its master seed). For any fixed database $D$ of the form above, each of its at most $q_H + m_{\mathrm{ov}} - 1$ candidate entries matches $\mathsf{val}^*$ in its 32-byte `val` field with probability at most $2^{-\lambda}$, so $\Pr_{\mathsf{val}^*}[D \cap X_{\mathrm{chal}} \neq \emptyset] \le (q_H + m_{\mathrm{ov}} - 1) / 2^\lambda$. Hence, using $\sqrt{a + b} \le \sqrt{a} + \sqrt{b}$:
    $$\left|\Pr[G_1 = 1] - \Pr[G_2 = 1]\right| \le \frac{2\sqrt{q_H + m_{\mathrm{ov}} - 1}}{2^{\lambda/2}} \le \frac{2\sqrt{q_H} + 2\sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}}.$$

- **Game $G_3$ (Ideal game, independent of $b$):** Use $H_t(c_t)$ for **all** non-halted queries (both before and after $\mathcal{O}_{\mathrm{chal}}$), and on $\mathcal{O}_{\mathrm{chal}}$ return fresh uniform $Y^*$ without reprogramming.
  - **Hop 3 ($G_2 \to G_3$):** Because post-challenge classical $\mathcal{O}_{\mathrm{eval}}$ calls on another overlapping key $\mathsf{pk}'$ of the challenged account at $(\mathsf{idx}^*, Q^*)$ would read $Y^*$ in $G_2$ versus $H_{\mathrm{base}}$ in $G_3$ when $\mathsf{pk}'$'s secret there equals $\mathsf{val}^*$, first introduce halted variants $\widetilde{G}_2, \widetilde{G}_3$ that immediately halt (recording a flag $E_{\mathrm{cl}}$ in $\mathcal{H}_C$, before reading $H$) upon the first post-challenge classical $\mathcal{O}_{\mathrm{eval}}$ call hitting $X_{\mathrm{chal}}$. In $\widetilde{G}_2$ and $\widetilde{G}_3$, all classical oracle transitions $W_t$ are strictly identical, satisfying Lemma 1 Hypothesis 1. Apply Lemma 1 to $\widetilde{G}_2$ and $\widetilde{G}_3$ with $O_t = H_{\mathrm{prog}, X_{\mathrm{chal}} \mapsto Y^*}$ (when $\mathsf{chal\_done}(c_t) = 1$ and non-halted, else $H_t$) and $O'_t = H_t$. For $\mathsf{chal\_done}(c_t) = 0$ or halted branches, the difference set is $\emptyset$; for non-halted branches with $\mathsf{chal\_done}(c_t) = 1$, the difference set is $S_t(c_t) = S_t^{\mathrm{int}}(c_t) \cup X_{\mathrm{chal}}$. Pointwise for every realization of the randomness, $\|\Pi_t |\phi_t^{\widetilde{G}_3}\rangle\|^2 \le \|\Pi_t |\phi_t^{G_3}\rangle\|^2$, because halting zeros out $\Pi_t$ on halted branches while leaving every non-halted branch state identical to $G_3$. In $G_3$, each non-halted branch state $|\phi_{t, c_t}^{G_3}\rangle$ is a deterministic function of $H_{\mathrm{base}}$, $Y^*$, $c_{I,i,0}, \mathsf{fl}_{I,i}[j]$, and secrets already revealed in $c_t$—completely independent of every unrevealed secret (including $\mathsf{val}^*$). Because $S_t^{\mathrm{int}}(c_t)$ lies in $\{\text{HScp}, \text{HSfp}, \text{HSch}, \text{HSfl}\}$ and $X_{\mathrm{chal}}$ lies in $\{\text{HSso}, \text{HStb}, \text{HSsd}\}$—disjoint domain tags—every fixed input $x$ falls in $S_t^{\mathrm{int}}(c_t) \cup X_{\mathrm{chal}}$ with probability at most $2^{-\lambda}$, so $\mathbb{E}[\|\Pi_t |\phi_t^{\widetilde{G}_3}\rangle\|^2] \le \mathbb{E}[\|\Pi_t |\phi_t^{G_3}\rangle\|^2] \le 2^{-\lambda}$ and Lemma 1 gives $D_{\mathrm{tr}}(\widetilde{G}_2, \widetilde{G}_3) \le 2 q_H / 2^{\lambda/2}$. Since $G_i$ and $\widetilde{G}_i$ agree outside $E_{\mathrm{cl}}$ ($i \in \{2, 3\}$), applying Lemma 1 to the events $W = \{\text{output } 1 \land \neg E_{\mathrm{cl}}\}$ (bounding $\Pr[G_3 = 1] - \Pr[G_2 = 1]$) and $W \cup E_{\mathrm{cl}}$ (bounding $\Pr[G_2 = 1] - \Pr[G_3 = 1]$) yields:
    $$\left|\Pr[G_2 = 1] - \Pr[G_3 = 1]\right| \le D_{\mathrm{tr}}(\widetilde{G}_2, \widetilde{G}_3) + \Pr[\widetilde{G}_3 \in E_{\mathrm{cl}}] \le \frac{2 q_H}{2^{\lambda/2}} + \frac{m_{\mathrm{ov}} - 1}{2^\lambda} \le \frac{2 q_H + \sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}},$$
    where $\Pr[\widetilde{G}_3 \in E_{\mathrm{cl}}] = \Pr[G_3 \in E_{\mathrm{cl}}] \le (m_{\mathrm{ov}} - 1) / 2^\lambda$ (since $\mathsf{val}^*$ is independent of $G_3$ and at most $m_{\mathrm{ov}} - 1$ other overlapping keys of the challenged account can be evaluated at $(\mathsf{idx}^*, Q^*)$), and $(m_{\mathrm{ov}} - 1) / 2^\lambda \le \sqrt{m_{\mathrm{ov}} - 1} / 2^{\lambda/2}$ holds because $m_{\mathrm{id}} = 1$ implies $m_{\mathrm{ov}} \le 2^{64} < 2^\lambda$ (distinct $r_{\mathrm{fv}} \in \{0, \dots, 2^{64}-1\}$).

- **Hop 4 ($G_0^1 \to G_3$):** In both $G_0^1$ and $G_3$, $\mathcal{O}_{\mathrm{chal}}$ returns fresh uniform $Y^*$ independent of all secrets, and the only difference on non-halted branches is $O_t = H_{\mathrm{prog}}$ vs $O'_t = H_t$ on $S_t^{\mathrm{int}}(c_t)$. By the identical application of Lemma 1 on $|\phi_t^{G_3}\rangle$:
  $$\left|\Pr[G_0^1 = 1] - \Pr[G_3 = 1]\right| \le \frac{2 q_H}{2^{\lambda/2}}.$$

Combining Hops 1–4 by the triangle inequality gives:
$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda)
= \left|\Pr[G_0^0 = 1] - \Pr[G_0^1 = 1]\right|
\le \frac{2 q_H + \big(2\sqrt{q_H} + 2\sqrt{m_{\mathrm{ov}} - 1}\big) + \big(2 q_H + \sqrt{m_{\mathrm{ov}} - 1}\big) + 2 q_H}{2^{\lambda/2}}
= \frac{6 q_H + 2\sqrt{q_H} + 3\sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}}. \quad \square
$$

> **Extension to repeated key identities (proof sketch).** When up to $m_{\mathrm{id}}$ keys may share a key identity, index the pre-sampled secrets by (key identity, $n$) for $n \in \{1, \dots, m_{\mathrm{id}}\}$, the $n$-th registration with that identity using the $n$-th bundle. Two changes are needed.
> - *The programmed points can coincide.* Two bundles of one identity program the same `HSch`/`HSfl` input exactly when their secrets at that position are equal, and the same `HScp`/`HSfp` input when their master seeds are equal. This is the event $\mathsf{Coll}$ of Section 3.3 taken over all pre-sampled bundles of identities that are registered more than once. Outside $\mathsf{Coll}$ the representation is exact as before; charging $\mathsf{Coll}$ to both worlds adds $2\,\varepsilon_{\mathrm{coll}}$.
> - *A fixed input can test several secrets.* A keygen-domain input names an identity and position, so it lies in $S_t^{\mathrm{int}}(c_t)$ with probability at most $m_{\mathrm{id}} / 2^\lambda$ instead of $2^{-\lambda}$. Each Lemma 1 hop (Hops 1, 3 and 4) therefore gains a factor $\sqrt{m_{\mathrm{id}}}$. Hop 2 is unchanged, since it concerns the single challenged key's $\mathsf{val}^*$.
>
> This gives
> $$\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \le \frac{6\sqrt{m_{\mathrm{id}}}\, q_H + 2\sqrt{q_H} + 3\sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}} + 2\,\varepsilon_{\mathrm{coll}}.$$
> The adversary's own queries contribute no $m_{\mathrm{ov}}$ factor: the challenge hop conditions on the challenged key, so an adversary query needs no union bound over the account's other keys. The $m_{\mathrm{ov}}$ term comes only from honest evaluations of those other keys at $\mathsf{idx}^*$, as in Theorem 3. Keys sharing the challenged key's identity have independent master seeds, so the independence used in Hops 2 and 3 still holds outside $\mathsf{Coll}$. (If $m_{\mathrm{ov}} - 1 \ge 2^\lambda$, the bound above is already $\ge 1$, so $(m_{\mathrm{ov}} - 1)/2^\lambda \le \sqrt{m_{\mathrm{ov}} - 1}/2^{\lambda/2}$ in Hop 3 remains valid whenever the bound is non-trivial.)

> **Multi-challenge extension (Corollary 2).** Suppose $\mathcal{A}$ is allowed up to $q_C$ adaptive calls to $\mathcal{O}_{\mathrm{chal}}(I^*_c, \mathsf{idx}^*_c, Q^*_c, w^*_c)$, halting and outputting $0$ if for any $c$, $I^*_c \in \mathcal{C}$, $\mathsf{Unexposed}(\mathsf{pk}_{I^*_c}, \mathsf{idx}^*_c, \mathcal{Q}_{\mathrm{eval}}[I^*_c]) = 0$, or $(I^*_c, \mathsf{idx}^*_c) = (I^*_{c'}, \mathsf{idx}^*_{c'})$ for some $c' < c$ (all returned as real if $b=0$ or all independent uniform if $b=1$):
> - **In the ROM (Theorem 2):** The exact same single-hop proof holds with **no $q_C$ loss in the adversary-query term**: $\mathsf{Adv}^{\mathrm{mu\text{-}mPR}}_{\mathcal{A}}(\lambda) \le \big(2\, m_{\mathrm{ov}}\, q_H + 2\, q_C (m_{\mathrm{ov}} - 1)\big) / 2^\lambda + 2\,\varepsilon_{\mathrm{coll}}$, where the second term is $\mathsf{Coll}_{\mathrm{out}}$ taken over each challenge (and also covers two challenges on different keys of one account at the same index; it is $0$ when $m_{\mathrm{ov}} = 1$), because $G_1^b$ already decouples every unrevealed secret simultaneously (even if two distinct recovery-period challenges collide in the pool on the same leaf and step, their `(r, p)` encodings make their `HSso`/`HStb` inputs distinct).
> - **In the QROM (Theorem 3), proof sketch:** Write $X_j = X_{\mathrm{chal}, j}$ and define $H_{\mathrm{prog}}^{(c)}$ sequentially: $H_{\mathrm{prog}}^{(0)} = H_{\mathrm{prog}}$, and $H_{\mathrm{prog}}^{(j)}$ overwrites $H_{\mathrm{prog}}^{(j-1)}$ at $X_j$ with $Y^*_j$ for $j = 1, \dots, c$. Define $q_C + 1$ hybrids $H^{(0)}, \dots, H^{(q_C)}$. In $H^{(c)}$:
>   - before challenge $c + 1$, the adversary's oracle is $H_t$ and challenges $1, \dots, c$ return fresh uniform $Y^*_1, \dots, Y^*_c$;
>   - from challenge $c + 1$ onward, the oracle is $H_{\mathrm{prog}}^{(c)}$, which keeps the earlier ideal answers programmed, and challenges $j > c$ return $H_{\mathrm{prog}}^{(c)}(X_j)$.
>
>   In $H^{(0)}$, $H_{\mathrm{prog}}^{(0)} = H_{\mathrm{prog}}$ agrees with $H_{\mathrm{base}}$ on the output domains, so $H^{(0)} = G_1$, and in $H^{(q_C)}$ there is no challenge $q_C + 1$, giving $H^{(q_C)} = G_3$. The transition $H^{(c)} \to H^{(c+1)}$ ($c = 0, \dots, q_C - 1$) has two steps:
>   1. **Hop 2 at challenge $c + 1$.** Replace challenge $c + 1$'s answer $H_{\mathrm{prog}}^{(c)}(X_{c+1})$ by a fresh $Y^*_{c+1}$ and the later oracle (used by both queries and challenges $j > c + 1$) by $H_{\mathrm{prog}}^{(c+1)}$. The state before challenge $c + 1$ was produced with $H_t$ only, and challenges $1, \dots, c$ returned fresh uniform $Y^*_1, \dots, Y^*_c$ without touching $H_{\mathrm{base}}$, so the state is independent of $\mathsf{val}^*_{c+1}$ and $X_1, \dots, X_c$ are not in the Fourier database $D$. Two challenges on the same key have distinct $\mathsf{idx}^*$ (even when two recovery-period challenges collide in the pool, $(r, p)$ is part of the input), so $X_{c+1}$ can intersect $X_1 \cup \dots \cup X_c$ only if an earlier challenge targeted another overlapping key of the same account at $\mathsf{idx}^*_{c+1}$ and had the same secret $\mathsf{val}^*_{c+1}$. Because $X_1, \dots, X_c \notin D$, this collision event $X_{c+1} \cap (X_1 \cup \dots \cup X_c) \neq \emptyset$ is not absorbed by the Fourier candidate-entry count; charge it explicitly as a separate bad event of probability at most $(m_{\mathrm{ov}} - 1) / 2^\lambda$ (0 for $c = 0$, since at most $\min(c, m_{\mathrm{ov}} - 1) \le m_{\mathrm{ov}} - 1$ earlier challenges can target another overlapping key of the same account at $\mathsf{idx}^*_{c+1}$). Outside this event, $X_{c+1}$ is disjoint from $X_1 \cup \dots \cup X_c$, so challenge $c + 1$ in $H^{(c)}$ reads $H_{\mathrm{prog}}^{(c)}(X_{c+1}) = H_{\mathrm{base}}(X_{c+1})$, and replacing it with fresh $Y^*_{c+1}$ and the later oracle (for both queries and challenges $j > c + 1$) with $H_{\mathrm{prog}}^{(c+1)}$ is an exact application of Hop 2 with Fourier cost $\le (2\sqrt{q_H} + 2\sqrt{m_{\mathrm{ov}} - 1}) / 2^{\lambda/2}$. Total cost for step 1: $\le (2\sqrt{q_H} + 2\sqrt{m_{\mathrm{ov}} - 1}) / 2^{\lambda/2} + (m_{\mathrm{ov}} - 1) / 2^\lambda$.
>   2. **Lemma 1 on the queries between challenges $c + 1$ and $c + 2$.** Replace $H_{\mathrm{prog}}^{(c+1)}$ by $H_t$ on those queries only. The difference set is $S_t(c_t) = S_t^{\mathrm{int}}(c_t) \cup X_1 \cup \dots \cup X_{c+1}$, and in the target game $H^{(c+1)}$ the state up to challenge $c + 2$ is produced with $H_t$ only, so every unrevealed secret (including $\mathsf{val}^*_1, \dots, \mathsf{val}^*_{c+1}$) is independent of the state. A fixed keygen-domain input lies in $S_t^{\mathrm{int}}(c_t)$ with probability at most $2^{-\lambda}$, while a fixed output-domain input (`HSso`/`HStb`/`HSsd`) names one account and index, so up to $\min(c + 1, m_{\mathrm{ov}}) \le m_{\mathrm{ov}}$ of $X_1, \dots, X_{c+1}$ can match it; hence $\Pr[x \in S_t(c_t)] \le m_{\mathrm{ov}} / 2^\lambda$, and Lemma 1 yields $\le 2\sqrt{m_{\mathrm{ov}}}\, q_H / 2^{\lambda/2}$. From challenge $c + 2$ onward both games use $H_{\mathrm{prog}}^{(c+1)}$ for both queries and challenges $j \ge c + 2$, so the difference set is empty there. For classical evaluations between challenges $c + 1$ and $c + 2$, $H_{\mathrm{prog}}^{(c+1)}$ keeps all of $X_1, \dots, X_{c+1}$ programmed while $H_t$ has none of them programmed; a classical $\mathcal{O}_{\mathrm{eval}}$ on another overlapping key of the same account at $(\mathsf{idx}^*_j, Q^*_j)$ can therefore hit any earlier $X_j$ ($j \in \{1, \dots, c + 1\}$), incurring a classical bad-event probability of at most $(c + 1)(m_{\mathrm{ov}} - 1) / 2^\lambda$ (via the same halted-variant argument as Hop 3). Total cost for step 2: $\le 2\sqrt{m_{\mathrm{ov}}}\, q_H / 2^{\lambda/2} + (c + 1)(m_{\mathrm{ov}} - 1) / 2^\lambda$.
>
>   Keeping $X_1, \dots, X_c$ programmed after challenge $c + 1$ is essential: with plain $H_{\mathrm{prog}}$ there, step 2 would leave a mismatch after challenge $c + 2$ that Lemma 1 cannot remove, because the state there already depends on $\mathsf{val}^*_{c+1}$. Combining $G_0^0 \to H^{(0)}$ ($2 q_H / 2^{\lambda/2}$), the $q_C$ transitions $c = 0, \dots, q_C - 1$ (noting $\sum_{c=0}^{q_C - 1} (c + 1) = q_C(q_C + 1)/2$, plus at most $q_C$ from step 1, giving $q_C(q_C + 3)/2$), and $G_0^1 \to G_3$ ($2 q_H / 2^{\lambda/2}$) yields:
>   $$\mathsf{Adv}^{\mathrm{mu\text{-}mPR}}_{\mathcal{A}}(\lambda) \le \frac{(2 q_C \sqrt{m_{\mathrm{ov}}} + 4) q_H + 2 q_C \sqrt{q_H} + 2 q_C \sqrt{m_{\mathrm{ov}} - 1}}{2^{\lambda/2}} + \frac{q_C (q_C + 3)(m_{\mathrm{ov}} - 1)}{2 \cdot 2^\lambda},$$
>   which reduces to $\big((2 q_C + 4) q_H + 2 q_C \sqrt{q_H}\big) / 2^{\lambda/2}$ when $m_{\mathrm{ov}} = 1$.
>   *(Eliminating the multiplicative $q_C$ factor entirely to $O(q_H / 2^{\lambda/2})$ requires a unified compressed-oracle `BadDB` proof over all secret-bearing domains rather than the hybrid over Hops 1–4; for Algorand's seed chain in Theorem 4 below, batching all accounts per round replaces $q_C \le U \cdot T_{\mathrm{rnd}}$ with $T_{\mathrm{rnd}}$, removing $U$ completely.)*

> **Comparison with an untweaked construction.** If the `(I, i, k/j)` tweaks were omitted from `HScp`/`HSfp`/`HSch`/`HSfl`, a single query $x$ could simultaneously match up to $T = U \cdot (N + 3) \cdot L$ unrevealed secrets (plus internal chain-collision terms), inflating $\Pr[x \in S_t]$ from $2^{-\lambda}$ to $\le T / 2^\lambda$ and degrading the QROM bound by $\sqrt{T}$—losing $\frac{1}{2}\log_2(U (N+3) L) \approx 22$ bits at $U = 2^{16}, L = 2^{23}, N = 39$ (~106 bits vs ~128 bits). Account- and position-tweaking restores the full ~128-bit post-quantum security level at zero extra SHA-512/256 compression blocks.

---

## 4. Bridging to Algorand ABFT and Seed-Chain Composition

### 4.1 Protocol-Level Bridges to Consensus Safety and Liveness

Four protocol-level facts relate the iVRF games to Algorand's agreement protocol (seed-chain isolation is handled in Section 4.2). They are observations about where the games apply, not a proof of consensus safety or liveness; Section 4.3 lists what remains.

1. **No grinding at registration (key-before-seed).** Keys for round $r$ are looked up at balance round $r \mathbin{\dot{-}} \delta_b$ ($\delta_b = 320$, saturating at round $0$; `BalanceRound(r)` in `go-algorand/agreement/selector.go`, called by `proposal.go`), while the sortition seed $Q_{r \mathbin{\dot{-}} \delta_s}$ ($\delta_s = 2$) is derived from rounds well after $r - 320$ for $r > 320$ (crossing two $\delta_s \delta_r = 160$-round re-randomization intervals). Thus $\mathsf{pk}_I$ is fixed before $Q_{r-2}$ is determined, matching the order of events in Theorems 1–3. *(At genesis startup $r \le 320$, lookbacks saturate at round $0$, identical to ECVRF; in rounds $r \in \{1, 2\}$, both reading $Q_0$, `HSsd`'s inclusion of $\mathsf{enc}_{64}(r)$ and distinct slots $i(1, 0) \neq i(2, 0)$ provides stronger domain separation than ECVRF's `"SD" || Q_0`.)*
2. **Main-region freshness ($p < P$) and in-period step ordering.** On $p < P$, $\mathsf{Map}$ is injective in $(r, p)$. Within any period $(r, p)$:
   - An honest participant **never** emits `Cert` ($k = 3$) after `Next_0` ($k = 4$), because `DeadlineTimeout(p)` advances `p.Step = next` before `issueNextVote` (`go-algorand/agreement/player.go:125`), permanently falsifying the `p.Step <= cert` guard (`abft-broadcast-rules.md`, `player.go:391, 803`). Thus `Cert` selection remains unexposed against `Next`-step reveals (barring an in-flight network race between a node's own `Cert` and `Next_0` votes).
   - An honest participant **can**, however, emit **`Cert` ($k = 3$) before `Soft` ($k = 2$)** when it observes a `Soft` quorum bundle and verified proposal before `FilterTimeout(p)` fires (or fast-forwards to `(r, p)` on a `Soft` bundle), because `p.Step` starts at `soft <= cert` and `issueCertVote` does not advance `p.Step` (`player.go:212, 391, 438, 455, 803`, `abft-broadcast-rules.md:186, 224-227`). Likewise, `Propose` and `Soft` verification run on separate goroutines (`pseudonode.go:87-88`). This reverse reveal should be benign: `issueCertVote` only triggers *after* a `Soft` quorum bundle already exists for `(r, p)`, so soft-voting for `(r, p)` has already succeeded and revealing $c_2$ via $c_3$ cannot disrupt soft-vote selection. It is nonetheless a case the $\mathsf{Unexposed}$ predicate does not cover.
3. **Pool-region degradation ($p \ge P$) and modulo bias.** In the ROM, $\mathsf{uint}_{256}(H(\text{"HSpl"} \parallel I \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p))) \bmod M$ has statistical distance at most $\Delta_{\mathrm{mod}} \le M / 2^\lambda < 2^{-230}$ from uniform over $\{0, \dots, M-1\}$. After $n$ overflow periods over a key's life, a fresh recovery period $(r^*, p^*)$ collides with an already-queried pool slot with probability at most $1 - (1 - 1/M)^n + n \cdot M / 2^\lambda \approx 1 - e^{-n/M}$ (Section 5 of [SPEC.md](./SPEC.md)). This is the probability for a period fixed in advance. Pool indices are public, so an adversary that can influence how many periods a round takes can steer towards periods that collide for chosen accounts; the figure is an estimate, not an adversarial bound. When no collision occurs, $\mathsf{Unexposed}$ holds and Theorems 2–3 apply verbatim. When a collision *does* occur, pseudorandomness is lost only for that participant (its selection becomes predictable to observers of the earlier reveal), while **Theorem 1 (uniqueness) still holds unconditionally**—the participant still cannot bias its sortition weight or produce conflicting credentials. What predictable recovery committees do to agreement as a whole is not analysed here (Section 4.3).
4. **Fast-recovery repetition.** Repeating `Late`/`Redo`/`Down` every $\lambda_f = 300\text{ s}$ queries the exact same $(\mathsf{idx}, Q)$, intentionally re-emitting the same deterministic credential—identical to ECVRF today.

---

### 4.2 Seed-Chain Composition

In Algorand (`go-algorand/agreement/proposal.go`, `abft-messages.md`), the round-$r$ seed $Q_r$ is computed from the lookback seed $Q_{r \mathbin{\dot{-}} \delta_s}$ ($\delta_s = 2$), the committed block's original period $p_{\mathrm{orig}}$ and original proposer $I_{\mathrm{orig}}$, and (when $r \bmod (\delta_s \delta_r) < \delta_s$, with $\delta_r = 80$, $\delta_s \delta_r = 160$) the historical block digest $\mathsf{Digest}(B_{r \mathbin{\dot{-}} 160})$:

$$
\alpha_r = \begin{cases}
H\!\left(\text{"PS"} \parallel \mathsf{msgpack}\!\left(\left\{\mathsf{addr}: I_{\mathrm{orig}},\ \mathsf{vrf}: \mathsf{SeedOut}\!\left(c_{I_{\mathrm{orig}}, i(r,0), 1},\ I_{\mathrm{orig}},\ Q_{r \mathbin{\dot{-}} 2},\ r\right)\right\}\right)\right) & \text{if } p_{\mathrm{orig}} = 0, \\
H(\text{"SD"} \parallel Q_{r \mathbin{\dot{-}} 2}) & \text{if } p_{\mathrm{orig}} > 0,
\end{cases}
$$
$$
Q_r = H\!\left(\text{"PS"} \parallel \mathsf{msgpack}\!\left(\left\{\mathsf{alpha}: \alpha_r,\ \mathsf{hist}: \mathsf{hist}_r\right\}\right)\right),
\quad
\mathsf{hist}_r = \begin{cases}
\mathsf{Digest}(B_{r \mathbin{\dot{-}} 160}) & \text{if } r \bmod 160 < 2, \\
0^{256} & \text{otherwise.}
\end{cases}
$$

Implementation notes for `go-algorand/agreement/proposal.go`:
- **32-byte `vrf` digest:** Under hash-based sortition, the `vrf` field of `proposerSeed` carries the 32-byte `SeedOut` digest (replacing ECVRF's 64-byte `crypto.VrfOutput`).
- **Key-validity enforcement in `verifyProposer` and vote verification:** Current `verifyProposer` only reads `proposerRecord.SelectionID` without checking `VoteFirstValid` / `VoteLastValid`, and `agreement/vote.go:142` treats `VoteLastValid == 0` as unbounded for legacy keys. Under hash-based sortition, **both** paths must read `(VoteFirstValid, VoteLastValid)` from the account record (`basics.OnlineAccountData`) and reject keys that are not well-formed (Section 2.1: `VoteLastValid == 0`, `VoteFirstValid > VoteLastValid`, or $R > R_{\max}$) and rounds $r \notin [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$. `verifyProposer` then runs $\mathsf{VerifyOpening}$ on the period-0 opening $\pi$ for slot $(r, 0)$ against $\mathsf{pk}_{I_{\mathrm{orig}}}$ looked up at `BalanceRound(r)`, and computes `HSso` to enforce period-0 propose weight $\ge 1$ ([SPEC.md](./SPEC.md) §4.6).
- **Eligibility check in `verifyProposer` and the soft-vote rule for re-proposals.** Per [SPEC.md](./SPEC.md) §4.6, `verifyProposer` runs $\mathsf{VerifyOpening}$ and computes `HSso` to enforce propose weight $\ge 1$ for $I_{\mathrm{orig}}$ at `BalanceRound(r)`. However, `agreement/vote.go:117` ties the proposal-vote sender to $I_{\mathrm{orig}}$ only when the vote's period equals the original period, and under this scheme the slot-$(r, 0)$ opening of every account that cast an ordered-step vote in period $(r, 0)$ is public. The sortition check therefore only narrows fabrication to accounts actually selected to propose in period 0; preventing a fabricated re-proposal naming one of those selected accounts from being committed still relies on an agreement rule: `issueSoftVote` (`agreement/player.go`) soft-votes a re-proposal only if it equals the value that reached a next-vote quorum in the previous period. Theorem 4 depends on that rule (item 3 of its proof).

Replacing ECVRF's separate `SeedProof` with $\mathsf{SeedOut}$ introduces two structural differences that must be accounted for explicitly: (i) the recovery pool exists for $p \ge P$, and (ii) the **same** secret $c_{I, i(r,0), 1}$ drives `HSso` (proposal weight), `HStb` (tie-breaking priority), and `HSsd` (seed contribution), and is also exposed if $I$ later reveals `Soft`/`Cert`/`Next` in period $(r, 0)$.

**Lemma 2 (Pool Isolation of Period-0 Seed Secrets).** *For every protocol parameter choice with $P \ge 1$, every well-formed key $\mathsf{pk}_I = (\mathsf{root}, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$, and every round $r \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$:*
1. $\mathsf{Map}(\mathsf{pk}_I, (r, 0, \mathsf{Propose})) = \big((r - r_{\mathrm{fv}}) \cdot P,\ (\mathsf{ord}, 1)\big)$, *which lies in the main region $[0, R \cdot P)$.*
2. *For every index $\mathsf{idx}' = (r', p', s')$ that is valid for $\mathsf{pk}_I$ (i.e. $r' \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$) with $r' \neq r$ or $p' \neq 0$, the leaf index $i' = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx}')_1$ satisfies $i' \neq (r - r_{\mathrm{fv}}) \cdot P$.*

*Consequently, if an honest participant $I$ never invokes $\mathsf{Eval}$ for round $r$ before round $r$ begins, then $\mathsf{Unexposed}(\mathsf{pk}_I, (r, 0, \mathsf{Propose}), \mathcal{Q}_{\mathrm{eval}}[I]) = 1$ holds **deterministically** prior to round $r$—independent of all prior rounds and of arbitrary recovery-pool collisions ($p' \ge P$).*

*Proof.* Since $0 < P$, $(r, 0)$ falls in the main-region branch of $\mathsf{Map}$ with $i(r, 0) = (r - r_{\mathrm{fv}}) \cdot P \in [0, R \cdot P)$. Any $(r', p')$ with $p' \ge P$ maps into the pool region $[R \cdot P, 2^d)$, which is strictly disjoint from $[0, R \cdot P)$. Any $(r', p') \neq (r, 0)$ with $p' < P$ maps to $(r' - r_{\mathrm{fv}}) \cdot P + p' \neq (r - r_{\mathrm{fv}}) \cdot P$ because $(r', p') \mapsto (r' - r_{\mathrm{fv}}) \cdot P + p'$ is injective on $[r_{\mathrm{fv}}, r_{\mathrm{lv}}] \times \{0, \dots, P - 1\}$, which contains both $(r', p')$ (by the validity hypothesis) and $(r, 0)$. Hence no query for any $(r', p') \neq (r, 0)$ ever touches leaf $i(r, 0)$. $\square$

**Theorem 4 (Seed-Chain Composition — Equivalence to Ideal-VRF Seed Chain).** *Consider a $T_{\mathrm{rnd}}$-round Algorand execution with adaptive adversary $\mathcal{A}$ making at most $q_H$ queries to $H$: $\mathcal{A}$ may register new keys (which take effect after balance lookback $\delta_b = 320$), corrupt already-registered accounts dynamically (taking effect immediately, revealing $K_I$), observe all network messages, and adaptively withhold corrupted proposals or votes. Let $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$ be the execution using the hash-based iVRF `(Eval, TieBreak, SeedOut)` for period-0 proposals and seed derivation, and let $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ be the identical Algorand execution in which:*
- *at the start of each round $r \in \{1, \dots, T_{\mathrm{rnd}}\}$ (once $Q_{r \mathbin{\dot{-}} 2}$ is fixed), for every **currently uncorrupted** online account $I \in \mathcal{U}_r \setminus \mathcal{C}$ active at `BalanceRound(r)`, the period-0 outputs are sampled fresh, uniform, and mutually independent: $y_{I, r, 0} \xleftarrow{\$} \{0,1\}^\lambda$, weight $w = \mathsf{Select}(B_I, \bar{B}, \tau_{\mathrm{propose}}, y_{I, r, 0})$, $t_{I, r, 0, \mathsf{iter}} \xleftarrow{\$} \{0,1\}^\lambda$ for $\mathsf{iter} \in \{1 \dots w\}$, and $z_{I, r} \xleftarrow{\$} \{0,1\}^\lambda$ (matching an Ideal VRF with an independent `SeedProof`), and $H$ is programmed on $X_{I, r, 0} = \{\text{HSso}, \text{HStb}_{1..w}, \text{HSsd}\}$ for $(c_{I, i(r,0), 1}, I, Q_{r \mathbin{\dot{-}} 2}, r)$ to return those ideal outputs (so all subsequent proposal broadcasts, period-0 votes, and later adaptive corruptions of $I$ remain consistent with $H$);*
- *for every account $I \in \mathcal{C}$ corrupted prior to round $r$ with key $\mathsf{pk}_I$ active at `BalanceRound(r)`, $\mathcal{A}$ is bound to at most one valid output tuple $(y_{I, r, 0}, t_{I, r, 0, \cdot}, z_{I, r})$ per $(\mathsf{pk}_I, r, Q_{r \mathbin{\dot{-}} 2})$ (matching Ideal-VRF uniqueness).*

*Then for any distinguishing predicate $\mathsf{Win}$ over the execution transcript (in particular, seed prediction, seed biasing, or lookback failure across the $T_{\mathrm{rnd}}$ rounds):*

$$
\left|\Pr\!\left[\mathsf{Win}\!\left(\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}\right)\right] - \Pr\!\left[\mathsf{Win}\!\left(\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}\right)\right]\right|
\le \mathsf{Adv}^{\mathrm{CR}}_{H, \mathcal{B}}(\lambda) + \varepsilon_{\mathrm{PR}},
$$

*where:*
- *in the **ROM**, $\varepsilon_{\mathrm{PR}} \le \dfrac{q_H}{2^\lambda}$ (independent of $U$ and $T_{\mathrm{rnd}}$);*
- *in the **QROM**, $\varepsilon_{\mathrm{PR}} \le \dfrac{(2 T_{\mathrm{rnd}} + 4) q_H + 2 T_{\mathrm{rnd}} \sqrt{q_H}}{2^{\lambda/2}}$ (independent of the validator count $U$).*

*Key rotation.* Accounts may rotate keys any number of times during the execution, each registration using a fresh master seed. The bounds above are for executions in which no two registrations share a key identity $(I, r_{\mathrm{fv}})$. If up to $m_{\mathrm{id}}$ registrations may share one, then in the ROM $\varepsilon_{\mathrm{PR}} \le m_{\mathrm{id}}\, q_H / 2^\lambda + \varepsilon_{\mathrm{coll}}$, and in the QROM the $q_H$ terms gain a factor $\sqrt{m_{\mathrm{id}}}$ and $2\,\varepsilon_{\mathrm{coll}}$ is added, as in the extension of Theorem 3. Overlapping validity ranges ($m_{\mathrm{ov}}$) cost nothing here: for each account and round only the one key active at `BalanceRound(r)` has its outputs replaced.

*Scope.* The ideal execution replaces only the **period-0 proposal outputs** (sortition output, tie-break digests, seed input). Committee selection for every other step and period still uses the real scheme in both executions. The theorem is therefore a statement about the seed chain's cryptographic inputs, not about agreement as a whole. The ROM half is complete in prose; the QROM half is a proof sketch.

*Proof.* We use a direct programmable-oracle proof (avoiding a black-box reduction to $\mathsf{Exp}^{\mathrm{mu\text{-}mPR}}$, which would fail whenever an honest proposer broadcasts $\pi$, votes in period 0, or is corrupted in a later round) and verify all three consensus requirements:

1. **Corrupted-proposer binding (one seed input per key and round).** Whenever $\mathcal{A}$ produces two openings for slot $(r, 0)$ of any account $I$ that both pass $\mathsf{VerifyOpening}$ against the ledger-fixed key $\mathsf{pk}_I$ from `BalanceRound(r)` and that give different sortition outputs, tie-break digests or `SeedOut` values $z_1 \neq z_2$, the openings differ, and by Corollary 1 the extractor $\mathcal{B}$ outputs a collision. This event is bounded by $\mathsf{Adv}^{\mathrm{CR}}_{H, \mathcal{B}}(\lambda)$. Because $\mathsf{pk}_I$ is fixed at $r \mathbin{\dot{-}} \delta_b$ ($r - 320$), $\mathcal{A}$ cannot register a new key after the re-randomization intervals determining $Q_{r \mathbin{\dot{-}} 2}$. Each corrupted proposer therefore has at most one valid $z_{I, r}$ per round, as in $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$.

   This is uniqueness of the credential and the seed input, **not** of the proposal. A corrupted proposer can sign several different block payloads with the same opening, exactly as it can with ECVRF. Authentication of the proposed value (the proposer's Ed25519 proposal-vote), the proposer's eligibility (sortition weight, checked on the proposal-vote), and the handling of equivocation and re-proposals are properties of agreement. They are the same in both executions and are not claimed here. Subject to them, the proposer's strategic choices for the seed are to withhold its proposal or to force the $p > 0$ fallback $\alpha_r = H(\text{"SD"} \parallel Q_{r \mathbin{\dot{-}} 2})$.

2. **Direct programmable-oracle replacement for honest proposers (shared-$c_1$ decoupling).**
   - **In the ROM:** We bridge $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$ and $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ in two steps:
     - *(a) Direct coupling on real $H$.* Couple $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$ and $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ on the same real random oracle $H$ (with real $\mathsf{KeyGen}$). Let $E_{\mathrm{out}}$ be the event that $\mathcal{A}$ queries $H$ on some $x \in X_{I, r, 0}$ (for an uncorrupted account $I \in \mathcal{U}_r \setminus \mathcal{C}$ active at `BalanceRound(r)`) before round $r$ starts. By Lemma 2, $c_{I, i(r,0), 1}$ has never been revealed prior to round $r$ regardless of all prior rounds and recovery-pool collisions, no prior protocol evaluation ever queried $X_{I, r, 0}$, and all $X_{I, r, 0}$ across distinct $(I, r)$ are pairwise disjoint (each input encodes $I$ and $\mathsf{enc}_{64}(r)$). Conditioned on $\neg E_{\mathrm{out}}$, every input in $X_{I, r, 0}$ is unqueried in $H$ at the start of round $r$, so the real outputs $H(X_{I, r, 0})$ are already fresh, uniform, and mutually independent—identically distributed to sampling and programming $(y_{I, r, 0}, t_{I, r, 0, 1..w}, z_{I, r})$ in $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ (and every subsequent proposal broadcast of $\pi$, period-0 `Soft`/`Cert`/`Next` vote, and later adaptive corruption of $I$ remains 100% consistent with $H$). Thus $|\Pr[\mathsf{Win}(\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}})] - \Pr[\mathsf{Win}(\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}})]| \le \Pr_{\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}}[E_{\mathrm{out}}]$.
     - *(b) Bounding $\Pr_{\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}}[E_{\mathrm{out}}]$ via $G_{\mathrm{lazy}}$.* Transition $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$ to the lazy-programming game $G_{\mathrm{lazy}}$ of Theorem 2 ($G_1$, where keygen secrets are pre-sampled independently and programmed into $T_H$ only upon reveal or corruption). The two executions agree identically until either $\mathsf{Bad}_{\mathrm{keygen}}$ (an adversary query hits an unrevealed `HScp`/`HSfp`/`HSch`/`HSfl` input) or $\mathsf{Coll}$ (two registrations sharing a key identity collide on a master seed or secret) occurs, so $\Pr_{\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}}[E_{\mathrm{out}}] \le \Pr_{G_{\mathrm{lazy}}}[E_{\mathrm{out}} \lor \mathsf{Bad}_{\mathrm{keygen}}] + \Pr_{G_{\mathrm{lazy}}}[\mathsf{Coll}]$. In $G_{\mathrm{lazy}}$, every unrevealed secret is uniform and independent of $\mathcal{A}$'s view at every query time (including which key of $I$ ends up active at `BalanceRound(r)`). Because the keygen domains (`HScp`/`HSfp`/`HSch`/`HSfl`) and output domains (`HSso`/`HStb`/`HSsd`) have disjoint domain tags, each query $x_t$ triggers $\mathsf{Bad}_{\mathrm{keygen}}$ with probability $\le m_{\mathrm{id}} / 2^\lambda$ (naming one key identity and position) or $E_{\mathrm{out}}$ with probability $\le 1 / 2^\lambda \le m_{\mathrm{id}} / 2^\lambda$ (naming one account and round, hence the single key active at `BalanceRound(r)`). Summing over $q_H$ queries and adding $\Pr_{G_{\mathrm{lazy}}}[\mathsf{Coll}] \le \varepsilon_{\mathrm{coll}}$ gives $\Pr_{\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}}[E_{\mathrm{out}}] \le m_{\mathrm{id}}\, q_H / 2^\lambda + \varepsilon_{\mathrm{coll}}$.
   - **In the QROM (proof sketch):** Corollary 2's hybrid cannot be used as it stands, for two reasons. In Corollary 2 a challenged secret is never revealed, so the final game leaves the challenge inputs unprogrammed; here $c_{I, i(r,0), 1}$ is published by proposers, exposed by period-0 voters, and released by later corruption, so $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ must keep its ideal outputs programmed in $H$ and consistency is observable. And programming $X_{I, r, 0}$ eagerly for accounts that are never selected would make the lazy oracle depend on a secret that is still unrevealed, which breaks the independence Lemma 1 needs. The argument is therefore as follows.
     - *Reprogramming sets.* Let $X_r = \bigcup_{I \in \mathcal{U}_r \setminus \mathcal{C}} X_{I, r, 0}$ and $Y_r$ the ideal outputs sampled at the start of round $r$. Write $H_{\mathrm{prog}}^{(r)}$ for $H_{\mathrm{prog}}$ overwritten at $X_1, \dots, X_r$ with $Y_1, \dots, Y_r$. Then $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$ answers every query with $H_{\mathrm{prog}}$, and $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ answers a query made during round $r$ with $H_{\mathrm{prog}}^{(r)}$.
     - *Unified lazy oracle.* Define $H_t^{\mathrm{full}}(c_t)$ to agree with $H_{\mathrm{base}}$ on $S_t^{\mathrm{int}}(c_t)$ and on every $X_{I, j, 0}$ whose secret $c_{I, i(j,0), 1}$ is still unrevealed in $c_t$, and to return the programmed values ($H_{\mathrm{prog}}$, respectively $Y_{I, j, 0}$) everywhere else. An input in $X_{I, j, 0}$ becomes programmed at the moment $c_{I, i(j,0), 1}$ is revealed by a proposal broadcast, a period-0 vote, or a corruption. $H_t^{\mathrm{full}}$ never depends on an unrevealed secret. The protocol transcript does depend on $Y_{I, j, 0}$ (for example, it shows that $I$ was not selected), but $Y_{I, j, 0}$ is independent of $c_{I, i(j,0), 1}$.
     - *Hybrids.* In $\tilde{H}^{(r)}$, queries before the start of round $r + 1$ are answered with $H_t^{\mathrm{full}}$ and rounds $1, \dots, r$ use ideal outputs; from the start of round $r + 1$ the oracle is the static $H_{\mathrm{prog}}^{(r)}$ and rounds $> r$ use real outputs. $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}} \to \tilde{H}^{(0)}$ is one Lemma 1 hop on $S_t^{\mathrm{int}}$ ($\le 2 q_H / 2^{\lambda/2}$).
     - *Transition $\tilde{H}^{(r)} \to \tilde{H}^{(r+1)}$.* (i) A batched Hop 2 at the start of round $r + 1$ replaces the real outputs on $X_{r+1}$ by $Y_{r+1}$ and the later oracle by $H_{\mathrm{prog}}^{(r+1)}$. The state at that point was produced with $H_t^{\mathrm{full}}$, and by Lemma 2 no $c_{I, i(r+1,0), 1}$ of an uncorrupted account has been revealed, so each Fourier-basis database entry, which names a single account, lies in $X_{r+1}$ with probability at most $2^{-\lambda}$: $\Pr[D \cap X_{r+1} \neq \emptyset] \le q_H / 2^\lambda$, independent of $U$. Cost $\le 2\sqrt{q_H} / 2^{\lambda/2}$. (ii) Lemma 1 on the queries made during round $r + 1$ replaces $H_{\mathrm{prog}}^{(r+1)}$ by $H_t^{\mathrm{full}}$; the two differ only on inputs whose secret is unrevealed. Cost $\le 2 q_H / 2^{\lambda/2}$.
     - *Closing hop.* $\tilde{H}^{(T_{\mathrm{rnd}})}$ uses $H_t^{\mathrm{full}}$ throughout and ideal outputs in every round. One more Lemma 1 hop replaces $H_t^{\mathrm{full}}$ by the oracle of $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$ ($\le 2 q_H / 2^{\lambda/2}$).

     Summing gives $\varepsilon_{\mathrm{PR}} \le ((2 T_{\mathrm{rnd}} + 4) q_H + 2 T_{\mathrm{rnd}} \sqrt{q_H}) / 2^{\lambda/2}$, with consistency preserved across broadcasts, period-0 votes and later corruptions because the final oracle keeps every $X_r$ programmed. This argument has not been independently checked or mechanized.
   - **Zero selection bias:** In $\mathsf{Ideal}^{\mathrm{VRF}}_{\mathcal{A}}$, because $(y_{I, r, 0}, t_{I, r, 0, 1..w}, z_{I, r})$ are sampled mutually independently and uniformly at the start of round $r$, conditioning on $I$ winning proposal sortition (a function of $y_{I, r, 0}$) and winning tie-breaking (a function of $t_{I, r, 0, 1..w}$) leaves $z_{I, r}$ identically uniform and independent. Moreover, revealing $c_{I, i(r,0), 1}$ when $I$ broadcasts its period-0 proposal exposes no higher chain link ($k \ge 2$), no fast-recovery secret, and (by Lemma 2) no other round or period.

3. **Later period-0 `Soft`/`Cert`/`Next` reveals of $c_{I, i(r,0), 1}$.** If an honest account $I$ reveals $c_{I, i(r,0), k}$ ($k \ge 2$) during `Soft`, `Cert`, or `Next` in period $(r, 0)$, the adversary learns $c_{I, i(r,0), 1}$ and with it $I$'s period-0 proposal credential, tie-break priority and $z_{I, r} = \mathsf{SeedOut}(c_{I, i(r,0), 1}, I, Q_{r \mathbin{\dot{-}} 2}, r)$, together with a valid opening for slot $(r, 0)$.
   - *This does not change the games above.* $z_{I, r}$ is already fixed (Corollary 1), and the reveal happens inside round $r$, after the outputs for round $r$ were sampled.
   - *It does not let the adversary propose as $I$ in period 0.* A period-0 proposal-vote must be signed by $I_{\mathrm{orig}} = I$ (`agreement/vote.go:117`), and its credential must carry weight $\ge 1$.
   - *Injecting $z_{I, r}$ through a later period relies on agreement, not on this scheme.* Without a sortition check, `verifyProposer` would accept a value with `OriginalPeriod = 0`, `OriginalProposer = I` and $I$'s now-public opening for any period-0 voter $I$, whether or not $I$ was selected. Under ECVRF the same fabrication needs $I$'s VRF key; here it needs only a public opening. [SPEC.md](./SPEC.md) §4.6 therefore requires `verifyProposer` to check that $I_{\mathrm{orig}}$ has propose weight $\ge 1$ under the opened value, which narrows the set of usable openings to accounts actually selected to propose in period 0. Even for those selected accounts, a fabricated re-proposal is not committed because honest nodes soft-vote a re-proposal only when it matched a next-vote quorum in the previous period, and a value reaches that quorum only after a period-0 proposal-vote signed by $I$. The soft-vote agreement rule is therefore still required for selected period-0 proposers.
   - *Timing.* No ordering between $I$'s own proposal broadcast and its later-step votes is assumed. Proposal and vote handling run concurrently (Section 4.1), so an observer may learn $I$'s priority and seed input from a later-step vote before $I$'s proposal reaches it. This is information about a value that is already fixed. Whether early knowledge of it helps an adversary schedule messages is a consensus-level question (Section 4.3).
   - By Lemma 2, $c_{I, i(r,0), 1}$ is never referenced in any other round $r' \neq r$ or any period $p' > 0$.

Combining the collision-resistance bound (item 1) and the programmable-oracle bound (item 2) completes the proof. $\square$

**Corollary 3 (Seed inputs are cryptographically isolated from pool reuse).** *In $\mathsf{Real}^{\mathrm{HS}}_{\mathcal{A}}$, up to $\mathsf{Adv}^{\mathrm{CR}} + \varepsilon_{\mathrm{PR}}$, every period-0 seed input of an uncorrupted account is uniform and independent of the adversary's view until that account first reveals a value in slot $(r, 0)$, and every account has at most one valid seed input per round. Neither property is affected by recovery-pool reuse during network stalls (Lemma 2).*

This is weaker than preservation of Algorand's seed-unpredictability and lookback guarantees, which is **not** claimed. See Section 4.3.

### 4.3 What Is Not Established: Consensus-Level Security

The results above are statements about the credential and the seed inputs. Carrying Algorand's agreement and seed-lookback analysis over to this scheme is a separate proof obligation, for these reasons:

1. **Honesty assumption.** The Algorand security model assumes that at least 80% of the online stake at round $r - 322$ is honest in round $r$ for the specified committee sizes (`algorand-specs/src/abft/non-normative/abft-nn-security-model.md`). It is not a bare two-thirds assumption, and any transferred guarantee is conditional on the same assumption and parameters.
2. **Only period-0 proposal outputs are idealized.** Theorem 4 does not replace soft, cert, next or fast-recovery committee selections by ideal ones. An argument for agreement needs pseudorandomness of all of them, with the exposure rules of $\mathsf{Unexposed}$.
3. **Predictable committees can influence the seed chain indirectly.** After a pool collision, or through the chain-ordering leak, some participants' selection in a recovery period is known in advance. Lemma 2 shows this does not reveal a future period-0 seed secret. It does not show that the adversary cannot use that knowledge to affect whether a period concludes, which proposal is committed, or whether a round falls back to the $p > 0$ seed rule, each of which changes $Q_r$.
4. **Agreement rules the composition relies on.** Authentication of proposals, proposer eligibility, equivocation handling, and the soft-vote rule for re-proposals (Section 4.2) are assumed, not proved.
5. **Exposure cases outside $\mathsf{Unexposed}$.** `Cert` before `Soft` in the same period, and pool collisions, are argued informally in Section 4.1.

---

## 5. Comparison Against Esgin et al. (AsiaCCS 2023, ePrint 2022/993)

To streamline external cryptographic review, the table below maps each component of this construction onto the indexed VRF (iVRF) framework of Esgin et al.:

| Dimension | Esgin et al. (ePrint 2022/993) | This Algorand Instantiation |
|---|---|---|
| **Variant** | Stateless iVRF, plus Forward-Secure (FS-iVRF) and Authenticated (A-iVRF) | **Stateless iVRF** (Algorand retains separate ephemeral Ed25519 voting keys; static master seed $K_I$ matches current ECVRF compromise model) |
| **Index space** | Bounded flat index set $\{0, \dots, 2^d - 1\}$ | Unbounded 3D logical index $(r, p, s)$ mapped via deterministic $\mathsf{Map}$ onto a full $2^d$-leaf tree: injective main region ($p < P$) + hashed recovery pool ($p \ge P$) |
| **Per-leaf structure** | Single leaf secret per index | Hybrid slot: $N=39$ reverse hash chain for ordered steps + 3 independent fast-recovery leaves (`Late`/`Redo`/`Down`) |
| **Freshness / Pseudorandomness** | Single-user, index never queried ($\mathsf{idx}^* \notin \mathcal{Q}_{\mathrm{eval}}$) | **Multi-user adaptive corruption** with partial-order & pool-aware $\mathsf{Unexposed}$ predicate (Theorems 2 & 3) |
| **Multi-target tweaking** | Optional salt/index tweaking | **Account- and position-tweaked** (`I`, `i`, `k`/`j`, `lvl`, `pos`, plus `r_fv` in the four secret-bearing domains) in every keygen/chain/tree hash ($\le 109$ B, 1 SHA-512/256 block), eliminating both $L \cdot N$ and $U$ loss |
| **Uniqueness** | Malicious-key uniqueness from CR of Merkle commitment | Malicious-key uniqueness + **$Q$-independent opening uniqueness** (Theorem 1 & Corollary 1) |
| **Auxiliary outputs** | Single VRF output $y$ per index | Jointly decoupled `(HSso, HStb, HSsd)` derived from the same period-0 `c_1`, with pool-isolated seed-chain composition (Lemma 2 & Theorem 4) |

---

## 6. Machine Verification & Remaining Work

### 6.1 Machine-Checked Proofs (Lean 4)
The encoding, parameter, completeness, uniqueness, and pool-isolation results in this document are machine-checked in Lean 4 (pinned via [mise.toml](./mise.toml) and [mise.lock](./mise.lock), with zero external dependencies, zero `sorry`, and only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`). Run `mise install && mise run verify` to reproduce; the task also runs `formal/scripts/check-hashids.sh`, which fails if the Lean `HashID` list and the pinned `go-algorand/protocol/hash.go` differ.

| Module | Verified Results |
|---|---|
| [formal/HashSortition/Domain.lean](./formal/HashSortition/Domain.lean) | Injectivity of `enc8`/`enc64`; exact byte lengths matching §1.2 (`52`–`125` B); single-block SHA-512/256 bound (`≤ 111` B) for all keygen/chain/tree hashes; full-tuple injectivity of each of the 12 message constructors (`msgHS*_injective`); injectivity of the combined encoding across all 12 domains (`HashInput.encode_injective`), which gives cross-domain disjointness; pairwise distinctness of the 12 `HS*` tags and prefix-freeness against all 48 `HashID` constants of the pinned `go-algorand` |
| [formal/HashSortition/Spec.lean](./formal/HashSortition/Spec.lean) | `ceilLog2` is exactly $\lceil \log_2 \rceil$ (`ceilLog2_le_iff`, `two_pow_pred_ceilLog2_lt`); full-tree invariant $R \cdot P + M = 2^d$, $M > 0$, `mapLeafIndex_lt_numLeaves`; $d \le 63$ for well-formed keys and lossless `enc64`/`enc8` encoding of leaf indices, node positions, levels and chain positions; injectivity of the step byte (`Step.toUInt8_injective`); recommended parameter table checks (`R = 1, 100k, 3M, 2^24`); definitions of `Map`, `KeyGen` (and the checked `keyGen?`), `Eval`, `TieBreak`, `SeedOut`, `VerifyOpening`, and `Verify` |
| [formal/HashSortition/Completeness.lean](./formal/HashSortition/Completeness.lean) | **Proposition 1** (`proposition1_completeness`, `proposition1_completeness_checked`): `Verify(pk, idx, Q, Eval(sk, pk, idx, Q)) = true` |
| [formal/HashSortition/Uniqueness.lean](./formal/HashSortition/Uniqueness.lean) | **Theorem 1** (`theorem1_uniqueness`), **Corollary 1** (`corollary1_opening_uniqueness`, stated for `VerifyOpening` and hence $Q$-independent), and **Corollaries 1b–1c** (`corollary1_tiebreak_uniqueness`, `corollary1_seedOut_uniqueness`) via explicit constructive collision extractor `extractOpeningCollision` |
| [formal/HashSortition/PoolIsolation.lean](./formal/HashSortition/PoolIsolation.lean) | **Lemma 2** (`lemma2_period_zero_main_region`, `lemma2_pool_isolation`, `lemma2_period_zero_unexposed`); main-region freshness for ordered steps (`main_region_partial_order_freshness`) and fast-recovery steps (`main_region_fr_freshness`); freshness of any index, including pool indices, when no query shares its leaf (`unexposed_of_no_leaf_collision`) |

**What the Lean development does not cover.**
- The pseudorandomness results (Theorems 2–4, Lemma 1, Corollary 2) and everything in Section 4.3.
- Byte-level parsing. `Step`, `InSlotSib` and `Proof` are typed structures, so the step set, sibling shape and field widths are enforced by types, and uniqueness is uniqueness of structured proofs.
- Key rotation. All Lean theorems are about one public key. Lean defines the derivations with $r_{\mathrm{fv}}$ bound in and proves the encoding injective, which is what Theorem 2 uses to separate keys, but it states no property relating two registrations.
- How often two recovery periods share a pool leaf, which depends on $H$ and is probabilistic.

### 6.2 Remaining Work
1. **Probabilistic / Quantum machine verification:** formalizing the ROM game hops (Theorem 2 and the ROM half of Theorem 4) in **EasyCrypt** (`pRHL` + `PROM`), and the QROM hops (Lemma 1, Theorem 3, and the sketches in Corollary 2 and Theorem 4) in **qrhl-tool** / EasyCrypt-QROM.
2. **Consensus-level security (Section 4.3).**
3. **Registrations sharing a key identity in the QROM.** The ROM case is proved in Theorem 2; the QROM extension after Theorem 3 is a sketch.
4. **Protocol upgrade / dual-mode transition analysis:** formalizing the transition window where ECVRF and hash-based sortition keys coexist across a consensus upgrade (including `keyreg`, `verifyProposer`, message-size limits, and seed-chain continuity across the activation round).
5. **Unified compressed-oracle QROM tightening (optional):** replacing the elementary $q_C$/$T_{\mathrm{rnd}}$ hybrid in Corollary 2 and Theorem 4 with a unified compressed-oracle `BadDB` proof to remove the linear $T_{\mathrm{rnd}}$ factor from the QROM seed-chain bound.
6. **Independent implementations.** The Go reference implementation in [ref/](./ref/) reproduces the output of the Lean definitions under a toy hash (`formal/Vectors.lean`, `mise run ref`) and publishes SHA-512/256 vectors. This tests agreement between the two on the sampled inputs; it is not a proof that the Go code refines the Lean definitions. A second implementation checked against the vectors is still needed.
