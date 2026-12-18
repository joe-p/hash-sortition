# Formal Security Mapping: Hash-Based Sortition as an Indexed VRF

**Status:** formalization draft, unreviewed. Companion to [SPEC.md](./SPEC.md).

This document maps the hash-based sortition construction in [SPEC.md](./SPEC.md) onto the **indexed Verifiable Random Function (iVRF)** framework of Esgin et al. (AsiaCCS 2023, ePrint 2022/993), proves **completeness**, **malicious-key uniqueness** (in the standard model from collision resistance), and **multi-user adaptive-corruption pseudorandomness** in the single-primitive Random Oracle Model (ROM), states Quantum Random Oracle Model (QROM) bounds, and bridges the primitive-level properties to Algorand ABFT.

---

## 1. Primitives, Parameters, and Domain Separation

Let $\lambda = 256$ be the security parameter and $H : \{0,1\}^* \to \{0,1\}^\lambda$ be a single cryptographic hash function (SHA-512/256 in Algorand). All secret derivation, chain hashing, Merkle commitments, pool indexing, and sortition/seed outputs are instantiated from $H$ under mutually disjoint domain separators; no separate PRF primitive is required.

### 1.1 Public parameters
Protocol constants $(P, k, M_{\min}, R_{\max})$ are fixed by the consensus version (recommended: $P = 2$, $k = 6$, $M_{\min} = 2^{18}$, $R_{\max} = \mathsf{MaxKeyregValidPeriod} + 1 = 2^{24}$). The ordered chain length is $N = 39$, covering steps $\mathsf{Propose}\ (0)$, $\mathsf{Soft}\ (1)$, $\mathsf{Cert}\ (2)$, and $\mathsf{Next}_0 \dots \mathsf{Next}_{35}\ (3 \dots 38)$. Fast-recovery steps are $\mathcal{F} = \{\mathsf{Late}\ (253), \mathsf{Redo}\ (254), \mathsf{Down}\ (255)\}$. The valid step set is $\mathcal{S} = \{0, \dots, 38\} \cup \{253, 254, 255\}$.

For a key registered for account $I \in \{0,1\}^{256}$ over inclusive rounds $[r_{\mathrm{fv}}, r_{\mathrm{lv}}]$ with $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$ and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$:

$$
\begin{aligned}
R &= r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \\
M_{\mathrm{base}} &= \max\!\left(M_{\min},\ \left\lfloor \frac{R \cdot P}{k} \right\rfloor\right) \\
d &= \lceil \log_2(R \cdot P + M_{\mathrm{base}}) \rceil \\
M &= 2^d - R \cdot P
\end{aligned}
$$

The Merkle tree is always a full binary tree of $L = 2^d = R \cdot P + M$ leaves. Under the recommended parameters and $R \le 2^{24}$, $d \le 26$ and $M < 2^{26}$.

### 1.2 Domain separators and fixed-length encoding
Let $\mathsf{enc}_{64}(\cdot)$ denote 8-byte big-endian unsigned integer encoding and $\mathsf{enc}_8(\cdot)$ denote 1-byte unsigned integer encoding. All domain tags are 4 ASCII bytes starting with `HS`—mutually distinct, fixed-length, and prefix-free with respect to every existing Algorand `HashID` prefix (`algorand-specs/src/crypto/crypto-domain-separators.md`):

| Tag | Role | Input format (fixed length) | Bytes | SHA-512/256 blocks |
|---|---|---|---|---|
| `HScp` | Master-seed derivation for chain top | `"HScp" \|\| K \|\| I \|\| enc64(i)` | 76 | 1 |
| `HSfp` | Master-seed derivation for fast-recovery secret | `"HSfp" \|\| K \|\| I \|\| enc64(i) \|\| enc8(j)` | 77 | 1 |
| `HSch` | Hash-chain step (account- and position-tweaked) | `"HSch" \|\| I \|\| enc64(i) \|\| enc8(k) \|\| c_{k+1}` | 77 | 1 |
| `HSfl` | Fast-recovery leaf hash (account- and position-tweaked) | `"HSfl" \|\| I \|\| enc64(i) \|\| enc8(j) \|\| fr_i[j]` | 77 | 1 |
| `HSf1` | Fast-recovery internal (`Redo`, `Down`) | `"HSf1" \|\| I \|\| enc64(i) \|\| fl_i[Redo] \|\| fl_i[Down]` | 108 | 1 |
| `HSf2` | Fast-recovery root (`Late`, `f1`) | `"HSf2" \|\| I \|\| enc64(i) \|\| fl_i[Late] \|\| f1_i` | 108 | 1 |
| `HSsl` | Slot leaf commitment | `"HSsl" \|\| I \|\| enc64(i) \|\| c_0 \|\| fr\_root_i` | 108 | 1 |
| `HSnd` | Outer Merkle internal node | `"HSnd" \|\| I \|\| enc8(lvl) \|\| enc64(pos) \|\| left \|\| right` | 109 | 1 |
| `HSpl` | Pool index mapping | `"HSpl" \|\| I \|\| enc64(r) \|\| enc64(p)` | 52 | 1 |
| `HSso` | Sortition output | `"HSso" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s)` | 117 | 2 |
| `HStb` | Proposal tie-breaking (`iter` $\in \{1 \dots w\}$) | `"HStb" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s) \|\| enc64(iter)` | 125 | 2 |
| `HSsd` | Period-0 seed input | `"HSsd" \|\| c_1 \|\| I \|\| Q \|\| enc64(r)` | 108 | 1 |

> **Account-bound multi-target tweaking:** Every keygen, chain, and tree hash includes the 32-byte account address $I$ alongside its slot/step/node position, while remaining $\le 109$ bytes—within a single 128-byte SHA-512/256 compression block (maximum 111 bytes before 17-byte SHA-512 padding). Binding the Merkle root to $I$ disallows sharing a single root across multiple accounts, and in return eliminates **both** the $O(N \cdot 2^d)$ per-key multi-target loss **and** the $O(U)$ cross-account multi-user loss in the ROM and QROM proofs (Sections 3.3–3.4).

---

## 2. Syntax: Mapping to an Indexed VRF

An Algorand sortition key instantiates an account-bound indexed VRF tuple $(\mathsf{KeyGen}, \mathsf{Map}, \mathsf{Eval}, \mathsf{Verify})$, together with deterministic auxiliary outputs $(\mathsf{TieBreak}, \mathsf{SeedOut})$ derived from the same revealed secret at `Propose`.

### 2.1 Public key validity, index space, and slot mapping $\mathsf{Map}$
A public key is a tuple $\mathsf{pk} = (\mathsf{root}, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$. We say $\mathsf{pk}$ is **well-formed** iff $\mathsf{root} \in \{0,1\}^{256}$, $I \in \{0,1\}^{256}$, $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$, and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$.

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
  1. Verify $r_{\mathrm{fv}} \le r_{\mathrm{lv}}$ and $R = r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$; compute $(d, M)$ from $(R, P, k, M_{\min})$.
  2. Sample $K \xleftarrow{\$} \{0,1\}^\lambda$.
  3. For each $i \in \{0, \dots, 2^d - 1\}$:
     - $c_{i, N} \gets H(\text{"HScp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(i))$; for $k = N - 1$ down to $0$, $c_{i, k} \gets H(\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel c_{i, k+1})$.
     - For $j \in \mathcal{F}$, $\mathsf{fr}_i[j] \gets H(\text{"HSfp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j))$ and $\mathsf{fl}_i[j] \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_i[j])$.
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
  - $\mathsf{TieBreak}(\mathsf{val}, I, Q, \mathsf{idx}, \mathsf{iter}) \coloneqq H(\text{"HStb"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s) \parallel \mathsf{enc}_{64}(\mathsf{iter}))$ for $\mathsf{iter} \in \{1, \dots, w\}$.
  - $\mathsf{SeedOut}(\mathsf{val}, I, Q, r) \coloneqq H(\text{"HSsd"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r))$ (used only when $p = 0$).

- **$\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y, \pi) \to \{0, 1\}$:**
  1. Check that $\mathsf{pk}$ is well-formed, $r_{\mathrm{fv}} \le r \le r_{\mathrm{lv}}$, $p \in \{0, \dots, 2^{64}-1\}$, and $s \in \mathcal{S}$; otherwise return $0$. Compute $(d, M)$ and $(i, \tau) \gets \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$.
  2. Enforce canonical proof parsing: check $\mathsf{val} \in \{0,1\}^\lambda$, $|\mathsf{path}_i| = d$ with each $w_{\mathsf{lvl}} \in \{0,1\}^\lambda$, and $|\mathsf{sib}_{\mathrm{in}}| = 1$ if $\tau = (\mathsf{ord}, k)$, $2$ if $\tau = (\mathsf{fr}, \mathsf{Late})$, or $3$ if $\tau \in \{(\mathsf{fr}, \mathsf{Redo}), (\mathsf{fr}, \mathsf{Down})\}$; otherwise return $0$.
  3. Recompute $\mathsf{leaf}_i'$ deterministically from $(\mathsf{val}, \mathsf{sib}_{\mathrm{in}})$:
     - If $\tau = (\mathsf{ord}, k)$ with $\mathsf{sib}_{\mathrm{in}} = (\tilde{f})$: set $u_k = \mathsf{val}$; for $t = k - 1$ down to $0$, set $u_t \gets H(\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(t) \parallel u_{t+1})$; set $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel u_0 \parallel \tilde{f})$.
     - If $\tau = (\mathsf{fr}, \mathsf{Late})$ with $\mathsf{sib}_{\mathrm{in}} = (\tilde{f}_1, \tilde{c}_0)$: compute $\tilde{\ell} \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(\mathsf{Late}) \parallel \mathsf{val})$, $\tilde{f}_2 \gets H(\text{"HSf2"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{\ell} \parallel \tilde{f}_1)$, $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{c}_0 \parallel \tilde{f}_2)$.
     - If $\tau = (\mathsf{fr}, \mathsf{Redo})$ (resp. $\mathsf{Down}$) with $\mathsf{sib}_{\mathrm{in}} = (\tilde{s}_1, \tilde{s}_2, \tilde{c}_0)$: compute $\tilde{\ell} \gets H(\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{val})$, $\tilde{f}_1 \gets H(\text{"HSf1"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{\ell} \parallel \tilde{s}_1)$ (resp. $\tilde{s}_1 \parallel \tilde{\ell}$), $\tilde{f}_2 \gets H(\text{"HSf2"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{s}_2 \parallel \tilde{f}_1)$, $\mathsf{leaf}_i' \gets H(\text{"HSsl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \tilde{c}_0 \parallel \tilde{f}_2)$.
  4. Recompute $\mathsf{root}'$ from $(\mathsf{leaf}_i', \mathsf{path}_i)$: set $h_0 = \mathsf{leaf}_i'$ and $\mathsf{cur}_0 = i$. For $\mathsf{lvl} = 1, \dots, d$:
     - Let $\mathsf{pos} = \lfloor \mathsf{cur}_{\mathsf{lvl}-1} / 2 \rfloor$ and $b_{\mathsf{lvl}} = \mathsf{cur}_{\mathsf{lvl}-1} \bmod 2$.
     - Set $(\mathsf{left}, \mathsf{right}) = (h_{\mathsf{lvl}-1}, w_{\mathsf{lvl}})$ if $b_{\mathsf{lvl}} = 0$, else $(w_{\mathsf{lvl}}, h_{\mathsf{lvl}-1})$.
     - Compute $h_{\mathsf{lvl}} \gets H(\text{"HSnd"} \parallel I \parallel \mathsf{enc}_8(\mathsf{lvl}) \parallel \mathsf{enc}_{64}(\mathsf{pos}) \parallel \mathsf{left} \parallel \mathsf{right})$ and set $\mathsf{cur}_{\mathsf{lvl}} = \mathsf{pos}$.
     - Set $\mathsf{root}' = h_d$.
  5. Return $1$ iff $\mathsf{root}' = \mathsf{root}$ and $y = H(\text{"HSso"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$.

---

## 3. Formal Security Definitions and Proofs

### 3.1 Completeness (Correctness)

**Proposition 1 (Perfect Completeness).** *For every account $I \in \{0,1\}^{256}$, every valid range $[r_{\mathrm{fv}}, r_{\mathrm{lv}}]$ with $1 \le r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$, every $\mathsf{idx} = (r, p, s)$ with $r \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$, $p \in \{0, \dots, 2^{64}-1\}$, $s \in \mathcal{S}$, and every $Q \in \{0,1\}^{256}$:*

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

*Corollary 1 (Auxiliary-output and opening uniqueness).* By the same proof, any adversary producing two accepting proofs $\pi_1 \neq \pi_2$ for the same $(\mathsf{pk}, \mathsf{idx}, Q)$—whether differing in $\mathsf{val}$ (and hence in $\mathsf{TieBreak}$ or $\mathsf{SeedOut}$) or only in $(\mathsf{sib}_{\mathrm{in}}, \mathsf{path}_i)$—yields a collision in $H$ at the first step $t$ where $m^{(1)}_t \neq m^{(2)}_t$ and $h^{(1)}_t = h^{(2)}_t$. In particular, for any fixed $(\mathsf{pk}, \mathsf{idx}, Q)$, the revealed value $\mathsf{val}$, all tie-breaking digests $\mathsf{TieBreak}(\mathsf{val}, \dots, \mathsf{iter})$, and the period-0 seed input $\mathsf{SeedOut}(\mathsf{val}, I, Q, r)$ are uniquely bound except with collision probability.

---

### 3.3 Multi-User Adaptive-Corruption Pseudorandomness (ROM)

In vanilla iVRF (Esgin et al.), the challenge index $\mathsf{idx}^*$ must simply never have been queried to $\mathsf{Eval}$. Because our construction uses a hash chain inside each slot (so querying $k$ reveals $c_1 \dots c_{k-1}$), a many-to-one pool map (so two recovery periods can share a leaf $i$), and auxiliary `Propose` outputs (`HStb`/`HSsd`), we define a **multi-user, adaptive-corruption, partial-order & pool-aware pseudorandomness** game.

**Definition (Unexposed Challenge).** Given $\mathsf{pk}_I$, a challenge index $\mathsf{idx}^*$, and the set $\mathcal{Q}_{\mathrm{eval}}[I]$ of indices queried to $\mathcal{O}_{\mathrm{eval}}$ for account $I$, let $(i^*, \tau^*) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx}^*)$. We say $\mathsf{Unexposed}(\mathsf{pk}_I, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I]) = 1$ iff for every $\mathsf{idx} \in \mathcal{Q}_{\mathrm{eval}}[I]$ with $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx})$ and $i = i^*$:
- if $\tau^* = (\mathsf{ord}, k^*)$, then $\tau$ is **not** $(\mathsf{ord}, k)$ with $k \ge k^*$ *(earlier ordered steps $k < k^*$ and fast-recovery steps on $i^*$ remain allowed)*;
- if $\tau^* = (\mathsf{fr}, j^*)$, then $\tau \neq (\mathsf{fr}, j^*)$ *(ordered steps and the other two fast-recovery steps on $i^*$ remain allowed)*.

**Definition (Multi-User Adaptive-Corruption Pseudorandomness).** Fix a random oracle $H$ and bit $b \in \{0, 1\}$. The experiment $\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ runs with an adversary $\mathcal{A}$ making at most $q_H$ queries to $H$, registering up to $U$ honest accounts with distinct addresses, and making adaptive queries to the following oracles:

- **$\mathcal{O}_{\mathrm{keygen}}(I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$:** If $I$ has not already been registered and $1 \le r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \le R_{\max}$, run $(\mathsf{pk}_I, K_I) \gets \mathsf{KeyGen}^H(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$, add $I$ to the registered set $\mathcal{U}$, initialize $\mathcal{Q}_{\mathrm{eval}}[I] \gets \emptyset$, and return $\mathsf{pk}_I$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{corrupt}}(I)$:** If $I \in \mathcal{U}$, add $I$ to the corrupted set $\mathcal{C}$ and return the master seed $K_I$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{eval}}(I, \mathsf{idx}, Q)$:** If $I \in \mathcal{U}$ and $\mathsf{idx}$ is valid for $\mathsf{pk}_I$, record $\mathsf{idx} \in \mathcal{Q}_{\mathrm{eval}}[I]$ and return $\mathsf{Eval}^H(K_I, \mathsf{pk}_I, \mathsf{idx}, Q)$. Otherwise return $\bot$.
- **$\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$** *(callable once)*: Verify $I^* \in \mathcal{U}$, $\mathsf{idx}^* = (r^*, p^*, s^*)$ is valid for $\mathsf{pk}_{I^*}$, and $w^* \in \{0, \dots, w_{\max}\}$ (the number of `HStb` tie-breaking hashes requested when $s^* = \mathsf{Propose}$). Let $(i^*, \tau^*) \gets \mathsf{Map}^H(\mathsf{pk}_{I^*}, \mathsf{idx}^*)$ and let $\mathsf{val}^*$ be user $I^*$'s secret at $(i^*, \tau^*)$.
  - If $b = 0$: compute $y^* \gets H(\text{"HSso"} \parallel \mathsf{val}^* \parallel I^* \parallel Q^* \parallel \mathsf{enc}_{64}(r^*) \parallel \mathsf{enc}_{64}(p^*) \parallel \mathsf{enc}_8(s^*))$. If $s^* = \mathsf{Propose}$, also compute $t^*_{\mathsf{iter}} \gets \mathsf{TieBreak}^H(\mathsf{val}^*, I^*, Q^*, \mathsf{idx}^*, \mathsf{iter})$ for $\mathsf{iter} = 1, \dots, w^*$, and if $p^* = 0$, compute $z^* \gets \mathsf{SeedOut}^H(\mathsf{val}^*, I^*, Q^*, r^*)$.
  - If $b = 1$: sample $y^* \xleftarrow{\$} \{0,1\}^\lambda$ (and each $t^*_{\mathsf{iter}} \xleftarrow{\$} \{0,1\}^\lambda$ if $s^* = \mathsf{Propose}$, and $z^* \xleftarrow{\$} \{0,1\}^\lambda$ if $s^* = \mathsf{Propose} \land p^* = 0$) independently and uniformly.
  - Return $(y^*, (t^*_1, \dots, t^*_{w^*}), z^*)$ (omitting auxiliary fields when not applicable).

At the end of the execution, $\mathcal{A}$ outputs a bit $b' \in \{0, 1\}$. The experiment outputs $b'$ if $\mathcal{O}_{\mathrm{chal}}$ was called once, $I^* \notin \mathcal{C}$, and $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 1$; otherwise it outputs $0$. Define the distinguishing advantage:

$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \coloneqq \left|\Pr\!\left[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, 0}_{\mathcal{A}}(\lambda) = 1\right] - \Pr\!\left[\mathsf{Exp}^{\mathrm{mu\text{-}PR}, 1}_{\mathcal{A}}(\lambda) = 1\right]\right|.
$$

*(Note: Returning $0$ on freshness violation prevents trivial adversaries from inflating advantage via invalid queries; for a legitimate adversary that always preserves freshness, $\frac{1}{2}\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) = \left|\Pr[b' = b] - \frac{1}{2}\right|$.)*

**Theorem 2 (Multi-User Adaptive-Corruption Pseudorandomness in the ROM).** *Model $H$ as a random oracle. For any adversary $\mathcal{A}$ making at most $q_H$ queries to $H$ and an arbitrary number $U$ of user registrations, corruptions, and evaluation queries:*

$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \le \frac{2 q_H}{2^\lambda}
\qquad\text{(equivalently, } \left|\Pr[b' = b] - \tfrac{1}{2}\right| \le \frac{q_H}{2^\lambda}\text{ for legitimate } \mathcal{A}\text{).}
$$

*The bound is independent of the number of users $U$, the tree size $L = 2^d$, the chain length $N$, and the number of evaluation/corruption queries.*

*Proof.* Fix $b \in \{0, 1\}$. We define a sequence of three games $G_0^b, G_1^b, G_2^b$, where $G_0^b$ is $\mathsf{Exp}^{\mathrm{mu\text{-}PR}, b}_{\mathcal{A}}(\lambda)$ with $H$ implemented via a lazy table $T_H$: on query $x$, if $T_H[x]$ is defined return $T_H[x]$, else sample $T_H[x] \xleftarrow{\$} \{0,1\}^\lambda$ and return it. Because all 12 domain tags are mutually disjoint 4-byte prefixes, queries with different tags never collide in $T_H$; in particular, `HSpl` queries inside $\mathsf{Map}$ never overlap with any secret-bearing domain.

**Game $G_1^b$ (Deferred sampling of master-seed derivations `HScp`/`HSfp`).**
Modify $\mathcal{O}_{\mathrm{keygen}}(I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$ so that after sampling $K_I \xleftarrow{\$} \{0,1\}^\lambda$, it samples every $c_{I, i, N} \xleftarrow{\$} \{0,1\}^\lambda$ and every $\mathsf{fr}_{I, i}[j] \xleftarrow{\$} \{0,1\}^\lambda$ directly and independently, **without** inserting $(\text{"HScp"} \parallel K_I \parallel I \parallel \mathsf{enc}_{64}(i))$ or $(\text{"HSfp"} \parallel K_I \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j))$ into $T_H$. If $\mathcal{A}$ later calls $\mathcal{O}_{\mathrm{corrupt}}(I)$, the oracle retroactively programs $T_H$ at those entries with $c_{I, i, N}$ and $\mathsf{fr}_{I, i}[j]$ (overwriting nothing if already set) and returns $K_I$.

Let $\mathsf{Bad}_{\mathrm{seed}}$ be the event that $\mathcal{A}$ ever queries $H$ on an input of the form $\text{"HScp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(i)$ or $\text{"HSfp"} \parallel K \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j)$ where $I$ is registered (either before or after the query), $I \notin \mathcal{C}$ at the time of the query, and $K = K_I$.
- In $G_0^b$, all `HScp`/`HSfp` inputs evaluated during $\mathcal{O}_{\mathrm{keygen}}$ are pairwise distinct across all $(I, i, j)$ because user addresses $I$ are distinct. Hence, unless $\mathcal{A}$ queries one of those inputs before $\mathcal{O}_{\mathrm{corrupt}}(I)$ (which is precisely $\mathsf{Bad}_{\mathrm{seed}}$), $T_H$ never has a pre-existing conflicting entry during $\mathcal{O}_{\mathrm{keygen}}$ or $\mathcal{O}_{\mathrm{corrupt}}$, and the joint distribution of $\mathcal{A}$'s view and the game output in $G_0^b$ and $G_1^b$ is identical.
- In $G_1^b$, every uncorrupted $K_I$ is completely absent from $T_H$ and independent of $\mathcal{A}$'s view (including all $\mathsf{pk}_I$ and $\mathcal{O}_{\mathrm{eval}}$ outputs). Because each `HScp`/`HSfp` query specifies a single account address $I$, it matches at most one $K_I$ (whether $K_I$ was sampled before the query or freshly sampled later during $\mathcal{O}_{\mathrm{keygen}}(I)$), with probability at most $2^{-\lambda}$. Summing over the $q_{\mathrm{prf}}$ queries of $\mathcal{A}$ with tag `HScp` or `HSfp`:
  $$\left|\Pr[G_0^b = 1] - \Pr[G_1^b = 1]\right| \le \Pr_{G_1^b}[\mathsf{Bad}_{\mathrm{seed}}] \le \frac{q_{\mathrm{prf}}}{2^\lambda}.$$

**Game $G_2^b$ (Deferred programming of unrevealed slot secrets and ideal challenge).**
Modify $G_1^b$ as follows:
1. During $\mathcal{O}_{\mathrm{keygen}}(I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$, sample **all** chain values $c_{I, i, N}, \dots, c_{I, i, 0} \xleftarrow{\$} \{0,1\}^\lambda$ and **all** fast-recovery pairs $(\mathsf{fr}_{I, i}[j], \mathsf{fl}_{I, i}[j]) \xleftarrow{\$} \{0,1\}^\lambda \times \{0,1\}^\lambda$ independently uniformly at random, **without** programming $T_H$ at `HSch` or `HSfl`. Compute $f_{1, i}, \mathsf{fr\_root}_i, \mathsf{leaf}_i$, and the Merkle tree `HSnd` normally using $T_H$ (which only read the public values $c_{I, i, 0}$ and $\mathsf{fl}_{I, i}[j]$). Initialize $\mathsf{max\_ord}[I, i] \gets 0$ and $\mathsf{rev\_fr}[I, i] \gets \emptyset$ for all $i$.
2. On $\mathcal{O}_{\mathrm{eval}}(I, \mathsf{idx}, Q)$ with $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, \mathsf{idx})$:
   - If $\tau = (\mathsf{ord}, k)$ and $k > \mathsf{max\_ord}[I, i]$, retroactively program $T_H[\text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(t) \parallel c_{I, i, t+1}] \gets c_{I, i, t}$ for $t = \mathsf{max\_ord}[I, i], \dots, k - 1$ (without overwriting existing entries) and set $\mathsf{max\_ord}[I, i] \gets k$.
   - If $\tau = (\mathsf{fr}, j)$ and $j \notin \mathsf{rev\_fr}[I, i]$, retroactively program $T_H[\text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_{I, i}[j]] \gets \mathsf{fl}_{I, i}[j]$ (without overwriting) and add $j$ to $\mathsf{rev\_fr}[I, i]$.
   - Compute $y$ via $T_H$ on `HSso` and return $(y, \pi)$.
3. On $\mathcal{O}_{\mathrm{corrupt}}(I)$: retroactively program all remaining unprogrammed `HScp`, `HSfp`, `HSch`, and `HSfl` transitions of user $I$ into $T_H$, set $\mathsf{max\_ord}[I, i] \gets N$ and $\mathsf{rev\_fr}[I, i] \gets \mathcal{F}$ for all $i$, and return $K_I$.
4. On $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$: **regardless of $b$**, sample $y^*$ (and each $t^*_{\mathsf{iter}}$ and $z^*$, when applicable) independently and uniformly from $\{0,1\}^\lambda$, without reading or modifying $T_H$.

At any point during execution, call a secret **unrevealed** if it is $c_{I, i, k}$ with $k > \mathsf{max\_ord}[I, i]$ or $\mathsf{fr}_{I, i}[j]$ with $j \notin \mathsf{rev\_fr}[I, i]$ (for a registered user $I \notin \mathcal{C}$, or for an account $I$ not yet registered whose secret will be sampled when $\mathcal{O}_{\mathrm{keygen}}(I)$ runs). Define $\mathsf{Bad}_{\mathrm{sec}}$ as the event that $\mathcal{A}$ queries $H$ on an input $x$ matching any unrevealed secret at the time of the query:
- $x = \text{"HSch"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel v$ with $v = c_{I, i, k+1}$ unrevealed;
- $x = \text{"HSfl"} \parallel I \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel v$ with $v = \mathsf{fr}_{I, i}[j]$ unrevealed;
- $x = \text{"HSso"} \parallel v \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s)$ with $v$ equal to the unrevealed secret at $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, (r, p, s))$;
- $x = \text{"HStb"} \parallel v \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s) \parallel \mathsf{enc}_{64}(\mathsf{iter})$ with $v$ equal to the unrevealed secret at $(i, \tau) = \mathsf{Map}(\mathsf{pk}_I, (r, p, s))$;
- $x = \text{"HSsd"} \parallel v \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r)$ with $v$ equal to the unrevealed secret $c_{I, i, 1}$ at $(i, (\mathsf{ord}, 1)) = \mathsf{Map}(\mathsf{pk}_I, (r, 0, \mathsf{Propose}))$.

Compare $G_1^b$ and $G_2^b$ up to the first point (if any) where $\mathcal{A}$ violates freshness (i.e., either calls $\mathcal{O}_{\mathrm{corrupt}}(I^*)$ or calls $\mathcal{O}_{\mathrm{eval}}(I^*, \mathsf{idx}, Q)$ causing $\mathsf{Unexposed}(\mathsf{pk}_{I^*}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I^*]) = 0$):
- Once freshness is violated, both $G_1^b$ and $G_2^b$ deterministically output $0$ at the end of the game.
- Prior to any freshness violation, conditioned on $\neg\mathsf{Bad}_{\mathrm{sec}}$:
  1. In $G_1^b$, because every `(I, i, k)` for `HSch` and every `(I, i, j)` for `HSfl` is globally unique across all registered accounts, no two `KeyGen` hashes collide and no pre-query by $\mathcal{A}$ hits them; hence by induction from $k = N-1$ down to $0$, every $c_{I, i, k}$ and $\mathsf{fl}_{I, i}[j]$ is freshly uniform and independent of higher chain secrets.
  2. Every retroactive programming in $G_2^b$ during $\mathcal{O}_{\mathrm{eval}}$ or $\mathcal{O}_{\mathrm{corrupt}}$ hits an unqueried slot of $T_H$.
  3. On $\mathcal{O}_{\mathrm{chal}}(I^*, \mathsf{idx}^*, Q^*, w^*)$ (for $b = 0$), freshness guarantees that $\mathsf{val}^*$ has not been revealed and no prior or subsequent $\mathcal{O}_{\mathrm{eval}}$ query can hit the exact challenge `HSso` input (different $I$ differs in the address field; same $I^*$ with $\mathsf{Unexposed} = 1$ implies $(i, \tau) \neq (i^*, \tau^*)$, hence $\mathsf{idx} \neq \mathsf{idx}^*$), while $\mathcal{O}_{\mathrm{eval}}$ never queries the `HStb` or `HSsd` domains at all. Furthermore, the `HSso`, `HStb` (for distinct $\mathsf{iter} \in \{1 \dots w^*\}$), and `HSsd` inputs are pairwise distinct. Thus, conditioned on $\neg\mathsf{Bad}_{\mathrm{sec}}$, all challenge outputs in $G_1^0$ are freshly uniform and independent of $\mathcal{A}$'s view—identical to $G_2^0$. (For $b = 1$, challenge outputs are already uniform in both $G_1^1$ and $G_2^1$.)

Hence $G_1^b$ and $G_2^b$ produce the exact same output unless $\mathsf{Bad}_{\mathrm{sec}}$ occurs. In $G_2^b$, every unrevealed secret is information-theoretically independent of $\mathcal{A}$'s entire view. Because every query $x$ with tag in $\{\text{HSch}, \text{HSfl}, \text{HSso}, \text{HStb}, \text{HSsd}\}$ uniquely identifies at most one $(I, i, \tau)$ (once $\mathcal{O}_{\mathrm{keygen}}(I)$ fixes $\mathsf{pk}_I$, $\mathsf{Map}(\mathsf{pk}_I, \cdot)$ is deterministic), each such query hits the corresponding unrevealed secret with probability at most $2^{-\lambda}$. Summing over the $q_{\mathrm{sec}}$ queries of $\mathcal{A}$ in those five domains:
$$\left|\Pr[G_1^b = 1] - \Pr[G_2^b = 1]\right| \le \Pr_{G_2^b}[\mathsf{Bad}_{\mathrm{sec}}] \le \frac{q_{\mathrm{sec}}}{2^\lambda}.$$

**Final step.** In $G_2^b$, the bit $b$ is never used anywhere in the experiment, so $\Pr[G_2^0 = 1] = \Pr[G_2^1 = 1]$. Because the domain tags of $q_{\mathrm{prf}}$ (`HScp`, `HSfp`) and $q_{\mathrm{sec}}$ (`HSch`, `HSfl`, `HSso`, `HStb`, `HSsd`) are disjoint, $q_{\mathrm{prf}} + q_{\mathrm{sec}} \le q_H$. By the triangle inequality:
$$
\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda)
= \left|\Pr[G_0^0 = 1] - \Pr[G_0^1 = 1]\right|
\le \sum_{b \in \{0, 1\}} \left(\left|\Pr[G_0^b = 1] - \Pr[G_1^b = 1]\right| + \left|\Pr[G_1^b = 1] - \Pr[G_2^b = 1]\right|\right)
\le \frac{2(q_{\mathrm{prf}} + q_{\mathrm{sec}})}{2^\lambda} \le \frac{2 q_H}{2^\lambda}. \quad \square
$$

> **Remark on key rotation for the same account.** Algorand accounts hold at most one active participation key at any round, rotating keys periodically (e.g., every $3\text{M}$ rounds, so $m \le 10$ rotations over a decade). Across $m$ independent key rotations of the same account $I$, the same argument yields $\le 2 m q_H / 2^\lambda$ (negligible for realistic $m$); if desired, even that small factor $m$ can be eliminated at zero extra SHA-512/256 block cost by appending $\mathsf{enc}_{64}(r_{\mathrm{fv}})$ to `HScp`/`HSfp`/`HSch`/`HSfl` (inputs 84–85 bytes $\le 111$ bytes).

---

### 3.4 Quantum Random Oracle Model (QROM) Bounds
Because post-quantum security is the primary motivation for replacing ECVRF:
- **Uniqueness:** Theorem 1 is a black-box reduction to collision resistance of $H$ and holds directly against quantum adversaries (against generic quantum collision search on 256-bit SHA-512/256, complexity is $O(2^{256/3}) \approx 2^{85}$ in the BHT memory model, or higher under realistic memory-cost models).
- **Multi-user pseudorandomness:** Because every secret-bearing domain (`HScp`, `HSfp`, `HSch`, `HSfl`, `HSso`, `HStb`, `HSsd`) is tweaked with the account address $I$ and exact position $(i, k/j)$, every unrevealed secret occupies a unique point in the oracle domain across all $U$ users. Applying the semi-classical One-Way to Hiding (O2H) lemma (Ambainis–Hamburg–Unruh, CRYPTO 2019) together with adaptive reprogramming (Grilo–Hövelmanns–Hülsing–Majenz, EUROCRYPT 2021) for the lazily programmed secrets gives an expected QROM bound of:
  $$\mathsf{Adv}^{\mathrm{mu\text{-}PR}}_{\mathcal{A}}(\lambda) \le O\!\left(\frac{q_H}{2^{\lambda/2}}\right)$$
  yielding $\sim 128$ bits of post-quantum pseudorandomness security, independent of $U$, $L$, and $N$ (without account- and position-tweaks, multi-target Grover over $U \cdot (N + 3) L$ targets would degrade security by $\frac{1}{2}\log_2(U (N + 3) L)$ bits—e.g., $\sim 22$ bits lost at $U = 2^{16}, L = 2^{23}$).
  - *Status:* Turning this into a self-contained QROM proof with explicit constants for interleaved quantum $H$ queries and adaptive classical $\mathcal{O}_{\mathrm{eval}}/\mathcal{O}_{\mathrm{corrupt}}$ queries (handling the shrinking punctured set $S_t$ without a factor-$L$ guessing loss) is Step 2 of the remaining work (Section 5).

---

## 4. Bridging to Algorand ABFT

To plug Proposition 1 and Theorems 1–2 into Algorand's agreement protocol, five protocol-level facts connect the iVRF games to consensus safety and liveness:

1. **No grinding at registration (key-before-seed).** Keys for round $r$ are looked up at $r - \delta_b$ ($\delta_b = 320$), while the sortition seed $Q_{r-\delta_s}$ ($\delta_s = 2$) is derived from rounds well after $r - 320$ (crossing two 160-round re-randomisation intervals). Thus $\mathsf{pk}_I$ is fixed before $Q^*$ is determined, matching the order of events in both games.
2. **Main-region freshness ($p < P$).** On $p < P$, $\mathsf{Map}$ is injective in $(r, p)$. Within any period $(r, p)$, an honest participant advances through ordered steps in strictly non-decreasing order (`Propose` $\to$ `Soft` $\to$ `Cert` $\to$ `Next_0` $\to \dots$), and both `abft-broadcast-rules.md` and `go-algorand/agreement/player.go` enforce `step <= cert` before emitting a `Cert` vote. Hence $\mathsf{Unexposed}(\mathsf{pk}_I, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}[I]) = 1$ holds deterministically for every future step of an honest participant (barring an in-flight network race between a node's own `Cert` and `Next_0` votes).
3. **Pool-region degradation ($p \ge P$) and modulo bias.** In the ROM, $\mathsf{uint}_{256}(H(\text{"HSpl"} \parallel I \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p))) \bmod M$ has statistical distance at most $\Delta_{\mathrm{mod}} \le M / 2^\lambda < 2^{-230}$ from uniform over $\{0, \dots, M-1\}$. After $n$ overflow periods over a key's life, a fresh recovery period $(r^*, p^*)$ collides with an already-queried pool slot with probability at most $1 - (1 - 1/M)^n + n \cdot M / 2^\lambda \approx 1 - e^{-n/M}$ (Section 5 of [SPEC.md](./SPEC.md)). When no collision occurs, $\mathsf{Unexposed}$ holds and Theorem 2 applies verbatim. When a collision *does* occur, pseudorandomness is lost only for that participant (its selection becomes predictable to observers of the earlier reveal), while **Theorem 1 (uniqueness) still holds unconditionally**—the participant still cannot bias its sortition weight, produce conflicting credentials, or grind the seed.
4. **Pool isolation of period-0 seed inputs.** Because $p = 0 < P$ always maps into the injective main region $[0, R \cdot P)$—strictly disjoint from the pool region $[R \cdot P, 2^d)$—pool collisions during network stalls can **never** expose any period-0 seed secret $c_{(r, 0), 1}$.
5. **Fast-recovery repetition.** Repeating `Late`/`Redo`/`Down` every $\lambda_f = 300\text{ s}$ queries the exact same $(\mathsf{idx}, Q)$, intentionally re-emitting the same deterministic credential—identical to ECVRF today.

---

## 5. Remaining Formalization Work

1. **Full self-contained QROM proof of the tweaked (and untweaked) chain + Merkle construction:** explicit dynamic-set semi-classical O2H / adaptive-reprogramming (or compressed-oracle) proof handling interleaved quantum $H$ queries and adaptive classical $\mathcal{O}_{\mathrm{eval}}/\mathcal{O}_{\mathrm{corrupt}}$ queries without a factor-$L$ guessing loss, with exact constants.
2. **Seed-chain composition:** formalizing that replacing the separate `SeedProof` VRF with $\mathsf{SeedOut}(c_1, I, Q_{r-2}, r) = H(\text{"HSsd"} \parallel c_1 \parallel I \parallel Q_{r-2} \parallel \mathsf{enc}_{64}(r))$—including the fact that $c_1$ is shared across `HSso`/`HStb`/`HSsd` and derivable from later period-0 `Soft`/`Cert`/`Next` reveals—preserves Algorand's seed unpredictability and lookback bounds against adaptive proposer withholding.
3. **Esgin et al. comparison & machine-checked verification (optional):** an explicit mapping table against the definitions in Esgin et al. (ePrint 2022/993) and machine-checked verification of Theorem 1 (uniqueness) and the ROM game hops (e.g., in Lean or EasyCrypt).
