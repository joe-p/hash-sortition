# Formal Security Mapping: Hash-Based Sortition as an Indexed VRF

**Status:** initial formalization sketch, unreviewed. Companion to [SPEC.md](./SPEC.md).

This document maps the hash-based sortition construction in [SPEC.md](./SPEC.md) onto the **indexed Verifiable Random Function (iVRF)** framework of Esgin et al. (AsiaCCS 2023, ePrint 2022/993), states the adapted **uniqueness** and **pseudorandomness** games required by Algorand's hash chain and recovery pool, gives proof sketches in the Random Oracle Model (ROM) with Quantum Random Oracle Model (QROM) bounds, and bridges the primitive-level properties to Algorand ABFT.

---

## 1. Primitives, Parameters, and Domain Separation

Let $\lambda = 256$ be the security parameter, $H : \{0,1\}^* \to \{0,1\}^\lambda$ be a cryptographic hash function (SHA-512/256 in Algorand), and $\mathsf{PRF} : \{0,1\}^\lambda \times \{0,1\}^* \to \{0,1\}^\lambda$ be a pseudorandom function.

### 1.1 Public parameters
Protocol constants $(P, k, M_{\min})$ are fixed by the consensus version (recommended: $P = 2$, $k = 6$, $M_{\min} = 2^{18}$). The ordered chain length is $N = 39$, covering steps $\mathsf{Propose}\ (0)$, $\mathsf{Soft}\ (1)$, $\mathsf{Cert}\ (2)$, and $\mathsf{Next}_0 \dots \mathsf{Next}_{35}\ (3 \dots 38)$. Fast-recovery steps are $\mathcal{F} = \{\mathsf{Late}\ (253), \mathsf{Redo}\ (254), \mathsf{Down}\ (255)\}$. The valid step set is $\mathcal{S} = \{0, \dots, 38\} \cup \{253, 254, 255\}$.

For a key registered for account $I \in \{0,1\}^{256}$ over inclusive rounds $[r_{\mathrm{fv}}, r_{\mathrm{lv}}]$:

$$
\begin{aligned}
R &= r_{\mathrm{lv}} - r_{\mathrm{fv}} + 1 \\
M_{\mathrm{base}} &= \max\!\left(M_{\min},\ \left\lfloor \frac{R \cdot P}{k} \right\rfloor\right) \\
d &= \lceil \log_2(R \cdot P + M_{\mathrm{base}}) \rceil \\
M &= 2^d - R \cdot P
\end{aligned}
$$

The Merkle tree is always a full binary tree of $L = 2^d = R \cdot P + M$ leaves.

### 1.2 Domain separators and fixed-length encoding
Let $\mathsf{enc}_{64}(\cdot)$ denote 8-byte big-endian unsigned integer encoding and $\mathsf{enc}_8(\cdot)$ denote 1-byte unsigned integer encoding. All domain tags are 4 ASCII bytes starting with `HS`—mutually prefix-free and disjoint from all existing Algorand `HashID` prefixes (`algorand-specs/src/crypto/crypto-domain-separators.md`):

| Tag | Role | Input format (fixed length) | Bytes |
|---|---|---|---|
| `HScp` | PRF for chain top | `K`, `"HScp" \|\| enc64(i)` | 12 |
| `HSfp` | PRF for fast-recovery secret | `K`, `"HSfp" \|\| enc64(i) \|\| enc8(j)` | 13 |
| `HSch` | Hash-chain step (tweaked) | `"HSch" \|\| enc64(i) \|\| enc8(k) \|\| c_{k+1}` | 45 |
| `HSfl` | Fast-recovery leaf hash (tweaked) | `"HSfl" \|\| enc64(i) \|\| enc8(j) \|\| fr_i[j]` | 45 |
| `HSf1` | Fast-recovery internal (`Redo`, `Down`) | `"HSf1" \|\| enc64(i) \|\| fl_i[Redo] \|\| fl_i[Down]` | 76 |
| `HSf2` | Fast-recovery root (`Late`, `f1`) | `"HSf2" \|\| enc64(i) \|\| fl_i[Late] \|\| f1_i` | 76 |
| `HSsl` | Slot leaf commitment (tweaked) | `"HSsl" \|\| enc64(i) \|\| c_0 \|\| fr\_root_i` | 76 |
| `HSnd` | Outer Merkle internal node (tweaked) | `"HSnd" \|\| enc8(lvl) \|\| enc64(pos) \|\| left \|\| right` | 77 |
| `HSpl` | Pool index mapping | `"HSpl" \|\| I \|\| enc64(r) \|\| enc64(p)` | 52 |
| `HSso` | Sortition output | `"HSso" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s)` | 117 |
| `HStb` | Proposal tie-breaking (`iter` $\in \{1..w\}$) | `"HStb" \|\| val \|\| I \|\| Q \|\| enc64(r) \|\| enc64(p) \|\| enc8(s) \|\| enc64(iter)` | 125 |
| `HSsd` | Period-0 seed input | `"HSsd" \|\| c_1 \|\| I \|\| Q \|\| enc64(r)` | 108 |

> **Multi-target tweaking:** Including `(enc64(i), enc8(k/j))` in `HSch`/`HSfl` (and position tweaks in `HSf1`/`HSf2`/`HSsl`/`HSnd`) eliminates the $O(N \cdot 2^d)$ per-key multi-target security loss in the adaptive ROM/QROM proofs (Section 3.2) while keeping every tree/chain hash input $\le 77$ bytes—well within a single 128-byte SHA-512/256 compression block (max 111 bytes before padding)—and preserving address-independence of `root`. Adding $I$ to the tweak would additionally eliminate cross-account multi-target loss (inputs $\le 109$ bytes, still 1 block) if key-sharing across accounts is disallowed.

---

## 2. Syntax: Mapping to an Indexed VRF

An Algorand sortition key instantiates an indexed VRF tuple $(\mathsf{KeyGen}, \mathsf{Map}, \mathsf{Eval}, \mathsf{Verify})$:

### 2.1 Index space and slot mapping $\mathsf{Map}$
A logical query index is $\mathsf{idx} = (r, p, s)$ with $r \in [r_{\mathrm{fv}}, r_{\mathrm{lv}}]$, $p \in \{0, \dots, 2^{64}-1\}$, and $s \in \mathcal{S}$. Define the public deterministic map $\mathsf{Map}(\mathsf{pk}, \mathsf{idx}) \to (i, \tau)$ where $i \in \{0, \dots, 2^d - 1\}$ is the leaf index and $\tau$ is the in-slot position:

$$
i = \begin{cases}
(r - r_{\mathrm{fv}}) \cdot P + p & \text{if } p < P \\
R \cdot P + \big(H(\text{"HSpl"} \parallel I \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p)) \bmod M\big) & \text{if } p \ge P
\end{cases}
$$

$$
\tau = \begin{cases}
(\mathsf{ord},\ s + 1) & \text{if } s \in \{0, \dots, 38\} \\
(\mathsf{fr},\ s) & \text{if } s \in \{253, 254, 255\}
\end{cases}
$$

Note that $\mathsf{Map}$ is injective on the main region ($p < P$) and many-to-one on the pool region ($p \ge P$).

### 2.2 Algorithms
- **$\mathsf{KeyGen}(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}}) \to (\mathsf{pk}, \mathsf{sk})$:**
  1. Sample $K \xleftarrow{\$} \{0,1\}^\lambda$.
  2. For each $i \in \{0, \dots, 2^d - 1\}$:
     - $c_{i, N} \gets \mathsf{PRF}(K, \text{"HScp"} \parallel \mathsf{enc}_{64}(i))$; for $k = N - 1$ down to $0$, $c_{i, k} \gets H(\text{"HSch"} \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(k) \parallel c_{i, k+1})$.
     - For $j \in \mathcal{F}$, $\mathsf{fr}_i[j] \gets \mathsf{PRF}(K, \text{"HSfp"} \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j))$ and $\mathsf{fl}_i[j] \gets H(\text{"HSfl"} \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{enc}_8(j) \parallel \mathsf{fr}_i[j])$.
     - $f_{1, i} \gets H(\text{"HSf1"} \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{fl}_i[\mathsf{Redo}] \parallel \mathsf{fl}_i[\mathsf{Down}])$, $\mathsf{fr\_root}_i \gets H(\text{"HSf2"} \parallel \mathsf{enc}_{64}(i) \parallel \mathsf{fl}_i[\mathsf{Late}] \parallel f_{1, i})$.
     - $\mathsf{leaf}_i \gets H(\text{"HSsl"} \parallel \mathsf{enc}_{64}(i) \parallel c_{i, 0} \parallel \mathsf{fr\_root}_i)$.
  3. Compute the depth-$d$ binary Merkle root $\mathsf{root}$ over $(\mathsf{leaf}_0, \dots, \mathsf{leaf}_{2^d-1})$ using $H(\text{"HSnd"} \parallel \mathsf{enc}_8(\mathsf{lvl}) \parallel \mathsf{enc}_{64}(\mathsf{pos}) \parallel \mathsf{left} \parallel \mathsf{right})$ at each level $\mathsf{lvl} \in \{1 \dots d\}$ and node index $\mathsf{pos} \in \{0 \dots 2^{d-\mathsf{lvl}}-1\}$.
  4. Return $\mathsf{pk} = (\mathsf{root}, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$ and $\mathsf{sk} = K$.

- **$\mathsf{Eval}(\mathsf{sk}, \mathsf{idx}, Q) \to (y, \pi)$:**
  1. Compute $(i, \tau) \gets \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$.
  2. Derive $\mathsf{val}$ for $(i, \tau)$ ($c_{i, k}$ if $\tau = (\mathsf{ord}, k)$, or $\mathsf{fr}_i[j]$ if $\tau = (\mathsf{fr}, j)$), the in-slot sibling hashes $\mathsf{sib}_{\mathrm{in}}$ (1 hash for $\mathsf{ord}$, 2 for $\mathsf{Late}$, 3 for $\mathsf{Redo}/\mathsf{Down}$), and the $d$-hash Merkle path $\mathsf{path}_i$ from $\mathsf{leaf}_i$ to $\mathsf{root}$.
  3. Compute $y \gets H(\text{"HSso"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$ and $\pi \gets (\mathsf{val}, \mathsf{sib}_{\mathrm{in}}, \mathsf{path}_i)$.
  4. Return $(y, \pi)$. *(Derived auxiliary outputs for `Propose`—tie-breaking hashes using `HStb` and, when $p = 0$, seed input using `HSsd`—are deterministic functions of the same revealed $\mathsf{val} = c_{i, 1}$ and public inputs.)*

- **$\mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y, \pi) \to \{0, 1\}$:**
  1. Check $r_{\mathrm{fv}} \le r \le r_{\mathrm{lv}}$ and $s \in \mathcal{S}$; compute $(i, \tau) \gets \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$.
  2. Recompute $\mathsf{leaf}_i'$ from $(\mathsf{val}, \mathsf{sib}_{\mathrm{in}})$ using $k$ `HSch` hashes (if $\tau = (\mathsf{ord}, k)$) or `HSfl`/`HSf1`/`HSf2` (if $\tau = (\mathsf{fr}, j)$), followed by `HSsl`.
  3. Recompute $\mathsf{root}'$ from $(\mathsf{leaf}_i', \mathsf{path}_i)$ along the bit decomposition of $i$ using `HSnd`.
  4. Return $1$ iff $\mathsf{root}' = \mathsf{root}$ and $y = H(\text{"HSso"} \parallel \mathsf{val} \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r) \parallel \mathsf{enc}_{64}(p) \parallel \mathsf{enc}_8(s))$.

---

## 3. Formal Security Definitions and Proofs

### 3.1 Modified Uniqueness (Malicious-Key)

**Definition (Uniqueness).** An iVRF satisfies *malicious-key uniqueness* if for every efficient adversary $\mathcal{A}$, the following advantage is negligible:

$$
\mathsf{Adv}^{\mathrm{uniq}}_{\mathcal{A}}(\lambda) = \Pr\!\left[
\begin{array}{l}
(\mathsf{pk}, \mathsf{idx}, Q, (y_1, \pi_1), (y_2, \pi_2)) \gets \mathcal{A}(1^\lambda) : \\
y_1 \neq y_2 \ \land\ \mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_1, \pi_1) = 1 \ \land\ \mathsf{Verify}(\mathsf{pk}, \mathsf{idx}, Q, y_2, \pi_2) = 1
\end{array}
\right]
$$

Notice that $\mathsf{pk}$ is chosen arbitrarily by $\mathcal{A}$ (no honest $\mathsf{KeyGen}$), and uniqueness holds uniformly over both the main region and the pool region.

**Theorem 1 (Uniqueness from Collision Resistance).** *For any adversary $\mathcal{A}$ against malicious-key uniqueness, there is a collision-finding adversary $\mathcal{B}$ running in essentially the same time as $\mathcal{A}$ such that:*

$$
\mathsf{Adv}^{\mathrm{uniq}}_{\mathcal{A}}(\lambda) \le \mathsf{Adv}^{\mathrm{CR}}_{H, \mathcal{B}}(\lambda)
$$

*Proof sketch.* Fix the output $(\mathsf{pk}, \mathsf{idx}, Q, (y_1, \pi_1), (y_2, \pi_2))$ of a winning $\mathcal{A}$. Both verifications deterministically compute the same $(i, \tau) = \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$ and the same sequence of hash tags and left/right bit directions up to $\mathsf{root}$. Since $y_1 \neq y_2$ and $H(\text{"HSso"} \parallel \cdot)$ is deterministic, the revealed values must satisfy $\mathsf{val}_1 \neq \mathsf{val}_2$.

Consider the sequence of intermediate digests computed by the two verifications from bottom to top:
- If $\tau = (\mathsf{ord}, k)$: $(c_{k}, c_{k-1}, \dots, c_0, \mathsf{leaf}_i, u_1, \dots, u_d = \mathsf{root})$.
- If $\tau = (\mathsf{fr}, j)$: $(\mathsf{fr}[j], \mathsf{fl}[j], [f_1], \mathsf{fr\_root}, \mathsf{leaf}_i, u_1, \dots, u_d = \mathsf{root})$.

At the bottom of the sequence, the inputs differ ($\mathsf{val}_1 \neq \mathsf{val}_2$); at the top, both outputs equal $\mathsf{root}$. Therefore there is a first step where the two hash outputs are equal while their inputs (either the child digest or a sibling hash) differ. Because the domain tag and fixed-length formatting are identical at each position, $\mathcal{B}$ extracts a colliding pair $(m_1, m_2)$ with $m_1 \neq m_2$ and $H(m_1) = H(m_2)$. $\square$

*Corollary (Seed and tie-breaking uniqueness).* Because $\mathsf{val}_1 = \mathsf{val}_2$ holds except with collision probability, both the period-0 seed input $H(\text{"HSsd"} \parallel c_1 \parallel I \parallel Q \parallel \mathsf{enc}_{64}(r))$ and all proposal tie-breaking digests $H(\text{"HStb"} \parallel c_1 \parallel \dots \parallel \mathsf{iter})$ are likewise uniquely bound to $(\mathsf{pk}, \mathsf{idx}, Q)$.

---

### 3.2 Modified Pseudorandomness (Partial-Order & Pool-Aware)

In vanilla iVRF (Esgin et al.), the challenge index $\mathsf{idx}^*$ must simply never have been queried to $\mathsf{Eval}$. Because our construction uses a hash chain inside each slot (so querying $k$ reveals $c_1 \dots c_{k-1}$) and a many-to-one pool map (so two recovery periods can share a leaf $i$), we generalize the freshness condition to an explicit **exposure predicate**:

**Definition (Unexposed Challenge).** Given $\mathsf{pk}$, a challenge index $\mathsf{idx}^*$, and the set of prior/subsequent $\mathsf{Eval}$ query indices $\mathcal{Q}_{\mathrm{eval}}$, let $(i^*, \tau^*) = \mathsf{Map}(\mathsf{pk}, \mathsf{idx}^*)$. We say $\mathsf{Unexposed}(\mathsf{pk}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}) = 1$ iff for every $\mathsf{idx} \in \mathcal{Q}_{\mathrm{eval}}$ with $(i, \tau) = \mathsf{Map}(\mathsf{pk}, \mathsf{idx})$ and $i = i^*$:
- if $\tau^* = (\mathsf{ord}, k^*)$, then $\tau$ is **not** $(\mathsf{ord}, k)$ with $k \ge k^*$ *(queries with $k < k^*$ and fast-recovery queries on $i^*$ are allowed)*;
- if $\tau^* = (\mathsf{fr}, j^*)$, then $\tau \neq (\mathsf{fr}, j^*)$ *(ordered queries and the other two fast-recovery steps on $i^*$ are allowed)*.

**Definition (Pseudorandomness).** Consider the game $\mathsf{Exp}^{\mathrm{PR}}_{\mathcal{A}}(\lambda)$:
1. Challenger runs $(\mathsf{pk}, \mathsf{sk}) \gets \mathsf{KeyGen}(1^\lambda, I, r_{\mathrm{fv}}, r_{\mathrm{lv}})$ and gives $\mathsf{pk}$ to $\mathcal{A}$.
2. $\mathcal{A}$ makes adaptive queries to $H$ and to $\mathcal{O}_{\mathrm{eval}}(\mathsf{idx}, Q) \to \mathsf{Eval}(\mathsf{sk}, \mathsf{idx}, Q)$, recording queried indices in $\mathcal{Q}_{\mathrm{eval}}$.
3. $\mathcal{A}$ submits $(\mathsf{idx}^*, Q^*)$. Challenger samples $b \xleftarrow{\$} \{0, 1\}$. If $b = 0$, challenger computes $(y^*, \_) \gets \mathsf{Eval}(\mathsf{sk}, \mathsf{idx}^*, Q^*)$ (plus auxiliary `HStb`/`HSsd` outputs if $s^* = \mathsf{Propose}$); if $b = 1$, challenger samples uniform outputs of the same length. Challenger returns the challenge output(s) to $\mathcal{A}$.
4. $\mathcal{A}$ continues querying $H$ and $\mathcal{O}_{\mathrm{eval}}$, and outputs a guess $b'$.
5. $\mathcal{A}$ wins iff $b' = b$ and $\mathsf{Unexposed}(\mathsf{pk}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}) = 1$.

Advantage is $\mathsf{Adv}^{\mathrm{PR}}_{\mathcal{A}}(\lambda) = \left|\Pr[\mathcal{A}\text{ wins}] - \frac{1}{2}\right|$.

**Theorem 2 (Pseudorandomness in the ROM).** *Model $H$ as a random oracle. Let $\mathcal{A}$ be an adversary making at most $q_H$ random-oracle queries and $q_E$ evaluation queries. Then there exists a PRF adversary $\mathcal{B}$ such that:*

$$
\mathsf{Adv}^{\mathrm{PR}}_{\mathcal{A}}(\lambda) \le \mathsf{Adv}^{\mathrm{PRF}}_{\mathcal{B}}(\lambda) + \frac{q_H}{2^\lambda}
$$

*(Without the position tweaks on `HSch`/`HSfl`, the second term degrades by the per-key multi-target factor $(N + 3) \cdot L$ plus an internal chain-collision term $(N \cdot L)^2 / 2^{\lambda+1}$.)*

*Proof sketch (ROM).*
- **Game 0 $\to$ Game 1 (PRF hop).** Replace $\mathsf{PRF}(K, \cdot)$ inside $\mathsf{KeyGen}$ and $\mathcal{O}_{\mathrm{eval}}$ with a truly random function $F$. Every $c_{i, N}$ and every $\mathsf{fr}_i[j]$ is now an independent uniform string in $\{0,1\}^\lambda$. Because every `HSch` call carries a distinct `(i, k)` tweak, every $c_{i, k}$ ($k = 0 \dots N-1$) is a fresh uniform output of the random oracle with no possibility of cross-slot or cross-step input collision. By a direct reduction $\mathcal{B}$ to PRF security, $|\Pr[G_0] - \Pr[G_1]| \le \mathsf{Adv}^{\mathrm{PRF}}_{\mathcal{B}}(\lambda)$.
- **Game 1 $\to$ Game 2 (Challenge secret hiding).** Let $\mathsf{Bad}$ be the event that $\mathcal{A}$ ever queries $H$ on an input containing any **unrevealed secret** of any slot (i.e., any $\mathsf{fr}_i[j]$ not returned by $\mathcal{O}_{\mathrm{eval}}$, or any $c_{i, k}$ with $k$ strictly above the highest queried chain index on slot $i$).
  - Until $\mathsf{Bad}$ occurs, every unrevealed secret only influences $\mathcal{A}$'s view through domain-separated random oracle outputs (`HSch`, `HSfl`, `HSso`, `HStb`, `HSsd`) whose inputs $\mathcal{A}$ has never queried. Therefore, conditioned on $\neg\mathsf{Bad}$, the challenge output(s) (`HSso`, and optionally `HStb`/`HSsd`) are uniform and independent of $\mathcal{A}$'s view, giving $\Pr[G_2 \mid \neg\mathsf{Bad}] = \frac{1}{2}$.
  - Because every `HSch`/`HSfl` query specifies a unique `(i, k)` or `(i, j)` tweak—and every `HSso`/`HStb`/`HSsd` query specifies a unique `idx` (hence a unique `(i, \tau)`)—each RO query by $\mathcal{A}$ can match at most **one** unrevealed secret (probability $2^{-\lambda}$ per query). Summing over $q_H$ queries gives $\Pr[\mathsf{Bad}] \le q_H / 2^\lambda$.
  - By the Difference Lemma, $|\Pr[G_1] - \frac{1}{2}| \le \Pr[\mathsf{Bad}]$. $\square$

### 3.3 Quantum Random Oracle Model (QROM) Bounds
Because post-quantum security is the main motivation for replacing ECVRF:
- **Uniqueness:** Theorem 1 is a black-box reduction to collision resistance of $H$ and holds directly against quantum adversaries (against generic quantum collision search on 256-bit SHA-512/256, complexity is $O(2^{256/3}) \approx 2^{85}$ in the BHT memory model, or higher under realistic memory-cost models).
- **Pseudorandomness:** Using the semi-classical One-Way to Hiding (O2H) lemma (Ambainis–Hamburg–Unruh, CRYPTO 2019), puncturing the quantum random oracle on the set $S$ of unrevealed secrets gives a distinguishing advantage of:
  $$\mathsf{Adv}^{\mathrm{PR}}_{\mathcal{A}} \le \mathsf{Adv}^{\mathrm{PRF}}_{\mathcal{B}} + O\!\left(\frac{q_H}{2^{\lambda/2}}\right)$$
  yielding $\sim 128$ bits of post-quantum pseudorandomness security, independent of $L$ and $N$ (without position tweaks, multi-target Grover over $T = (N + 3) L \approx 2^{28.4}$ targets would degrade this to $\sim 114$ bits).
  - *Note on chain induction in QROM:* Making the $N$-step chain induction fully tight in the QROM requires puncturing all unrevealed chain links $c_{i^*, k^*}, \dots, c_{i^*, N}$ simultaneously (as in the $S$-puncturing above) or stepping through $N$ O2H hybrids (costing at most an extra factor of $N$). A full self-contained QROM proof is left as follow-up work (Section 5).

---

## 4. Bridging to Algorand ABFT

To plug Theorems 1 and 2 into Algorand's agreement protocol, four protocol-level facts connect the iVRF games to consensus safety and liveness:

1. **No grinding at registration (key-before-seed).** Keys for round $r$ are looked up at $r - \delta_b$ ($\delta_b = 320$), while the sortition seed $Q_{r-\delta_s}$ ($\delta_s = 2$) is derived from rounds well after $r - 320$ (crossing two 160-round re-randomisation intervals). Thus $\mathsf{pk}$ is fixed before $Q^*$ is determined, matching the order of events in both games.
2. **Main-region freshness ($p < P$).** On $p < P$, $\mathsf{Map}$ is injective in $(r, p)$. Within any period $(r, p)$, an honest participant advances through ordered steps in strictly non-decreasing order (`Propose` $\to$ `Soft` $\to$ `Cert` $\to$ `Next_0` $\to \dots$), and both `abft-broadcast-rules.md` and `go-algorand/agreement/player.go` enforce `step <= cert` before emitting a `Cert` vote. Hence $\mathsf{Unexposed}(\mathsf{pk}, \mathsf{idx}^*, \mathcal{Q}_{\mathrm{eval}}) = 1$ holds deterministically for every future step of an honest participant (barring in-flight network race between a node's own `Cert` and `Next_0` votes).
3. **Pool-region degradation ($p \ge P$).** After $n$ overflow periods over a key's life, a fresh recovery period $(r^*, p^*)$ maps to an already-queried pool slot with probability at most $1 - e^{-n/M}$ (Section 5 of [SPEC.md](./SPEC.md)). When no collision occurs, $\mathsf{Unexposed}$ holds and Theorem 2 applies verbatim. When a collision *does* occur, pseudorandomness is lost only for that participant (its selection becomes predictable to observers of the earlier reveal), while **Theorem 1 (uniqueness) still holds unconditionally**—the participant still cannot bias its sortition weight, produce conflicting credentials, or grind the seed.
4. **Fast-recovery repetition.** Repeating `Late`/`Redo`/`Down` every $\lambda_f = 300\text{ s}$ queries the exact same $(\mathsf{idx}, Q)$, intentionally re-emitting the same deterministic credential—identical to ECVRF today.

---

## 5. Remaining Formalization Work

1. **Full QROM proof of the tweaked and untweaked chain + Merkle construction** (explicit O2H extractor and exact constants for the $N$-link chain).
2. **Multi-user / adaptive corruption security** (proving that corrupting a subset of participants and learning their master seeds $K$ does not affect honest participants' pseudorandomness—straightforward by key independence, but should be stated explicitly).
3. **Seed-chain composition** (formalizing that replacing the separate `SeedProof` VRF with `H("HSsd" || c_1 || I || Q_{r-2} || enc64(r))` preserves Algorand's seed unpredictability and lookback bounds against adaptive withholding).
