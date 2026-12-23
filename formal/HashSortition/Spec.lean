import HashSortition.Domain

/-!
# Hash-Based Sortition iVRF Specification (`SECURITY.md` §§1–2)

Formalizes the public parameters, tree sizing `(R, M_base, d, M)`, valid step
set `S` (42 steps), unbalanced 42-leaf in-slot mini-tree (zero cross-step
leakage), deterministic slot mapping `Map`, `KeyGen`, `Eval`, `TieBreak`,
`SeedOut`, `VerifyOpening`, and `Verify`, parameterized over an arbitrary hash
function `H : Bytes → Digest`.

Trusted boundary: `Step` and `Proof` are typed structures. The step set
(bytes `39..252` are not representable) and 32-byte field widths are enforced
by the types, while sibling list lengths (`inSib.length = s.inDepth`,
`path.length = d`) are checked explicitly in `verifyOpening`; the byte-level
wire parser of `SPEC.md` §4.5 is not modelled.
-/

namespace HashSortition

/-- Arbitrary cryptographic hash function `H : {0,1}* → {0,1}^256`. -/
abbrev HashFn := Bytes → Digest

/-- Valid protocol step set `S = {0..38} ∪ {253, 254, 255}` (42 steps). -/
inductive Step where
  | propose
  | soft
  | cert
  | next (j : Fin 36)
  | late
  | redo
  | down
  deriving DecidableEq, Repr

/-- Canonical 1-byte wire value for every valid step. -/
def Step.toUInt8 : Step → UInt8
  | .propose => 0
  | .soft    => 1
  | .cert    => 2
  | .next j  => UInt8.ofNat (3 + j.val)
  | .late    => 253
  | .redo    => 254
  | .down    => 255

/-- The one-byte step encoding is injective: distinct steps hash distinct bytes. -/
theorem Step.toUInt8_injective {s t : Step} (h : s.toUInt8 = t.toUInt8) : s = t := by
  have hn := congrArg UInt8.toNat h
  cases s <;> cases t <;>
    simp [Step.toUInt8] at hn
  all_goals first
    | rfl
    | (rename_i a b; have := a.isLt; have := b.isLt; exact congrArg Step.next (Fin.ext (by omega)))
    | (rename_i a; have := a.isLt; exfalso; omega)

/-- Enumeration of all 42 valid steps. -/
def allSteps : List Step :=
  [.propose, .soft, .cert, .late, .redo, .down] ++
    (List.finRange 36).map Step.next

theorem allSteps_length : allSteps.length = 42 := by decide

theorem allSteps_nodup : allSteps.Nodup := by decide

theorem mem_allSteps (s : Step) : s ∈ allSteps := by
  cases s with
  | propose => decide
  | soft    => decide
  | cert    => decide
  | late    => decide
  | redo    => decide
  | down    => decide
  | next j  =>
    simp only [allSteps, List.mem_append, List.mem_map]
    right
    exact ⟨j, List.mem_finRange j, rfl⟩

/-! ### Unbalanced 42-Leaf In-Slot Tree Geometry (`SECURITY.md` §2.2)

Root `leaf_i` sits at `(lvl = 0, pos = 0)`. Left child of `(lvl, pos)` is
`(lvl + 1, 2 * pos)`; right child is `(lvl + 1, 2 * pos + 1)`.
The 42 leaves (`3 + 1 + 2 + 4 + 32 = 42`, 41 internal nodes, zero dummy leaves)
sit at depths `2, 4, 5, 6, 9`:
- `Propose (0)`   → `(2, 0)`   (`00`)
- `Soft (1)`      → `(2, 1)`   (`01`)
- `Cert (2)`      → `(2, 2)`   (`10`)
- `Late (253)`    → `(4, 12)`  (`1100`)
- `Redo (254)`    → `(5, 26)`  (`11010`)
- `Down (255)`    → `(5, 27)`  (`11011`)
- `Next_0..3`     → `(6, 56 + j)`         (`1110` ‖ 2-bit `j`)
- `Next_4..35`    → `(9, 480 + (j - 4))`  (`1111` ‖ 5-bit `j - 4`) -/

/-- In-slot tree depth of step `s` (`∈ {2, 4, 5, 6, 9}`). -/
def stepInDepth : Step → Nat
  | .propose => 2
  | .soft    => 2
  | .cert    => 2
  | .late    => 4
  | .redo    => 5
  | .down    => 5
  | .next j  => if j.val < 4 then 6 else 9

/-- In-slot tree position of step `s` at level `stepInDepth s`. -/
def stepInPos : Step → Nat
  | .propose => 0
  | .soft    => 1
  | .cert    => 2
  | .late    => 12
  | .redo    => 26
  | .down    => 27
  | .next j  => if j.val < 4 then 56 + j.val else 480 + (j.val - 4)

abbrev Step.inDepth := stepInDepth
abbrev Step.inPos   := stepInPos

/-- The unique step placed at leaf `(lvl, pos)` of the unbalanced 42-leaf
in-slot tree, or `none` if `(lvl, pos)` is an internal node (or out of tree). -/
def leafAt? (lvl pos : Nat) : Option Step :=
  match lvl, pos with
  | 2, 0  => some .propose
  | 2, 1  => some .soft
  | 2, 2  => some .cert
  | 4, 12 => some .late
  | 5, 26 => some .redo
  | 5, 27 => some .down
  | 6, p  => if h : 56 ≤ p ∧ p < 60 then some (.next ⟨p - 56, by omega⟩) else none
  | 9, p  => if h : 480 ≤ p ∧ p < 512 then some (.next ⟨p - 480 + 4, by omega⟩) else none
  | _, _  => none

theorem stepInDepth_le_9 (s : Step) : stepInDepth s ≤ 9 := by
  cases s with
  | next j => simp only [stepInDepth]; split <;> omega
  | _ => decide

theorem stepInDepth_ge_2 (s : Step) : 2 ≤ stepInDepth s := by
  cases s with
  | next j => simp only [stepInDepth]; split <;> omega
  | _ => decide

theorem stepInPos_lt_two_pow_depth (s : Step) : stepInPos s < 2 ^ stepInDepth s := by
  cases s with
  | next j =>
    have hj := j.isLt
    simp only [stepInPos, stepInDepth]
    split <;> omega
  | _ => decide

/-- Every parent position `pos / 2` in the in-slot tree is `< 256` (fits in `UInt8`). -/
theorem stepInPos_div_two_lt_256 (s : Step) : stepInPos s / 2 < 256 := by
  cases s with
  | next j =>
    have hj := j.isLt
    simp only [stepInPos]
    split <;> omega
  | _ => decide

/-- Every ancestor position `stepInPos s / 2^k` (`k ≥ 1`) fits strictly in `UInt8`. -/
theorem inSlot_parentPos_lt_256 (s : Step) {k : Nat} (hk : 1 ≤ k) :
    stepInPos s / 2 ^ k < 256 := by
  have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2 : stepInPos s / 2 ^ k ≤ stepInPos s / 2 := Nat.div_le_div_left h1 (by omega)
  exact Nat.lt_of_le_of_lt h2 (stepInPos_div_two_lt_256 s)

/-- Every internal node position in the in-slot tree encodes losslessly in `enc8`. -/
theorem inSlot_parentPos_faithful (s : Step) {k : Nat} (hk : 1 ≤ k) :
    (UInt8.ofNat (stepInPos s / 2 ^ k)).toNat = stepInPos s / 2 ^ k := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (inSlot_parentPos_lt_256 s hk)

/-- Every internal node level (`0..8`) in the in-slot tree encodes losslessly in `enc8`. -/
theorem inSlot_level_faithful (s : Step) {k : Nat} (hk : 1 ≤ k) (hle : k ≤ stepInDepth s) :
    (UInt8.ofNat (stepInDepth s - k)).toNat = stepInDepth s - k := by
  have hd := stepInDepth_le_9 s
  rw [UInt8.toNat_ofNat']
  omega

/-- `leafAt?` recovers every step `s` at its assigned `(inDepth, inPos)`. -/
theorem leafAt?_step (s : Step) : leafAt? (stepInDepth s) (stepInPos s) = some s := by
  cases s with
  | next j =>
    have hj := j.isLt
    simp only [stepInDepth, stepInPos]
    split
    · rename_i hlt
      simp only [leafAt?]
      have hcond : 56 ≤ 56 + j.val ∧ 56 + j.val < 60 := by omega
      simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq, Step.next.injEq]
      apply Fin.ext; dsimp only; omega
    · rename_i hge
      simp only [leafAt?]
      have hcond : 480 ≤ 480 + (j.val - 4) ∧ 480 + (j.val - 4) < 512 := by omega
      simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq, Step.next.injEq]
      apply Fin.ext; dsimp only; omega
  | _ => rfl

private theorem allSteps_ancestors_internal :
    allSteps.all (fun s =>
      (List.range (stepInDepth s)).all (fun k =>
        decide (stepInDepth s - (k + 1) < 9) &&
        (leafAt? (stepInDepth s - (k + 1)) (stepInPos s / 2 ^ (k + 1))).isNone)) = true := by
  decide

/-- Every proper ancestor `(inDepth - k, inPos / 2^k)` (`1 ≤ k ≤ inDepth`) of
every valid step is a genuine internal node (`lvl < 9` and `leafAt? = none`). -/
theorem ancestor_not_leaf (s : Step) {k : Nat} (hk : 1 ≤ k) (hle : k ≤ stepInDepth s) :
    stepInDepth s - k < 9 ∧ leafAt? (stepInDepth s - k) (stepInPos s / 2 ^ k) = none := by
  have hmem := mem_allSteps s
  have hall := List.all_eq_true.mp allSteps_ancestors_internal s hmem
  have hkm : k - 1 ∈ List.range (stepInDepth s) := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp hall (k - 1) hkm
  have hkEq : k - 1 + 1 = k := by omega
  rw [hkEq, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcheck
  exact hcheck

/-- Prefix-free distinctness of all 42 `(inDepth, inPos)` leaves: no step leaf
is an ancestor of (or equal in position to) another distinct step leaf. -/
theorem step_inSlot_prefix_free {s₁ s₂ : Step} {k : Nat}
    (hdepth : stepInDepth s₁ + k = stepInDepth s₂)
    (hpos : stepInPos s₂ / 2 ^ k = stepInPos s₁) :
    s₁ = s₂ ∧ k = 0 := by
  cases k with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at hdepth hpos
    have h1 := leafAt?_step s₁
    have h2 := leafAt?_step s₂
    rw [hdepth, ← hpos] at h1
    rw [h1] at h2
    exact ⟨Option.some.inj h2, rfl⟩
  | succ k' =>
    have hanc := (ancestor_not_leaf s₂ (k := k' + 1) (by omega) (by omega)).2
    have hd : stepInDepth s₂ - (k' + 1) = stepInDepth s₁ := by omega
    rw [hd, hpos, leafAt?_step s₁] at hanc
    cases hanc

/-! ### Outer Merkle Tree Sizing (`SECURITY.md` §1.1) -/

/-- Exact `⌈log₂(n)⌉` for positive `n` (with `ceilLog2 0 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · rename_i h
    simp only [Nat.pow_zero]
    omega
  · rename_i h
    have hpos : n - 1 ≠ 0 := by omega
    have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) :=
      (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
    omega

/-- `ceilLog2 n` is the least exponent whose power of two is at least `n`. -/
theorem ceilLog2_le_iff (n m : Nat) : ceilLog2 n ≤ m ↔ n ≤ 2 ^ m := by
  constructor
  · intro h
    exact Nat.le_trans (le_two_pow_ceilLog2 n) (Nat.pow_le_pow_right (by omega) h)
  · intro h
    unfold ceilLog2
    split
    · omega
    · rename_i hn
      have hpos : n - 1 ≠ 0 := by omega
      have hlt : Nat.log2 (n - 1) < m := (Nat.log2_lt hpos).mpr (by omega)
      omega

/-- Minimality: for `n ≥ 2` the next smaller power of two is strictly below `n`,
so `ceilLog2 n = ⌈log₂ n⌉` exactly. -/
theorem two_pow_pred_ceilLog2_lt {n : Nat} (h : 2 ≤ n) : 2 ^ (ceilLog2 n - 1) < n := by
  have hpos : 1 ≤ ceilLog2 n := by unfold ceilLog2; split <;> omega
  refine Nat.lt_of_not_le (fun hc => ?_)
  have := (ceilLog2_le_iff n (ceilLog2 n - 1)).mpr hc
  omega

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  (ceilLog2_le_iff _ _).mpr (Nat.le_trans h (le_two_pow_ceilLog2 b))

/-- Protocol constants `(P, ρ, M_min, R_max)` (`SECURITY.md` §1.1). -/
structure Params where
  P     : Nat
  rho   : Nat
  M_min : Nat
  R_max : Nat
  hP    : 1 ≤ P
  hrho  : 1 ≤ rho
  hMmin : 1 ≤ M_min
  hRmax : 1 ≤ R_max
  hdMax : ceilLog2 (R_max * P + max M_min (R_max * P / rho)) ≤ 63

/-- Recommended Balanced protocol constants (`SPEC.md` §1, `SECURITY.md` §1.1). -/
def recommendedParams : Params where
  P     := 2
  rho   := 6
  M_min := 2 ^ 18
  R_max := 2 ^ 24
  hP    := by omega
  hrho  := by omega
  hMmin := by decide
  hRmax := by decide
  hdMax := by decide

/-- Derived Merkle tree parameters for key lifetime `R = r_lv - r_fv + 1`. -/
structure TreeParams where
  R      : Nat
  M_base : Nat
  d      : Nat
  M      : Nat
  deriving DecidableEq, Repr

def deriveTreeParams (cfg : Params) (r_fv r_lv : UInt64) : TreeParams :=
  let R := r_lv.toNat - r_fv.toNat + 1
  let M_base := max cfg.M_min (R * cfg.P / cfg.rho)
  let d := ceilLog2 (R * cfg.P + M_base)
  let M := 2 ^ d - R * cfg.P
  { R, M_base, d, M }

theorem deriveTreeParams_M_ge_M_base (cfg : Params) (r_fv r_lv : UInt64) :
    (deriveTreeParams cfg r_fv r_lv).M_base ≤ (deriveTreeParams cfg r_fv r_lv).M := by
  simp only [deriveTreeParams]
  have h := le_two_pow_ceilLog2 ((r_lv.toNat - r_fv.toNat + 1) * cfg.P +
    max cfg.M_min ((r_lv.toNat - r_fv.toNat + 1) * cfg.P / cfg.rho))
  omega

theorem deriveTreeParams_M_pos (cfg : Params) (r_fv r_lv : UInt64) :
    0 < (deriveTreeParams cfg r_fv r_lv).M := by
  have h1 := deriveTreeParams_M_ge_M_base cfg r_fv r_lv
  have h2 : cfg.M_min ≤ (deriveTreeParams cfg r_fv r_lv).M_base := Nat.le_max_left _ _
  have h3 := cfg.hMmin
  omega

theorem deriveTreeParams_full_tree (cfg : Params) (r_fv r_lv : UInt64) :
    (deriveTreeParams cfg r_fv r_lv).R * cfg.P + (deriveTreeParams cfg r_fv r_lv).M =
      2 ^ (deriveTreeParams cfg r_fv r_lv).d := by
  simp only [deriveTreeParams]
  have h := le_two_pow_ceilLog2 ((r_lv.toNat - r_fv.toNat + 1) * cfg.P +
    max cfg.M_min ((r_lv.toNat - r_fv.toNat + 1) * cfg.P / cfg.rho))
  omega

/-- A key whose lifetime is within `R_max` has depth `d ≤ d_max ≤ 63`. -/
theorem deriveTreeParams_d_le_63 (cfg : Params) (r_fv r_lv : UInt64)
    (hR : r_lv.toNat - r_fv.toNat + 1 ≤ cfg.R_max) :
    (deriveTreeParams cfg r_fv r_lv).d ≤ 63 := by
  simp only [deriveTreeParams]
  refine Nat.le_trans (ceilLog2_mono ?_) cfg.hdMax
  have h1 : (r_lv.toNat - r_fv.toNat + 1) * cfg.P ≤ cfg.R_max * cfg.P :=
    Nat.mul_le_mul_right _ hR
  have h2 : (r_lv.toNat - r_fv.toNat + 1) * cfg.P / cfg.rho ≤ cfg.R_max * cfg.P / cfg.rho :=
    Nat.div_le_div_right h1
  omega

theorem deriveTreeParams_d_le_64 (cfg : Params) (r_fv r_lv : UInt64)
    (hR : r_lv.toNat - r_fv.toNat + 1 ≤ cfg.R_max) :
    (deriveTreeParams cfg r_fv r_lv).d ≤ 64 :=
  Nat.le_succ_of_le (deriveTreeParams_d_le_63 cfg r_fv r_lv hR)

/-- Concrete parameter table sanity checks matching `SPEC.md` §5. -/
theorem recommended_R_1 :
    (deriveTreeParams recommendedParams 1 1).d = 19 ∧
    (deriveTreeParams recommendedParams 1 1).M = 524286 := by decide

theorem recommended_R_100k :
    (deriveTreeParams recommendedParams 0 99999).d = 19 ∧
    (deriveTreeParams recommendedParams 0 99999).M = 324288 := by decide

theorem recommended_R_3M :
    (deriveTreeParams recommendedParams 0 2999999).d = 23 ∧
    (deriveTreeParams recommendedParams 0 2999999).M = 2388608 := by decide

theorem recommended_R_max :
    (deriveTreeParams recommendedParams 0 (2^24 - 1)).d = 26 ∧
    (deriveTreeParams recommendedParams 0 (2^24 - 1)).M = 33554432 := by decide

/-! ### Public Key, Logical Index, and Slot Mapping `Map` (`SECURITY.md` §2.1) -/

structure PubKey where
  root : Digest
  addr : Address
  r_fv : UInt64
  r_lv : UInt64
  deriving DecidableEq

/-- Well-formedness predicate on `pk` (`SECURITY.md` §2.1). -/
def PubKey.WellFormed (cfg : Params) (pk : PubKey) : Prop :=
  1 ≤ pk.r_lv.toNat ∧
  pk.r_fv.toNat ≤ pk.r_lv.toNat ∧
  pk.r_lv.toNat - pk.r_fv.toNat + 1 ≤ cfg.R_max

instance (cfg : Params) (pk : PubKey) : Decidable (pk.WellFormed cfg) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Logical query index `idx = (r, p, s)`. -/
structure Index where
  r : UInt64
  p : UInt64
  s : Step
  deriving DecidableEq, Repr

/-- Index validity with respect to `pk`. -/
def Index.ValidFor (pk : PubKey) (idx : Index) : Prop :=
  pk.r_fv.toNat ≤ idx.r.toNat ∧ idx.r.toNat ≤ pk.r_lv.toNat

instance (pk : PubKey) (idx : Index) : Decidable (idx.ValidFor pk) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Deterministic leaf-index mapping `Map(pk, r, p) → i` (`SECURITY.md` §2.1).
Pool indices hash `pk.root` via `HSpl` so pool assignments are bound to the key
registration. -/
def mapLeafIndex (cfg : Params) (H : HashFn) (pk : PubKey) (r p : UInt64) : Nat :=
  let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
  if p.toNat < cfg.P then
    (r.toNat - pk.r_fv.toNat) * cfg.P + p.toNat
  else
    tp.R * cfg.P + (uint256 (H (msgHSpl pk.root r p)) % tp.M)

/-- Every valid index maps to a leaf index strictly below `2^d`. -/
theorem mapLeafIndex_lt_numLeaves (cfg : Params) (H : HashFn) (pk : PubKey)
    (hvalid : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat) :
    mapLeafIndex cfg H pk r p < 2 ^ (deriveTreeParams cfg pk.r_fv pk.r_lv).d := by
  unfold mapLeafIndex
  dsimp only
  have hfull := deriveTreeParams_full_tree cfg pk.r_fv pk.r_lv
  have hMpos := deriveTreeParams_M_pos cfg pk.r_fv pk.r_lv
  split
  · rename_i hp
    have hR : (deriveTreeParams cfg pk.r_fv pk.r_lv).R = pk.r_lv.toNat - pk.r_fv.toNat + 1 := rfl
    have hsub : r.toNat - pk.r_fv.toNat + 1 ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).R := by
      omega
    have hmul : (r.toNat - pk.r_fv.toNat) * cfg.P + p.toNat <
        (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := by
      calc (r.toNat - pk.r_fv.toNat) * cfg.P + p.toNat
          < (r.toNat - pk.r_fv.toNat) * cfg.P + cfg.P := Nat.add_lt_add_left hp _
        _ = (r.toNat - pk.r_fv.toNat + 1) * cfg.P := by rw [Nat.succ_mul]
        _ ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := Nat.mul_le_mul_right cfg.P hsub
    omega
  · have hmod := Nat.mod_lt (uint256 (H (msgHSpl pk.root r p))) hMpos
    omega

/-! ### Lossless integer encodings

For a well-formed key, `d ≤ 63`, so the leaf index, every ancestor position,
and every tree level fit their `enc64` / `enc8` fields without wrapping. The
`UInt64.ofNat` / `UInt8.ofNat` conversions used below are therefore faithful. -/

theorem mapLeafIndex_lt_two_pow_64 (cfg : Params) (H : HashFn) (pk : PubKey) {r p : UInt64}
    (hwf : pk.WellFormed cfg)
    (hvalid : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat) :
    mapLeafIndex cfg H pk r p < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (mapLeafIndex_lt_numLeaves cfg H pk hvalid)
    (Nat.pow_le_pow_right (by omega) (deriveTreeParams_d_le_64 cfg pk.r_fv pk.r_lv hwf.2.2))

/-- The leaf index and all of its ancestors' positions encode losslessly. -/
theorem nodePos_toUInt64_faithful (cfg : Params) (H : HashFn) (pk : PubKey) {r p : UInt64}
    (hwf : pk.WellFormed cfg)
    (hvalid : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat) (lvl : Nat) :
    (UInt64.ofNat (mapLeafIndex cfg H pk r p / 2 ^ lvl)).toNat =
      mapLeafIndex cfg H pk r p / 2 ^ lvl := by
  have h := mapLeafIndex_lt_two_pow_64 cfg H pk (r := r) (p := p) hwf hvalid
  have hle : mapLeafIndex cfg H pk r p / 2 ^ lvl ≤ mapLeafIndex cfg H pk r p := Nat.div_le_self _ _
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle h)

/-- Every outer tree level `1..d` encodes losslessly in one byte. -/
theorem level_toUInt8_faithful (cfg : Params) (pk : PubKey) (hwf : pk.WellFormed cfg)
    {lvl : Nat} (hlvl : lvl ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).d) :
    (UInt8.ofNat lvl).toNat = lvl := by
  have hd := deriveTreeParams_d_le_64 cfg pk.r_fv pk.r_lv hwf.2.2
  rw [UInt8.toNat_ofNat']
  omega

/-! ### Unbalanced 42-Leaf In-Slot Tree (`SECURITY.md` §2.2) -/

/-- Per-step secret `val_{i, s} = H("HSsp" ‖ K ‖ I ‖ enc64(r_fv) ‖ enc64(i) ‖ enc8(s))`. -/
def stepSecret (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) (s : Step) : Digest :=
  H (msgHSsp K I fv i s.toUInt8)

/-- Per-step leaf hash `sl_{i, s} = H("HSsl" ‖ I ‖ enc64(r_fv) ‖ enc64(i) ‖ enc8(s) ‖ val_{i, s})`. -/
def stepLeaf (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) (s : Step) : Digest :=
  H (msgHSsl I fv i s.toUInt8 (stepSecret H K I fv i s))

/-- Structural recursion helper computing node `(lvl, pos)` of the unbalanced
42-leaf in-slot tree with `fuel = 9 - lvl`. -/
def inSlotNodeAux (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest) :
    (fuel lvl pos : Nat) → Digest
  | 0, lvl, pos =>
      match leafAt? lvl pos with
      | some s => stepLf s
      | none   => stepLf .propose
  | fuel + 1, lvl, pos =>
      match leafAt? lvl pos with
      | some s => stepLf s
      | none   =>
          H (msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat pos)
              (inSlotNodeAux H I i stepLf fuel (lvl + 1) (2 * pos))
              (inSlotNodeAux H I i stepLf fuel (lvl + 1) (2 * pos + 1)))

/-- Digest of node `(lvl, pos)` in the unbalanced 42-leaf in-slot tree. -/
def inSlotNode (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (lvl pos : Nat) : Digest :=
  inSlotNodeAux H I i stepLf (9 - lvl) lvl pos

theorem inSlotNode_leaf (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (s : Step) :
    inSlotNode H I i stepLf (stepInDepth s) (stepInPos s) = stepLf s := by
  unfold inSlotNode
  cases h : 9 - stepInDepth s with
  | zero =>
    simp [inSlotNodeAux, leafAt?_step]
  | succ fuel =>
    simp [inSlotNodeAux, leafAt?_step]

theorem inSlotNode_internal (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    {lvl pos : Nat} (hlvl : lvl < 9) (hnot : leafAt? lvl pos = none) :
    inSlotNode H I i stepLf lvl pos =
      H (msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat pos)
          (inSlotNode H I i stepLf (lvl + 1) (2 * pos))
          (inSlotNode H I i stepLf (lvl + 1) (2 * pos + 1))) := by
  unfold inSlotNode
  have hfuel : 9 - lvl = (9 - (lvl + 1)) + 1 := by omega
  rw [hfuel]
  simp [inSlotNodeAux, hnot]

/-- Bottom-up in-slot sibling path helper from `(lvl, pos)` up to root `(0, 0)`:
`inSib[0]` is the leaf-level sibling at level `lvl`, walking up to `inSib[lvl - 1]`
at level `1` (sibling of the root's child). -/
def inSlotPathAux (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest) :
    (lvl pos : Nat) → List Digest
  | 0, _ => []
  | lvl + 1, pos =>
      inSlotNode H I i stepLf (lvl + 1) (pos ^^^ 1) ::
        inSlotPathAux H I i stepLf lvl (pos / 2)

/-- Full bottom-up in-slot authentication path (`stepInDepth s` digests) for step `s`. -/
def inSlotPath (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (s : Step) : List Digest :=
  inSlotPathAux H I i stepLf (stepInDepth s) (stepInPos s)

theorem inSlotPathAux_length (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (lvl pos : Nat) :
    (inSlotPathAux H I i stepLf lvl pos).length = lvl := by
  induction lvl generalizing pos with
  | zero => rfl
  | succ lvl ih => simp [inSlotPathAux, ih]

theorem inSlotPath_length (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (s : Step) :
    (inSlotPath H I i stepLf s).length = stepInDepth s :=
  inSlotPathAux_length H I i stepLf (stepInDepth s) (stepInPos s)

/-- Recompute the in-slot root bottom-up from `(lvl, pos, acc)` along `sibs`.
Each step moves from `(lvl + 1, pos)` to parent `(lvl, pos / 2)` using `HSin`. -/
def recomputeSlotAux (H : HashFn) (I : Address) (i : UInt64) :
    (lvl pos : Nat) → Digest → List Digest → Digest
  | _, _, acc, [] => acc
  | 0, _, acc, _ :: _ => acc
  | lvl + 1, pos, acc, sib :: sibs =>
      let parentPos := pos / 2
      let (left, right) := if pos % 2 == 0 then (acc, sib) else (sib, acc)
      let next := H (msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat parentPos) left right)
      recomputeSlotAux H I i lvl parentPos next sibs

/-- Recompute slot root `leaf_i'` from `(s, val, inSib)`. -/
def recomputeSlot (H : HashFn) (I : Address) (fv i : UInt64) (s : Step)
    (val : Digest) (inSib : List Digest) : Digest :=
  let cur := H (msgHSsl I fv i s.toUInt8 val)
  recomputeSlotAux H I i (stepInDepth s) (stepInPos s) cur inSib

/-- Slot `i` Merkle leaf commitment `leaf_i` (in-slot root at `(lvl = 0, pos = 0)`). -/
def slotLeaf (H : HashFn) (K : MasterKey) (I : Address) (fv : UInt64) (i : Nat) : Digest :=
  let i64 := UInt64.ofNat i
  inSlotNode H I i64 (stepLeaf H K I fv i64) 0 0

/-! ### Outer Depth-`d` Binary Merkle Tree (`SECURITY.md` §2.2) -/

/-- Node `v_{lvl, pos}` in the depth-`d` binary Merkle tree over `leaf`. -/
def merkleNode (H : HashFn) (I : Address) (leaf : Nat → Digest) : (lvl pos : Nat) → Digest
  | 0, pos => leaf pos
  | lvl + 1, pos =>
      H (msgHSnd I (UInt8.ofNat (lvl + 1)) (UInt64.ofNat pos)
          (merkleNode H I leaf lvl (2 * pos))
          (merkleNode H I leaf lvl (2 * pos + 1)))

/-- Depth-`d` Merkle root `v_{d, 0}`. -/
def merkleRoot (H : HashFn) (I : Address) (leaf : Nat → Digest) (d : Nat) : Digest :=
  merkleNode H I leaf d 0

/-- Authentication path helper from level `baseLvl`, node index `cur`, for `rem` levels. -/
def merklePathAux (H : HashFn) (I : Address) (leaf : Nat → Digest) :
    (baseLvl cur rem : Nat) → List Digest
  | _, _, 0 => []
  | baseLvl, cur, rem + 1 =>
      merkleNode H I leaf baseLvl (cur ^^^ 1) ::
        merklePathAux H I leaf (baseLvl + 1) (cur / 2) rem

/-- Full `d`-element Merkle authentication path for leaf `i`. -/
def merklePath (H : HashFn) (I : Address) (leaf : Nat → Digest) (d i : Nat) : List Digest :=
  merklePathAux H I leaf 0 i d

theorem merklePathAux_length (H : HashFn) (I : Address) (leaf : Nat → Digest)
    (baseLvl cur rem : Nat) :
    (merklePathAux H I leaf baseLvl cur rem).length = rem := by
  induction rem generalizing baseLvl cur with
  | zero => rfl
  | succ rem ih => simp [merklePathAux, ih]

theorem merklePath_length (H : HashFn) (I : Address) (leaf : Nat → Digest) (d i : Nat) :
    (merklePath H I leaf d i).length = d :=
  merklePathAux_length H I leaf 0 i d

/-- Recompute Merkle root bottom-up from `(acc, path)` starting at `(baseLvl, cur)`. -/
def recomputeRootAux (H : HashFn) (I : Address) :
    (baseLvl cur : Nat) → Digest → List Digest → Digest
  | _, _, acc, [] => acc
  | baseLvl, cur, acc, w :: ws =>
      let pos := cur / 2
      let (left, right) := if cur % 2 == 0 then (acc, w) else (w, acc)
      let next := H (msgHSnd I (UInt8.ofNat (baseLvl + 1)) (UInt64.ofNat pos) left right)
      recomputeRootAux H I (baseLvl + 1) pos next ws

def recomputeRoot (H : HashFn) (I : Address) (i : Nat) (leafDigest : Digest)
    (path : List Digest) : Digest :=
  recomputeRootAux H I 0 i leafDigest path

/-! ### Canonical Proof Structure and iVRF Algorithms (`SECURITY.md` §2.2) -/

/-- Canonical iVRF proof `π = (val, inSib, path)` where `inSib` has length
`s.inDepth` (bottom-up in-slot siblings) and `path` has length `d` (bottom-up
outer Merkle siblings). -/
structure Proof where
  val   : Digest
  inSib : List Digest
  path  : List Digest
  deriving DecidableEq

/-- `KeyGen(I, r_fv, r_lv)` given master seed `K`. -/
def keyGen (cfg : Params) (H : HashFn) (K : MasterKey) (I : Address)
    (r_fv r_lv : UInt64) : PubKey × MasterKey :=
  let tp := deriveTreeParams cfg r_fv r_lv
  let root := merkleRoot H I (slotLeaf H K I r_fv) tp.d
  ({ root, addr := I, r_fv, r_lv }, K)

/-- `Eval(sk, pk, idx, Q) → (y, π)`. -/
def eval (cfg : Params) (H : HashFn) (K : MasterKey) (pk : PubKey)
    (idx : Index) (Q : Seed) : Digest × Proof :=
  let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
  let i := mapLeafIndex cfg H pk idx.r idx.p
  let i64 := UInt64.ofNat i
  let val := stepSecret H K pk.addr pk.r_fv i64 idx.s
  let inSib := inSlotPath H pk.addr i64 (stepLeaf H K pk.addr pk.r_fv i64) idx.s
  let path := merklePath H pk.addr (slotLeaf H K pk.addr pk.r_fv) tp.d i
  let y := H (msgHSso val pk.addr Q idx.r idx.p idx.s.toUInt8)
  (y, { val, inSib, path })

/-- Auxiliary proposal tie-breaking hash `TieBreak` (`SECURITY.md` §2.2). -/
def tieBreak (H : HashFn) (val : Digest) (I : Address) (Q : Seed)
    (idx : Index) (iter : UInt64) : Digest :=
  H (msgHStb val I Q idx.r idx.p idx.s.toUInt8 iter)

/-- Auxiliary period-0 seed input `SeedOut` (`SECURITY.md` §2.2). -/
def seedOut (H : HashFn) (val : Digest) (I : Address) (Q : Seed) (r : UInt64) : Digest :=
  H (msgHSsd val I Q r)

/-- `VerifyOpening(pk, idx, π) → Bool`: the `Q`-independent part of `Verify`
(`SECURITY.md` §2.2 steps 1–4). This is what `verifyProposer` runs on the
slot-`(r, 0)` opening that replaces `SeedProof`. -/
def verifyOpening (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (π : Proof) : Bool :=
  if _hwf : pk.WellFormed cfg then
    if _hval : idx.ValidFor pk then
      let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
      if π.inSib.length == stepInDepth idx.s && π.path.length == tp.d then
        let i := mapLeafIndex cfg H pk idx.r idx.p
        let leaf' := recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat i) idx.s π.val π.inSib
        decide (recomputeRoot H pk.addr i leaf' π.path = pk.root)
      else false
    else false
  else false

/-- `Verify(pk, idx, Q, y, π) → Bool` (`SECURITY.md` §2.2): the opening verifies
and `y` is the `HSso` hash of the opened value. -/
def verify (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index)
    (Q : Seed) (y : Digest) (π : Proof) : Bool :=
  verifyOpening cfg H pk idx π &&
    decide (y = H (msgHSso π.val pk.addr Q idx.r idx.p idx.s.toUInt8))

theorem verify_eq_true_iff {cfg : Params} {H : HashFn} {pk : PubKey} {idx : Index}
    {Q : Seed} {y : Digest} {π : Proof} :
    verify cfg H pk idx Q y π = true ↔
      verifyOpening cfg H pk idx π = true ∧
      y = H (msgHSso π.val pk.addr Q idx.r idx.p idx.s.toUInt8) := by
  simp [verify]

/-- `KeyGen` with the validity checks of `SECURITY.md` §2.2 step 1: returns
`none` unless `1 ≤ r_lv`, `r_fv ≤ r_lv`, and `R ≤ R_max`. -/
def keyGen? (cfg : Params) (H : HashFn) (K : MasterKey) (I : Address)
    (r_fv r_lv : UInt64) : Option (PubKey × MasterKey) :=
  let out := keyGen cfg H K I r_fv r_lv
  if out.1.WellFormed cfg then some out else none

theorem keyGen?_eq_some {cfg : Params} {H : HashFn} {K : MasterKey} {I : Address}
    {r_fv r_lv : UInt64} {out : PubKey × MasterKey}
    (h : keyGen? cfg H K I r_fv r_lv = some out) :
    out = keyGen cfg H K I r_fv r_lv ∧ out.1.WellFormed cfg := by
  unfold keyGen? at h
  dsimp only at h
  split at h
  · rename_i hwf
    cases h
    exact ⟨rfl, hwf⟩
  · cases h

end HashSortition
