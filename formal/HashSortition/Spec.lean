import HashSortition.Domain

/-!
# Hash-Based Sortition iVRF Specification (`SECURITY.md` §§1–2)

Formalizes the public parameters, tree sizing `(R, M_base, d, M)`, valid step
set `S`, deterministic slot mapping `Map`, `KeyGen`, `Eval`, `TieBreak`,
`SeedOut`, `VerifyOpening`, and `Verify`, parameterized over an arbitrary hash
function `H : Bytes → Digest`.

Trusted boundary: `Step`, `InSlotSib`, and `Proof` are typed structures. The
step set (bytes `39..252` are not representable), the in-slot sibling shape,
and 32-byte field widths are enforced by the types, so the theorems are about
structured proofs; the byte-level wire parser of `SPEC.md` §4.5 is not modelled.
-/

namespace HashSortition

/-- Arbitrary cryptographic hash function `H : {0,1}* → {0,1}^256`. -/
abbrev HashFn := Bytes → Digest

/-- Ordered chain length `N = 39` (`Propose`, `Soft`, `Cert`, `Next_0..Next_35`). -/
def chainLen : Nat := 39

/-- Fast-recovery steps `F = {Late (253), Redo (254), Down (255)}`. -/
inductive FRStep where
  | late
  | redo
  | down
  deriving DecidableEq, Repr

def FRStep.toUInt8 : FRStep → UInt8
  | .late => 253
  | .redo => 254
  | .down => 255

/-- Valid protocol step set `S = {0..38} ∪ {253, 254, 255}`. -/
inductive Step where
  | ord (s : Fin 39)
  | fr  (j : FRStep)
  deriving DecidableEq, Repr

def Step.propose : Step := .ord ⟨0, by omega⟩
def Step.soft    : Step := .ord ⟨1, by omega⟩
def Step.cert    : Step := .ord ⟨2, by omega⟩

def Step.toUInt8 : Step → UInt8
  | .ord s => UInt8.ofNat s.val
  | .fr  j => j.toUInt8

/-- In-slot position `τ`. -/
inductive SlotPos where
  | ord (k : Nat) (hk1 : 1 ≤ k) (hkN : k ≤ chainLen)
  | fr  (j : FRStep)
  deriving DecidableEq, Repr

/-- The one-byte step encoding is injective: distinct steps hash distinct bytes. -/
theorem Step.toUInt8_injective {s t : Step} (h : s.toUInt8 = t.toUInt8) : s = t := by
  have hn := congrArg UInt8.toNat h
  cases s with
  | ord a =>
    cases t with
    | ord b =>
      simp only [Step.toUInt8, UInt8.toNat_ofNat'] at hn
      have ha := a.isLt; have hb := b.isLt
      have : a.val = b.val := by omega
      rw [Fin.ext this]
    | fr j =>
      have ha := a.isLt
      cases j <;> simp only [Step.toUInt8, FRStep.toUInt8, UInt8.toNat_ofNat'] at hn <;>
        (exfalso; revert hn; decide +revert)
  | fr i =>
    cases t with
    | ord b =>
      have hb := b.isLt
      cases i <;> simp only [Step.toUInt8, FRStep.toUInt8, UInt8.toNat_ofNat'] at hn <;>
        (exfalso; revert hn; decide +revert)
    | fr j => cases i <;> cases j <;> first | rfl | (exfalso; revert hn; decide)

def stepToSlotPos : Step → SlotPos
  | .ord s => .ord (s.val + 1) (by omega) (by unfold chainLen; omega)
  | .fr  j => .fr j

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

/-- Deterministic leaf-index mapping `Map(pk, idx).1` (`SECURITY.md` §2.1). -/
def mapLeafIndex (cfg : Params) (H : HashFn) (pk : PubKey) (r p : UInt64) : Nat :=
  let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
  if p.toNat < cfg.P then
    (r.toNat - pk.r_fv.toNat) * cfg.P + p.toNat
  else
    tp.R * cfg.P + (uint256 (H (msgHSpl pk.addr r p)) % tp.M)

/-- Deterministic slot mapping `Map(pk, idx) → (i, τ)` (`SECURITY.md` §2.1). -/
def mapSlot (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) : Nat × SlotPos :=
  (mapLeafIndex cfg H pk idx.r idx.p, stepToSlotPos idx.s)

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
  · have hmod := Nat.mod_lt (uint256 (H (msgHSpl pk.addr r p))) hMpos
    omega

/-! ### Lossless integer encodings

For a well-formed key, `d ≤ 64`, so the leaf index, every ancestor position,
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

/-- Every tree level `1..d` encodes losslessly in one byte. -/
theorem level_toUInt8_faithful (cfg : Params) (pk : PubKey) (hwf : pk.WellFormed cfg)
    {lvl : Nat} (hlvl : lvl ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).d) :
    (UInt8.ofNat lvl).toNat = lvl := by
  have hd := deriveTreeParams_d_le_64 cfg pk.r_fv pk.r_lv hwf.2.2
  rw [UInt8.toNat_ofNat']
  omega

/-- Every chain position `0..N` encodes losslessly in one byte. -/
theorem chainPos_toUInt8_faithful {k : Nat} (hk : k ≤ chainLen) :
    (UInt8.ofNat k).toNat = k := by
  unfold chainLen at hk
  rw [UInt8.toNat_ofNat']
  omega

/-! ### In-Slot Hash Chain and Fast-Recovery Commitment (`SECURITY.md` §2.2) -/

/-- Single hash-chain step `c_k = H("HSch" || I || enc64(r_fv) || enc64(i) || enc8(k) || c_{k+1})`. -/
def chainStep (H : HashFn) (I : Address) (fv i : UInt64) (k : Nat) (cNext : Digest) : Digest :=
  H (msgHSch I fv i (UInt8.ofNat k) cNext)

/-- Iteratively hash `steps` times down the chain starting at index `curIdx`:
`chainIter curIdx c steps` hashes indices `curIdx - 1, curIdx - 2, ..., curIdx - steps`. -/
def chainIter (H : HashFn) (I : Address) (fv i : UInt64) : (curIdx : Nat) → Digest → (steps : Nat) → Digest
  | _, c, 0 => c
  | curIdx, c, steps + 1 =>
      chainIter H I fv i (curIdx - 1) (chainStep H I fv i (curIdx - 1) c) steps

theorem chainIter_add (H : HashFn) (I : Address) (fv i : UInt64)
    (curIdx : Nat) (c : Digest) (a b : Nat) :
    chainIter H I fv i (curIdx - a) (chainIter H I fv i curIdx c a) b =
      chainIter H I fv i curIdx c (a + b) := by
  induction a generalizing curIdx c with
  | zero => simp [chainIter]
  | succ a ih =>
    have hsub : curIdx - (a + 1) = curIdx - 1 - a := by omega
    rw [Nat.succ_add, chainIter, chainIter, hsub]
    exact ih (curIdx - 1) (chainStep H I fv i (curIdx - 1) c)

/-- Slot `i` chain top `c_{i, N} = H("HScp" || K || I || enc64(r_fv) || enc64(i))`. -/
def chainTop (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) : Digest :=
  H (msgHScp K I fv i)

/-- Slot `i` ordered value `c_{i, k}` for `k ≤ N`. -/
def chainVal (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) (k : Nat) : Digest :=
  chainIter H I fv i chainLen (chainTop H K I fv i) (chainLen - k)

/-- Slot `i` chain commitment `c_{i, 0}`. -/
def chainRoot (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) : Digest :=
  chainVal H K I fv i 0

/-- Slot `i` fast-recovery secret `fr_i[j] = H("HSfp" || K || I || enc64(r_fv) || enc64(i) || enc8(j))`. -/
def frSecret (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) (j : FRStep) : Digest :=
  H (msgHSfp K I fv i j.toUInt8)

/-- Slot `i` fast-recovery leaf hash `fl_i[j]`. -/
def frLeaf (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) (j : FRStep) : Digest :=
  H (msgHSfl I fv i j.toUInt8 (frSecret H K I fv i j))

/-- Slot `i` fast-recovery internal node `f1_i`. -/
def frInternal (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) : Digest :=
  H (msgHSf1 I i (frLeaf H K I fv i .redo) (frLeaf H K I fv i .down))

/-- Slot `i` fast-recovery root `fr_root_i`. -/
def frRoot (H : HashFn) (K : MasterKey) (I : Address) (fv i : UInt64) : Digest :=
  H (msgHSf2 I i (frLeaf H K I fv i .late) (frInternal H K I fv i))

/-- Slot `i` Merkle leaf commitment `leaf_i`. -/
def slotLeaf (H : HashFn) (K : MasterKey) (I : Address) (fv : UInt64) (i : Nat) : Digest :=
  let i64 := UInt64.ofNat i
  H (msgHSsl I i64 (chainRoot H K I fv i64) (frRoot H K I fv i64))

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

/-- Canonical in-slot sibling data matching `τ`. -/
inductive InSlotSib where
  | ord  (frRoot : Digest)
  | late (f1 c0 : Digest)
  | redo (flDown flLate c0 : Digest)
  | down (flRedo flLate c0 : Digest)
  deriving DecidableEq

/-- Canonical iVRF proof `π = (val, sib_in, path_i)`. -/
structure Proof where
  val  : Digest
  sib  : InSlotSib
  path : List Digest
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
  let (i, τ) := mapSlot cfg H pk idx
  let i64 := UInt64.ofNat i
  let (val, sib) :=
    match τ with
    | .ord k _ _ => (chainVal H K pk.addr pk.r_fv i64 k, InSlotSib.ord (frRoot H K pk.addr pk.r_fv i64))
    | .fr .late  => (frSecret H K pk.addr pk.r_fv i64 .late,
                     InSlotSib.late (frInternal H K pk.addr pk.r_fv i64) (chainRoot H K pk.addr pk.r_fv i64))
    | .fr .redo  => (frSecret H K pk.addr pk.r_fv i64 .redo,
                     InSlotSib.redo (frLeaf H K pk.addr pk.r_fv i64 .down)
                                    (frLeaf H K pk.addr pk.r_fv i64 .late)
                                    (chainRoot H K pk.addr pk.r_fv i64))
    | .fr .down  => (frSecret H K pk.addr pk.r_fv i64 .down,
                     InSlotSib.down (frLeaf H K pk.addr pk.r_fv i64 .redo)
                                    (frLeaf H K pk.addr pk.r_fv i64 .late)
                                    (chainRoot H K pk.addr pk.r_fv i64))
  let path := merklePath H pk.addr (slotLeaf H K pk.addr pk.r_fv) tp.d i
  let y := H (msgHSso val pk.addr Q idx.r idx.p idx.s.toUInt8)
  (y, { val, sib, path })

/-- Auxiliary proposal tie-breaking hash `TieBreak` (`SECURITY.md` §2.2). -/
def tieBreak (H : HashFn) (val : Digest) (I : Address) (Q : Seed)
    (idx : Index) (iter : UInt64) : Digest :=
  H (msgHStb val I Q idx.r idx.p idx.s.toUInt8 iter)

/-- Auxiliary period-0 seed input `SeedOut` (`SECURITY.md` §2.2). -/
def seedOut (H : HashFn) (val : Digest) (I : Address) (Q : Seed) (r : UInt64) : Digest :=
  H (msgHSsd val I Q r)

/-- Recompute `leaf_i'` from `(val, sib_in)` if `sib_in` matches `τ` canonically. -/
def recomputeLeaf (H : HashFn) (I : Address) (fv : UInt64) (i : Nat) (τ : SlotPos)
    (val : Digest) (sib : InSlotSib) : Option Digest :=
  let i64 := UInt64.ofNat i
  match τ, sib with
  | .ord k _ _, .ord frR =>
      let c0 := chainIter H I fv i64 k val k
      some (H (msgHSsl I i64 c0 frR))
  | .fr .late, .late f1 c0 =>
      let fl := H (msgHSfl I fv i64 FRStep.late.toUInt8 val)
      let f2 := H (msgHSf2 I i64 fl f1)
      some (H (msgHSsl I i64 c0 f2))
  | .fr .redo, .redo flDown flLate c0 =>
      let fl := H (msgHSfl I fv i64 FRStep.redo.toUInt8 val)
      let f1 := H (msgHSf1 I i64 fl flDown)
      let f2 := H (msgHSf2 I i64 flLate f1)
      some (H (msgHSsl I i64 c0 f2))
  | .fr .down, .down flRedo flLate c0 =>
      let fl := H (msgHSfl I fv i64 FRStep.down.toUInt8 val)
      let f1 := H (msgHSf1 I i64 flRedo fl)
      let f2 := H (msgHSf2 I i64 flLate f1)
      some (H (msgHSsl I i64 c0 f2))
  | _, _ => none

/-- `VerifyOpening(pk, idx, π) → Bool`: the `Q`-independent part of `Verify`
(`SECURITY.md` §2.2 steps 1–4). This is what `verifyProposer` runs on the
slot-`(r, 0)` opening that replaces `SeedProof`. -/
def verifyOpening (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (π : Proof) : Bool :=
  if _hwf : pk.WellFormed cfg then
    if _hval : idx.ValidFor pk then
      let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
      if π.path.length == tp.d then
        let (i, τ) := mapSlot cfg H pk idx
        match recomputeLeaf H pk.addr pk.r_fv i τ π.val π.sib with
        | none => false
        | some leaf' => decide (recomputeRoot H pk.addr i leaf' π.path = pk.root)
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
