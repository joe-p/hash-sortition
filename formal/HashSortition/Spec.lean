import HashSortition.Domain

/-!
# Hash-Based Sortition iVRF Specification (`SECURITY.md` §§1–2)

Formalizes the public parameters, tree sizing `(R, M_base, d, M)`, valid step
set `S`, deterministic slot mapping `Map`, `KeyGen`, `Eval`, `TieBreak`,
`SeedOut`, and canonical `Verify` parameterized over an arbitrary hash function
`H : Bytes → Digest`.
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
    have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := by
      have := Nat.lt_log2_self (n := n - 1)
      -- Wait: use Nat.log2_lt directly:
      exact (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
    omega

/-- Protocol constants `(P, k, M_min, R_max)` (`SECURITY.md` §1.1). -/
structure Params where
  P     : Nat
  k     : Nat
  M_min : Nat
  R_max : Nat
  hP    : 1 ≤ P
  hk    : 1 ≤ k
  hMmin : 1 ≤ M_min
  hRmax : 1 ≤ R_max
  hdMax : ceilLog2 (R_max * P + max M_min (R_max * P / k)) ≤ 64

/-- Recommended Balanced protocol constants (`SPEC.md` §1, `SECURITY.md` §1.1). -/
def recommendedParams : Params where
  P     := 2
  k     := 6
  M_min := 2 ^ 18
  R_max := 2 ^ 24
  hP    := by omega
  hk    := by omega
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
  let M_base := max cfg.M_min (R * cfg.P / cfg.k)
  let d := ceilLog2 (R * cfg.P + M_base)
  let M := 2 ^ d - R * cfg.P
  { R, M_base, d, M }

theorem deriveTreeParams_M_ge_M_base (cfg : Params) (r_fv r_lv : UInt64) :
    (deriveTreeParams cfg r_fv r_lv).M_base ≤ (deriveTreeParams cfg r_fv r_lv).M := by
  simp only [deriveTreeParams]
  have h := le_two_pow_ceilLog2 ((r_lv.toNat - r_fv.toNat + 1) * cfg.P +
    max cfg.M_min ((r_lv.toNat - r_fv.toNat + 1) * cfg.P / cfg.k))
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
    max cfg.M_min ((r_lv.toNat - r_fv.toNat + 1) * cfg.P / cfg.k))
  omega

/-- Concrete parameter table sanity checks matching `SPEC.md` §5. -/
theorem recommended_R_1 :
    (deriveTreeParams recommendedParams 0 0).d = 19 ∧
    (deriveTreeParams recommendedParams 0 0).M = 524286 := by decide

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

/-! ### In-Slot Hash Chain and Fast-Recovery Commitment (`SECURITY.md` §2.2) -/

/-- Single hash-chain step `c_k = H("HSch" || I || enc64(i) || enc8(k) || c_{k+1})`. -/
def chainStep (H : HashFn) (I : Address) (i : UInt64) (k : Nat) (cNext : Digest) : Digest :=
  H (msgHSch I i (UInt8.ofNat k) cNext)

/-- Iteratively hash `steps` times down the chain starting at index `curIdx`:
`chainIter curIdx c steps` hashes indices `curIdx - 1, curIdx - 2, ..., curIdx - steps`. -/
def chainIter (H : HashFn) (I : Address) (i : UInt64) : (curIdx : Nat) → Digest → (steps : Nat) → Digest
  | _, c, 0 => c
  | curIdx, c, steps + 1 =>
      chainIter H I i (curIdx - 1) (chainStep H I i (curIdx - 1) c) steps

theorem chainIter_add (H : HashFn) (I : Address) (i : UInt64)
    (curIdx : Nat) (c : Digest) (a b : Nat) :
    chainIter H I i (curIdx - a) (chainIter H I i curIdx c a) b =
      chainIter H I i curIdx c (a + b) := by
  induction a generalizing curIdx c with
  | zero => simp [chainIter]
  | succ a ih =>
    have hsub : curIdx - (a + 1) = curIdx - 1 - a := by omega
    rw [Nat.succ_add, chainIter, chainIter, hsub]
    exact ih (curIdx - 1) (chainStep H I i (curIdx - 1) c)

/-- Slot `i` chain top `c_{i, N} = H("HScp" || K || I || enc64(i))`. -/
def chainTop (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) : Digest :=
  H (msgHScp K I i)

/-- Slot `i` ordered value `c_{i, k}` for `k ≤ N`. -/
def chainVal (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) (k : Nat) : Digest :=
  chainIter H I i chainLen (chainTop H K I i) (chainLen - k)

/-- Slot `i` chain commitment `c_{i, 0}`. -/
def chainRoot (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) : Digest :=
  chainVal H K I i 0

/-- Slot `i` fast-recovery secret `fr_i[j] = H("HSfp" || K || I || enc64(i) || enc8(j))`. -/
def frSecret (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) (j : FRStep) : Digest :=
  H (msgHSfp K I i j.toUInt8)

/-- Slot `i` fast-recovery leaf hash `fl_i[j]`. -/
def frLeaf (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) (j : FRStep) : Digest :=
  H (msgHSfl I i j.toUInt8 (frSecret H K I i j))

/-- Slot `i` fast-recovery internal node `f1_i`. -/
def frInternal (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) : Digest :=
  H (msgHSf1 I i (frLeaf H K I i .redo) (frLeaf H K I i .down))

/-- Slot `i` fast-recovery root `fr_root_i`. -/
def frRoot (H : HashFn) (K : MasterKey) (I : Address) (i : UInt64) : Digest :=
  H (msgHSf2 I i (frLeaf H K I i .late) (frInternal H K I i))

/-- Slot `i` Merkle leaf commitment `leaf_i`. -/
def slotLeaf (H : HashFn) (K : MasterKey) (I : Address) (i : Nat) : Digest :=
  let i64 := UInt64.ofNat i
  H (msgHSsl I i64 (chainRoot H K I i64) (frRoot H K I i64))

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
  let root := merkleRoot H I (slotLeaf H K I) tp.d
  ({ root, addr := I, r_fv, r_lv }, K)

/-- `Eval(sk, pk, idx, Q) → (y, π)`. -/
def eval (cfg : Params) (H : HashFn) (K : MasterKey) (pk : PubKey)
    (idx : Index) (Q : Seed) : Digest × Proof :=
  let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
  let (i, τ) := mapSlot cfg H pk idx
  let i64 := UInt64.ofNat i
  let (val, sib) :=
    match τ with
    | .ord k _ _ => (chainVal H K pk.addr i64 k, InSlotSib.ord (frRoot H K pk.addr i64))
    | .fr .late  => (frSecret H K pk.addr i64 .late,
                     InSlotSib.late (frInternal H K pk.addr i64) (chainRoot H K pk.addr i64))
    | .fr .redo  => (frSecret H K pk.addr i64 .redo,
                     InSlotSib.redo (frLeaf H K pk.addr i64 .down)
                                    (frLeaf H K pk.addr i64 .late)
                                    (chainRoot H K pk.addr i64))
    | .fr .down  => (frSecret H K pk.addr i64 .down,
                     InSlotSib.down (frLeaf H K pk.addr i64 .redo)
                                    (frLeaf H K pk.addr i64 .late)
                                    (chainRoot H K pk.addr i64))
  let path := merklePath H pk.addr (slotLeaf H K pk.addr) tp.d i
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
def recomputeLeaf (H : HashFn) (I : Address) (i : Nat) (τ : SlotPos)
    (val : Digest) (sib : InSlotSib) : Option Digest :=
  let i64 := UInt64.ofNat i
  match τ, sib with
  | .ord k _ _, .ord frR =>
      let c0 := chainIter H I i64 k val k
      some (H (msgHSsl I i64 c0 frR))
  | .fr .late, .late f1 c0 =>
      let fl := H (msgHSfl I i64 FRStep.late.toUInt8 val)
      let f2 := H (msgHSf2 I i64 fl f1)
      some (H (msgHSsl I i64 c0 f2))
  | .fr .redo, .redo flDown flLate c0 =>
      let fl := H (msgHSfl I i64 FRStep.redo.toUInt8 val)
      let f1 := H (msgHSf1 I i64 fl flDown)
      let f2 := H (msgHSf2 I i64 flLate f1)
      some (H (msgHSsl I i64 c0 f2))
  | .fr .down, .down flRedo flLate c0 =>
      let fl := H (msgHSfl I i64 FRStep.down.toUInt8 val)
      let f1 := H (msgHSf1 I i64 flRedo fl)
      let f2 := H (msgHSf2 I i64 flLate f1)
      some (H (msgHSsl I i64 c0 f2))
  | _, _ => none

/-- `Verify(pk, idx, Q, y, π) → Bool` (`SECURITY.md` §2.2). -/
def verify (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index)
    (Q : Seed) (y : Digest) (π : Proof) : Bool :=
  if _hwf : pk.WellFormed cfg then
    if _hval : idx.ValidFor pk then
      let tp := deriveTreeParams cfg pk.r_fv pk.r_lv
      if π.path.length == tp.d then
        let (i, τ) := mapSlot cfg H pk idx
        match recomputeLeaf H pk.addr i τ π.val π.sib with
        | none => false
        | some leaf' =>
            let root' := recomputeRoot H pk.addr i leaf' π.path
            decide (root' = pk.root) &&
            decide (y = H (msgHSso π.val pk.addr Q idx.r idx.p idx.s.toUInt8))
      else false
    else false
  else false

end HashSortition
