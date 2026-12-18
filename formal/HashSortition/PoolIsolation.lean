import HashSortition.Spec

/-!
# Lemma 2: Pool Isolation of Period-0 Seed Secrets & `Unexposed` Freshness (`SECURITY.md` §§3.3, 4.2)

Formalizes the partial-order & pool-aware `Unexposed` predicate and proves:
- **Lemma 2:** For every protocol parameter choice with `P ≥ 1`, period-0 slots
  `(r, 0, Propose)` always map into the injective main region `[0, R * P)`,
  strictly disjoint from the recovery pool `[R * P, 2^d)` and from every other
  `(r', p') ≠ (r, 0)`. Consequently, no sequence of prior rounds or recovery-pool
  collisions can ever expose a period-0 seed secret.
- **Main-region partial-order freshness:** For `p < P`, earlier ordered steps
  `s' < s*` and fast-recovery steps never expose step `s*`.
-/

namespace HashSortition

/-- Whether querying in-slot position `τQuery` exposes target position `τTarget`
on the same leaf (`SECURITY.md` §3.3). -/
def slotPosExposes (τTarget τQuery : SlotPos) : Prop :=
  match τTarget, τQuery with
  | .ord kStar _ _, .ord k _ _ => kStar ≤ k
  | .fr jStar, .fr j => j = jStar
  | _, _ => False

/-- Partial-order & pool-aware freshness predicate `Unexposed(pk, idx*, Q_eval)`
(`SECURITY.md` §3.3). -/
def Unexposed (cfg : Params) (H : HashFn) (pk : PubKey)
    (idxStar : Index) (qEval : List Index) : Prop :=
  let (iStar, τStar) := mapSlot cfg H pk idxStar
  ∀ idx ∈ qEval,
    let (i, τ) := mapSlot cfg H pk idx
    i = iStar → ¬ slotPosExposes τStar τ

private theorem uint64_eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

/-- **Lemma 2 (Part 1, `SECURITY.md` §4.2):**
Period-0 `Propose` maps to `((r - r_fv) * P, (ord, 1))`, strictly inside the
main region `[0, R * P)`. -/
theorem lemma2_period_zero_main_region
    (cfg : Params) (H : HashFn) (pk : PubKey) (r : UInt64)
    (hvalid : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat) :
    mapSlot cfg H pk ⟨r, 0, Step.propose⟩ =
      ((r.toNat - pk.r_fv.toNat) * cfg.P, SlotPos.ord 1 (by omega) (by unfold chainLen; omega)) ∧
    (r.toNat - pk.r_fv.toNat) * cfg.P < (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := by
  have h0lt : 0 < cfg.P := by have := cfg.hP; omega
  constructor
  · simp [mapSlot, mapLeafIndex, h0lt, Step.propose, stepToSlotPos]
  · have hR : (deriveTreeParams cfg pk.r_fv pk.r_lv).R = pk.r_lv.toNat - pk.r_fv.toNat + 1 := rfl
    have hlt : r.toNat - pk.r_fv.toNat < (deriveTreeParams cfg pk.r_fv pk.r_lv).R := by omega
    exact Nat.mul_lt_mul_of_pos_right hlt h0lt

/-- **Lemma 2 (Part 2, `SECURITY.md` §4.2):**
No valid index `(r', p', s')` with `r' ≠ r` or `p' ≠ 0`—whether in the main
region (`p' < P`) or in the recovery pool (`p' ≥ P`)—can ever map to the
period-0 leaf `(r - r_fv) * P`. -/
theorem lemma2_pool_isolation
    (cfg : Params) (H : HashFn) (pk : PubKey) (r : UInt64) (idx' : Index)
    (hr : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat)
    (hval' : idx'.ValidFor pk)
    (hne : idx'.r ≠ r ∨ idx'.p ≠ 0) :
    (mapSlot cfg H pk idx').1 ≠ (r.toNat - pk.r_fv.toNat) * cfg.P := by
  have hmain := (lemma2_period_zero_main_region cfg H pk r hr).2
  simp only [mapSlot, mapLeafIndex]
  split
  · rename_i hp'
    intro heq
    have hPpos : 0 < cfg.P := by have := cfg.hP; omega
    have hmod : ((idx'.r.toNat - pk.r_fv.toNat) * cfg.P + idx'.p.toNat) % cfg.P =
                ((r.toNat - pk.r_fv.toNat) * cfg.P) % cfg.P := by rw [heq]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp', Nat.mul_mod_left] at hmod
    have hp0 : idx'.p = 0 := uint64_eq_of_toNat_eq hmod
    rw [hmod, Nat.add_zero] at heq
    have hquot : idx'.r.toNat - pk.r_fv.toNat = r.toNat - pk.r_fv.toNat :=
      Nat.eq_of_mul_eq_mul_right hPpos heq
    have hrNat : idx'.r.toNat = r.toNat := by
      have := hval'.1
      omega
    have hrEq : idx'.r = r := uint64_eq_of_toNat_eq hrNat
    rcases hne with h | h
    · exact h hrEq
    · exact h hp0
  · intro heq
    omega

/-- **Lemma 2 (Consequence, `SECURITY.md` §4.2):**
If an honest participant never queries round `r`, period `0` in `qEval`, then
`Unexposed(pk, (r, 0, Propose), qEval)` holds deterministically—completely
unaffected by arbitrary prior rounds and recovery-pool overflows (`p' ≥ P`). -/
theorem lemma2_period_zero_unexposed
    (cfg : Params) (H : HashFn) (pk : PubKey) (r : UInt64) (qEval : List Index)
    (hr : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat)
    (hqValid : ∀ idx' ∈ qEval, idx'.ValidFor pk)
    (hqNoR0 : ∀ idx' ∈ qEval, idx'.r ≠ r ∨ idx'.p ≠ 0) :
    Unexposed cfg H pk ⟨r, 0, Step.propose⟩ qEval := by
  unfold Unexposed
  have hpart1 := (lemma2_period_zero_main_region cfg H pk r hr).1
  rw [hpart1]
  intro idx' hmem heq
  have hne := lemma2_pool_isolation cfg H pk r idx' hr (hqValid idx' hmem) (hqNoR0 idx' hmem)
  exact absurd heq hne

/-- Injectivity of `mapLeafIndex` on the main region (`p < P`), and disjointness
from the pool region (`p ≥ P`). -/
theorem main_region_injective_and_pool_disjoint
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx₁ idx₂ : Index)
    (hv₁ : idx₁.ValidFor pk) (hv₂ : idx₂.ValidFor pk)
    (hp₁ : idx₁.p.toNat < cfg.P)
    (heq : (mapSlot cfg H pk idx₁).1 = (mapSlot cfg H pk idx₂).1) :
    idx₁.r = idx₂.r ∧ idx₁.p = idx₂.p := by
  simp only [mapSlot, mapLeafIndex, hp₁, ↓reduceIte] at heq
  split at heq
  · rename_i hp₂
    have hPpos : 0 < cfg.P := by have := cfg.hP; omega
    have hmod : ((idx₁.r.toNat - pk.r_fv.toNat) * cfg.P + idx₁.p.toNat) % cfg.P =
                ((idx₂.r.toNat - pk.r_fv.toNat) * cfg.P + idx₂.p.toNat) % cfg.P := by
      rw [heq]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₂] at hmod
    have hpEq : idx₁.p = idx₂.p := uint64_eq_of_toNat_eq hmod
    have hmul : (idx₁.r.toNat - pk.r_fv.toNat) * cfg.P =
                (idx₂.r.toNat - pk.r_fv.toNat) * cfg.P := by omega
    have hsub : idx₁.r.toNat - pk.r_fv.toNat = idx₂.r.toNat - pk.r_fv.toNat :=
      Nat.eq_of_mul_eq_mul_right hPpos hmul
    have hrNat : idx₁.r.toNat = idx₂.r.toNat := by
      have := hv₁.1; have := hv₂.1; omega
    have hrEq : idx₁.r = idx₂.r := uint64_eq_of_toNat_eq hrNat
    exact ⟨hrEq, hpEq⟩
  · have hR : (deriveTreeParams cfg pk.r_fv pk.r_lv).R = pk.r_lv.toNat - pk.r_fv.toNat + 1 := rfl
    have hsub : idx₁.r.toNat - pk.r_fv.toNat + 1 ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).R := by
      have := hv₁.2; omega
    have hlt : (idx₁.r.toNat - pk.r_fv.toNat) * cfg.P + idx₁.p.toNat <
        (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := by
      calc (idx₁.r.toNat - pk.r_fv.toNat) * cfg.P + idx₁.p.toNat
          < (idx₁.r.toNat - pk.r_fv.toNat) * cfg.P + cfg.P := Nat.add_lt_add_left hp₁ _
        _ = (idx₁.r.toNat - pk.r_fv.toNat + 1) * cfg.P := by rw [Nat.succ_mul]
        _ ≤ (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := Nat.mul_le_mul_right cfg.P hsub
    omega

/-- **Main-Region Partial-Order Freshness (`SECURITY.md` §4.1):**
On any main-region period `(r, p)` (`p < P`), an ordered step `sStar` remains
`Unexposed` as long as every query in `qEval` for the same `(r, p)` is either
a fast-recovery step or a strictly lower ordered step `s < sStar`. -/
theorem main_region_partial_order_freshness
    (cfg : Params) (H : HashFn) (pk : PubKey)
    (r p : UInt64) (sStar : Fin 39) (qEval : List Index)
    (hvalid : (⟨r, p, .ord sStar⟩ : Index).ValidFor pk)
    (hp : p.toNat < cfg.P)
    (hqValid : ∀ idx' ∈ qEval, idx'.ValidFor pk)
    (hqOrder : ∀ idx' ∈ qEval, idx'.r = r → idx'.p = p →
      match idx'.s with
      | .ord s => s.val < sStar.val
      | .fr _ => True) :
    Unexposed cfg H pk ⟨r, p, .ord sStar⟩ qEval := by
  unfold Unexposed
  intro idx' hmem heq
  have ⟨hr, hpEq⟩ := main_region_injective_and_pool_disjoint cfg H pk
    ⟨r, p, .ord sStar⟩ idx' hvalid (hqValid idx' hmem) hp heq.symm
  have hord := hqOrder idx' hmem hr.symm hpEq.symm
  cases hs : idx'.s with
  | ord s =>
    simp only [hs] at hord
    simp [stepToSlotPos, slotPosExposes]
    omega
  | fr j =>
    simp [stepToSlotPos, slotPosExposes]

/-- **Main-Region Fast-Recovery Freshness:** on any main-region period `(r, p)`
(`p < P`), a fast-recovery step `jStar` remains `Unexposed` as long as no query
for the same `(r, p)` is that same fast-recovery step. Ordered steps and the
other two fast-recovery steps never expose it. -/
theorem main_region_fr_freshness
    (cfg : Params) (H : HashFn) (pk : PubKey)
    (r p : UInt64) (jStar : FRStep) (qEval : List Index)
    (hvalid : (⟨r, p, .fr jStar⟩ : Index).ValidFor pk)
    (hp : p.toNat < cfg.P)
    (hqValid : ∀ idx' ∈ qEval, idx'.ValidFor pk)
    (hqFr : ∀ idx' ∈ qEval, idx'.r = r → idx'.p = p → idx'.s ≠ .fr jStar) :
    Unexposed cfg H pk ⟨r, p, .fr jStar⟩ qEval := by
  unfold Unexposed
  intro idx' hmem heq
  have ⟨hr, hpEq⟩ := main_region_injective_and_pool_disjoint cfg H pk
    ⟨r, p, .fr jStar⟩ idx' hvalid (hqValid idx' hmem) hp heq.symm
  have hs := hqFr idx' hmem hr.symm hpEq.symm
  cases hstep : idx'.s with
  | ord s => simp [stepToSlotPos, slotPosExposes]
  | fr j =>
    simp only [stepToSlotPos, slotPosExposes]
    intro hj
    exact hs (by rw [hstep, hj])

/-- **Freshness without a leaf collision (covers the pool region):** for any
target index, main or pool, if no query maps to the target's leaf then the
target is `Unexposed`. In the pool region (`p ≥ P`) this is the only route to
freshness: whether two recovery periods share a leaf depends on `H("HSpl" ‖ …)`
and is a probabilistic statement outside this development (`SECURITY.md` §4.1). -/
theorem unexposed_of_no_leaf_collision
    (cfg : Params) (H : HashFn) (pk : PubKey) (idxStar : Index) (qEval : List Index)
    (hno : ∀ idx' ∈ qEval, (mapSlot cfg H pk idx').1 ≠ (mapSlot cfg H pk idxStar).1) :
    Unexposed cfg H pk idxStar qEval := by
  unfold Unexposed
  intro idx' hmem heq
  exact absurd heq (hno idx' hmem)

end HashSortition
