import HashSortition.Spec

/-!
# Lemma 2: Pool Isolation of Period-0 Seed Secrets & `Unexposed` Freshness (`SECURITY.md` §§3.3, 4.2)

Formalizes the exact `(i, s)` `Unexposed` predicate (zero cross-step leakage
from the unbalanced 42-leaf in-slot tree) and proves:
- **Lemma 2:** For every protocol parameter choice with `P ≥ 1`, period-0 slots
  `(r, 0)` always map into the injective main region `[0, R * P)`, strictly
  disjoint from the recovery pool `[R * P, 2^d)` and from every other
  `(r', p') ≠ (r, 0)`. Because every step in a slot has an independent leaf
  secret, no sequence of prior rounds, recovery-pool overflows, or even other
  steps in the same `(r, 0)` period can ever expose `(r, 0, Propose)`.
- **Main-region full freshness:** For any valid main-region index
  `idx* = (r, p, s)` (`p < P`), every distinct valid query `idx' ≠ idx*`
  (including other steps on the same `(r, p)`!) leaves `idx*` `Unexposed`.
- **Cross-step pool freshness:** Even on a recovery-pool leaf collision,
  distinct steps `s' ≠ s*` never expose each other.
-/

namespace HashSortition

/-- Exact `(i, s)` freshness predicate `Unexposed(pk, idx*, qEval)`
(`SECURITY.md` §3.3). With the unbalanced 42-leaf in-slot tree (zero cross-step
leakage), a query `idx'` exposes `idx*` if and only if it maps to the same
Merkle leaf `i` AND the exact same step `s`. -/
def Unexposed (cfg : Params) (H : HashFn) (pk : PubKey)
    (idxStar : Index) (qEval : List Index) : Prop :=
  ∀ idx' ∈ qEval,
    mapLeafIndex cfg H pk idx'.r idx'.p = mapLeafIndex cfg H pk idxStar.r idxStar.p →
    idx'.s ≠ idxStar.s

private theorem uint64_eq_of_toNat_eq {x y : UInt64} (h : x.toNat = y.toNat) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

/-- **Lemma 2 (Part 1, `SECURITY.md` §4.2):**
Period-0 `(r, 0)` maps to `(r - r_fv) * P`, strictly inside the main region
`[0, R * P)`. -/
theorem lemma2_period_zero_main_region
    (cfg : Params) (H : HashFn) (pk : PubKey) (r : UInt64)
    (hvalid : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat) :
    mapLeafIndex cfg H pk r 0 = (r.toNat - pk.r_fv.toNat) * cfg.P ∧
    (r.toNat - pk.r_fv.toNat) * cfg.P < (deriveTreeParams cfg pk.r_fv pk.r_lv).R * cfg.P := by
  have h0lt : 0 < cfg.P := by have := cfg.hP; omega
  constructor
  · simp [mapLeafIndex, h0lt]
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
    mapLeafIndex cfg H pk idx'.r idx'.p ≠ (r.toNat - pk.r_fv.toNat) * cfg.P := by
  have hmain := (lemma2_period_zero_main_region cfg H pk r hr).2
  simp only [mapLeafIndex]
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

/-- Injectivity of `mapLeafIndex` on the main region (`p < P`), and disjointness
from the pool region (`p ≥ P`). -/
theorem main_region_injective_and_pool_disjoint
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx₁ idx₂ : Index)
    (hv₁ : idx₁.ValidFor pk) (hv₂ : idx₂.ValidFor pk)
    (hp₁ : idx₁.p.toNat < cfg.P)
    (heq : mapLeafIndex cfg H pk idx₁.r idx₁.p = mapLeafIndex cfg H pk idx₂.r idx₂.p) :
    idx₁.r = idx₂.r ∧ idx₁.p = idx₂.p := by
  simp only [mapLeafIndex, hp₁, ↓reduceIte] at heq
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

/-- **Main-Region Full Freshness (`SECURITY.md` §4.1):**
On any main-region period `(r, p)` (`p < P`), every distinct valid index
`idx' ≠ idx*`—including other steps on the same `(r, p)` (such as period-0
`Soft`, `Cert`, `Next`, `Late`, `Redo`, `Down` vs. `Propose`) and arbitrary
recovery-pool overflows—never exposes `idx*`. -/
theorem main_region_full_freshness
    (cfg : Params) (H : HashFn) (pk : PubKey)
    (idxStar : Index) (qEval : List Index)
    (hvalid : idxStar.ValidFor pk)
    (hp : idxStar.p.toNat < cfg.P)
    (hqValid : ∀ idx' ∈ qEval, idx'.ValidFor pk)
    (hqDistinct : ∀ idx' ∈ qEval, idx' ≠ idxStar) :
    Unexposed cfg H pk idxStar qEval := by
  intro idx' hmem heq
  have ⟨hr, hpEq⟩ := main_region_injective_and_pool_disjoint cfg H pk
    idxStar idx' hvalid (hqValid idx' hmem) hp heq.symm
  intro hs
  apply hqDistinct idx' hmem
  cases idx'; cases idxStar
  simp only [Index.mk.injEq] at *
  exact ⟨hr.symm, hpEq.symm, hs⟩

/-- **Lemma 2 (Consequence, `SECURITY.md` §4.2):**
If an honest participant has not queried `(r, 0, Propose)` itself in `qEval`,
then `Unexposed(pk, (r, 0, Propose), qEval)` holds deterministically—completely
unaffected by prior rounds, recovery-pool overflows (`p' ≥ P`), or even other
steps (`Soft`, `Cert`, `Next`, `Late`, `Redo`, `Down`) in the same period `(r, 0)`. -/
theorem lemma2_period_zero_unexposed
    (cfg : Params) (H : HashFn) (pk : PubKey) (r : UInt64) (qEval : List Index)
    (hr : pk.r_fv.toNat ≤ r.toNat ∧ r.toNat ≤ pk.r_lv.toNat)
    (hqValid : ∀ idx' ∈ qEval, idx'.ValidFor pk)
    (hqNoPropose : ∀ idx' ∈ qEval, idx' ≠ ⟨r, 0, Step.propose⟩) :
    Unexposed cfg H pk ⟨r, 0, Step.propose⟩ qEval := by
  have h0lt : (0 : UInt64).toNat < cfg.P := by have := cfg.hP; simp; omega
  exact main_region_full_freshness cfg H pk ⟨r, 0, Step.propose⟩ qEval hr h0lt hqValid hqNoPropose

/-- **Cross-Step Pool Freshness (`SECURITY.md` §4.1):**
Even when two recovery-pool queries collide on the same Merkle leaf `i`,
distinct steps `s' ≠ s*` never expose each other. -/
theorem cross_step_pool_freshness
    (cfg : Params) (H : HashFn) (pk : PubKey)
    (idxStar : Index) (qEval : List Index)
    (hdiffStep : ∀ idx' ∈ qEval, idx'.s ≠ idxStar.s) :
    Unexposed cfg H pk idxStar qEval := by
  intro idx' hmem _
  exact hdiffStep idx' hmem

/-- **Freshness without a leaf collision (covers the pool region):** for any
target index, main or pool, if no query maps to the target's leaf then the
target is `Unexposed`. -/
theorem unexposed_of_no_leaf_collision
    (cfg : Params) (H : HashFn) (pk : PubKey) (idxStar : Index) (qEval : List Index)
    (hno : ∀ idx' ∈ qEval,
      mapLeafIndex cfg H pk idx'.r idx'.p ≠ mapLeafIndex cfg H pk idxStar.r idxStar.p) :
    Unexposed cfg H pk idxStar qEval := by
  intro idx' hmem heq
  exact absurd heq (hno idx' hmem)

end HashSortition
