import HashSortition.Spec

/-!
# Theorem 1 & Corollary 1: Malicious-Key Uniqueness from Collision Resistance (`SECURITY.md` §3.2)

Constructs explicit deterministic collision extractors showing that:
- **Theorem 1:** Any two accepting outputs `y₁ ≠ y₂` for the same `(pk, idx, Q)`
  (even for an arbitrarily malicious `pk`) yield an explicit collision
  `m₁ ≠ m₂ ∧ H m₁ = H m₂`.
- **Corollary 1:** Any two distinct openings `π₁ ≠ π₂` accepted by
  `verifyOpening` for the same `(pk, idx)` yield an explicit collision in `H`
  (no seed is involved, so this is $Q$-independent).
- **Corollaries 1b & 1c:** Any discrepancy in `TieBreak` or `SeedOut` between
  two accepted openings yields an explicit collision in `H`.

These bind the *credential* (opening and derived outputs) to `(pk, idx)`. They
say nothing about how many block payloads a proposer signs with it.
-/

namespace HashSortition

/-- A colliding pair `(m₁, m₂)` for `H`. -/
def IsCollision (H : HashFn) (p : Bytes × Bytes) : Prop :=
  p.1 ≠ p.2 ∧ H p.1 = H p.2

/-- Constructive collision extractor along a hash chain `chainIter`. -/
def extractChainCollision (H : HashFn) (I : Address) (fv i : UInt64) :
    (curIdx steps : Nat) → (c₁ c₂ : Digest) → Option (Bytes × Bytes)
  | _, 0, _, _ => none
  | curIdx, steps + 1, c₁, c₂ =>
      let m₁ := msgHSch I fv i (UInt8.ofNat (curIdx - 1)) c₁
      let m₂ := msgHSch I fv i (UInt8.ofNat (curIdx - 1)) c₂
      let h₁ := H m₁
      let h₂ := H m₂
      if h₁ = h₂ then
        if c₁ = c₂ then none else some (m₁, m₂)
      else
        extractChainCollision H I fv i (curIdx - 1) steps h₁ h₂

theorem extractChainCollision_spec (H : HashFn) (I : Address) (fv i : UInt64)
    (curIdx steps : Nat) (c₁ c₂ : Digest)
    (hne : c₁ ≠ c₂)
    (heq : chainIter H I fv i curIdx c₁ steps = chainIter H I fv i curIdx c₂ steps) :
    ∃ pair, extractChainCollision H I fv i curIdx steps c₁ c₂ = some pair ∧ IsCollision H pair := by
  induction steps generalizing curIdx c₁ c₂ with
  | zero =>
    simp [chainIter] at heq
    exact absurd heq hne
  | succ steps ih =>
    unfold extractChainCollision
    dsimp only
    simp only [chainIter, chainStep] at heq
    by_cases hH : H (msgHSch I fv i (UInt8.ofNat (curIdx - 1)) c₁) =
                  H (msgHSch I fv i (UInt8.ofNat (curIdx - 1)) c₂)
    · simp only [hH, ↓reduceIte, hne]
      refine ⟨_, rfl, ?_, hH⟩
      intro hm
      exact hne (msgHSch_inj hm)
    · simp only [hH, ↓reduceIte]
      exact ih (curIdx - 1) _ _ hH heq

/-- Constructive collision extractor up an outer Merkle authentication path. -/
def extractMerkleCollision (H : HashFn) (I : Address) :
    (baseLvl cur : Nat) → (acc₁ acc₂ : Digest) → (path₁ path₂ : List Digest) →
    Option (Bytes × Bytes)
  | _, _, _, _, [], _ => none
  | _, _, _, _, _, [] => none
  | baseLvl, cur, acc₁, acc₂, w₁ :: ws₁, w₂ :: ws₂ =>
      let pos := cur / 2
      let (l₁, r₁) := if cur % 2 == 0 then (acc₁, w₁) else (w₁, acc₁)
      let (l₂, r₂) := if cur % 2 == 0 then (acc₂, w₂) else (w₂, acc₂)
      let m₁ := msgHSnd I (UInt8.ofNat (baseLvl + 1)) (UInt64.ofNat pos) l₁ r₁
      let m₂ := msgHSnd I (UInt8.ofNat (baseLvl + 1)) (UInt64.ofNat pos) l₂ r₂
      let h₁ := H m₁
      let h₂ := H m₂
      if h₁ = h₂ then
        if acc₁ = acc₂ ∧ w₁ = w₂ then
          extractMerkleCollision H I (baseLvl + 1) pos h₁ h₂ ws₁ ws₂
        else
          some (m₁, m₂)
      else
        extractMerkleCollision H I (baseLvl + 1) pos h₁ h₂ ws₁ ws₂

theorem extractMerkleCollision_spec (H : HashFn) (I : Address)
    (baseLvl cur : Nat) (acc₁ acc₂ : Digest) (path₁ path₂ : List Digest)
    (hlen : path₁.length = path₂.length)
    (hne : acc₁ ≠ acc₂ ∨ path₁ ≠ path₂)
    (heq : recomputeRootAux H I baseLvl cur acc₁ path₁ =
           recomputeRootAux H I baseLvl cur acc₂ path₂) :
    ∃ pair, extractMerkleCollision H I baseLvl cur acc₁ acc₂ path₁ path₂ = some pair ∧
            IsCollision H pair := by
  induction path₁ generalizing baseLvl cur acc₁ acc₂ path₂ with
  | nil =>
    cases path₂ with
    | nil =>
      simp [recomputeRootAux] at heq
      rcases hne with h | h
      · exact absurd heq h
      · exact absurd rfl h
    | cons _ _ => simp at hlen
  | cons w₁ ws₁ ih =>
    cases path₂ with
    | nil => simp at hlen
    | cons w₂ ws₂ =>
      have hlen' : ws₁.length = ws₂.length := by simpa using hlen
      unfold extractMerkleCollision
      dsimp only
      simp only [recomputeRootAux] at heq
      by_cases hmod : (cur % 2 == 0) = true
      · simp only [hmod, ↓reduceIte] at heq ⊢
        split
        · rename_i hH
          split
          · rename_i hpair
            have hws : ws₁ ≠ ws₂ := by
              rcases hne with ha | hp
              · exact absurd hpair.1 ha
              · intro h; apply hp; rw [hpair.2, h]
            exact ih (baseLvl + 1) (cur / 2) _ _ ws₂ hlen' (Or.inr hws) heq
          · rename_i hpair
            refine ⟨_, rfl, ?_, hH⟩
            intro hm
            have ⟨hl, hr⟩ := msgHSnd_inj hm
            exact hpair ⟨hl, hr⟩
        · rename_i hH
          exact ih (baseLvl + 1) (cur / 2) _ _ ws₂ hlen' (Or.inl hH) heq
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        split
        · rename_i hH
          split
          · rename_i hpair
            have hws : ws₁ ≠ ws₂ := by
              rcases hne with ha | hp
              · exact absurd hpair.1 ha
              · intro h; apply hp; rw [hpair.2, h]
            exact ih (baseLvl + 1) (cur / 2) _ _ ws₂ hlen' (Or.inr hws) heq
          · rename_i hpair
            refine ⟨_, rfl, ?_, hH⟩
            intro hm
            have ⟨hl, hr⟩ := msgHSnd_inj hm
            exact hpair ⟨hr, hl⟩
        · rename_i hH
          exact ih (baseLvl + 1) (cur / 2) _ _ ws₂ hlen' (Or.inl hH) heq

/-- Constructive collision extractor inside a single slot (`recomputeLeaf`). -/
def extractLeafCollision (H : HashFn) (I : Address) (fv : UInt64) (i : Nat) (τ : SlotPos)
    (val₁ val₂ : Digest) (sib₁ sib₂ : InSlotSib) : Option (Bytes × Bytes) :=
  let i64 := UInt64.ofNat i
  match τ, sib₁, sib₂ with
  | .ord k _ _, .ord frR₁, .ord frR₂ =>
      let c0₁ := chainIter H I fv i64 k val₁ k
      let c0₂ := chainIter H I fv i64 k val₂ k
      if c0₁ = c0₂ then
        if val₁ = val₂ then
          if frR₁ = frR₂ then none
          else some (msgHSsl I i64 c0₁ frR₁, msgHSsl I i64 c0₂ frR₂)
        else
          extractChainCollision H I fv i64 k k val₁ val₂
      else
        some (msgHSsl I i64 c0₁ frR₁, msgHSsl I i64 c0₂ frR₂)
  | .fr .late, .late f1₁ c0₁, .late f1₂ c0₂ =>
      let fl₁ := H (msgHSfl I fv i64 FRStep.late.toUInt8 val₁)
      let fl₂ := H (msgHSfl I fv i64 FRStep.late.toUInt8 val₂)
      let f2₁ := H (msgHSf2 I i64 fl₁ f1₁)
      let f2₂ := H (msgHSf2 I i64 fl₂ f1₂)
      if f2₁ ≠ f2₂ ∨ c0₁ ≠ c0₂ then
        some (msgHSsl I i64 c0₁ f2₁, msgHSsl I i64 c0₂ f2₂)
      else if fl₁ ≠ fl₂ ∨ f1₁ ≠ f1₂ then
        some (msgHSf2 I i64 fl₁ f1₁, msgHSf2 I i64 fl₂ f1₂)
      else if val₁ ≠ val₂ then
        some (msgHSfl I fv i64 FRStep.late.toUInt8 val₁, msgHSfl I fv i64 FRStep.late.toUInt8 val₂)
      else none
  | .fr .redo, .redo flD₁ flL₁ c0₁, .redo flD₂ flL₂ c0₂ =>
      let fl₁ := H (msgHSfl I fv i64 FRStep.redo.toUInt8 val₁)
      let fl₂ := H (msgHSfl I fv i64 FRStep.redo.toUInt8 val₂)
      let f1₁ := H (msgHSf1 I i64 fl₁ flD₁)
      let f1₂ := H (msgHSf1 I i64 fl₂ flD₂)
      let f2₁ := H (msgHSf2 I i64 flL₁ f1₁)
      let f2₂ := H (msgHSf2 I i64 flL₂ f1₂)
      if f2₁ ≠ f2₂ ∨ c0₁ ≠ c0₂ then
        some (msgHSsl I i64 c0₁ f2₁, msgHSsl I i64 c0₂ f2₂)
      else if flL₁ ≠ flL₂ ∨ f1₁ ≠ f1₂ then
        some (msgHSf2 I i64 flL₁ f1₁, msgHSf2 I i64 flL₂ f1₂)
      else if fl₁ ≠ fl₂ ∨ flD₁ ≠ flD₂ then
        some (msgHSf1 I i64 fl₁ flD₁, msgHSf1 I i64 fl₂ flD₂)
      else if val₁ ≠ val₂ then
        some (msgHSfl I fv i64 FRStep.redo.toUInt8 val₁, msgHSfl I fv i64 FRStep.redo.toUInt8 val₂)
      else none
  | .fr .down, .down flR₁ flL₁ c0₁, .down flR₂ flL₂ c0₂ =>
      let fl₁ := H (msgHSfl I fv i64 FRStep.down.toUInt8 val₁)
      let fl₂ := H (msgHSfl I fv i64 FRStep.down.toUInt8 val₂)
      let f1₁ := H (msgHSf1 I i64 flR₁ fl₁)
      let f1₂ := H (msgHSf1 I i64 flR₂ fl₂)
      let f2₁ := H (msgHSf2 I i64 flL₁ f1₁)
      let f2₂ := H (msgHSf2 I i64 flL₂ f1₂)
      if f2₁ ≠ f2₂ ∨ c0₁ ≠ c0₂ then
        some (msgHSsl I i64 c0₁ f2₁, msgHSsl I i64 c0₂ f2₂)
      else if flL₁ ≠ flL₂ ∨ f1₁ ≠ f1₂ then
        some (msgHSf2 I i64 flL₁ f1₁, msgHSf2 I i64 flL₂ f1₂)
      else if flR₁ ≠ flR₂ ∨ fl₁ ≠ fl₂ then
        some (msgHSf1 I i64 flR₁ fl₁, msgHSf1 I i64 flR₂ fl₂)
      else if val₁ ≠ val₂ then
        some (msgHSfl I fv i64 FRStep.down.toUInt8 val₁, msgHSfl I fv i64 FRStep.down.toUInt8 val₂)
      else none
  | _, _, _ => none

private theorem eq_of_not_ne_or_ne {α β : Type} [DecidableEq α] [DecidableEq β]
    {a₁ a₂ : α} {b₁ b₂ : β} (h : ¬ (a₁ ≠ a₂ ∨ b₁ ≠ b₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · by_cases ha : a₁ = a₂
    · exact ha
    · exact absurd (Or.inl ha) h
  · by_cases hb : b₁ = b₂
    · exact hb
    · exact absurd (Or.inr hb) h

theorem extractLeafCollision_spec (H : HashFn) (I : Address) (fv : UInt64) (i : Nat) (τ : SlotPos)
    (val₁ val₂ : Digest) (sib₁ sib₂ : InSlotSib) (l : Digest)
    (hl₁ : recomputeLeaf H I fv i τ val₁ sib₁ = some l)
    (hl₂ : recomputeLeaf H I fv i τ val₂ sib₂ = some l)
    (hne : val₁ ≠ val₂ ∨ sib₁ ≠ sib₂) :
    ∃ pair, extractLeafCollision H I fv i τ val₁ val₂ sib₁ sib₂ = some pair ∧
            IsCollision H pair := by
  cases τ with
  | ord k hk1 hkN =>
    cases sib₁ <;> simp [recomputeLeaf] at hl₁
    cases sib₂ <;> simp [recomputeLeaf] at hl₂
    rename_i frR₁ frR₂
    have hHsl : H (msgHSsl I (UInt64.ofNat i) (chainIter H I fv (UInt64.ofNat i) k val₁ k) frR₁) =
                H (msgHSsl I (UInt64.ofNat i) (chainIter H I fv (UInt64.ofNat i) k val₂ k) frR₂) := by
      rw [hl₁, hl₂]
    unfold extractLeafCollision
    dsimp only
    by_cases hc0 : chainIter H I fv (UInt64.ofNat i) k val₁ k =
                   chainIter H I fv (UInt64.ofNat i) k val₂ k
    · simp only [hc0, ↓reduceIte]
      by_cases hv : val₁ = val₂
      · simp only [hv, ↓reduceIte]
        have hfr : frR₁ ≠ frR₂ := by
          rcases hne with h | h
          · exact absurd hv h
          · intro heq; apply h; rw [heq]
        simp only [hfr, ↓reduceIte]
        rw [hc0] at hHsl
        refine ⟨_, rfl, ?_, hHsl⟩
        intro hm
        exact hfr (msgHSsl_inj hm).2
      · simp only [hv, ↓reduceIte]
        exact extractChainCollision_spec H I fv (UInt64.ofNat i) k k val₁ val₂ hv hc0
    · simp only [hc0, ↓reduceIte]
      refine ⟨_, rfl, ?_, hHsl⟩
      intro hm
      exact hc0 (msgHSsl_inj hm).1
  | fr j =>
    cases j with
    | late =>
      cases sib₁ <;> simp [recomputeLeaf] at hl₁
      cases sib₂ <;> simp [recomputeLeaf] at hl₂
      rename_i f1₁ c0₁ f1₂ c0₂
      let i64 := UInt64.ofNat i
      let fl₁ := H (msgHSfl I fv i64 FRStep.late.toUInt8 val₁)
      let fl₂ := H (msgHSfl I fv i64 FRStep.late.toUInt8 val₂)
      let f2₁ := H (msgHSf2 I i64 fl₁ f1₁)
      let f2₂ := H (msgHSf2 I i64 fl₂ f1₂)
      have hHsl : H (msgHSsl I i64 c0₁ f2₁) = H (msgHSsl I i64 c0₂ f2₂) := by
        change H (msgHSsl I (UInt64.ofNat i) c0₁ _) = H (msgHSsl I (UInt64.ofNat i) c0₂ _)
        rw [hl₁, hl₂]
      unfold extractLeafCollision
      dsimp only
      split
      · rename_i h1
        refine ⟨_, rfl, ?_, hHsl⟩
        intro hm
        have ⟨hc, hf⟩ := msgHSsl_inj hm
        rcases h1 with h | h
        · exact h hf
        · exact h hc
      · rename_i h1
        have ⟨hf2eq, hc0eq⟩ := eq_of_not_ne_or_ne h1
        split
        · rename_i h2
          refine ⟨_, rfl, ?_, hf2eq⟩
          intro hm
          have ⟨hfl, hf1⟩ := msgHSf2_inj hm
          rcases h2 with h | h
          · exact h hfl
          · exact h hf1
        · rename_i h2
          have ⟨hfle, hf1e⟩ := eq_of_not_ne_or_ne h2
          have hvne : val₁ ≠ val₂ := by
            rcases hne with h | h
            · exact h
            · exfalso; apply h; rw [hf1e, hc0eq]
          split
          · refine ⟨_, rfl, ?_, hfle⟩
            intro hm
            exact hvne (msgHSfl_inj hm)
          · rename_i hnv; exact absurd hvne hnv
    | redo =>
      cases sib₁ <;> simp [recomputeLeaf] at hl₁
      cases sib₂ <;> simp [recomputeLeaf] at hl₂
      rename_i flD₁ flL₁ c0₁ flD₂ flL₂ c0₂
      have hHsl : H (msgHSsl I (UInt64.ofNat i) c0₁
                      (H (msgHSf2 I (UInt64.ofNat i) flL₁
                        (H (msgHSf1 I (UInt64.ofNat i)
                          (H (msgHSfl I fv (UInt64.ofNat i) FRStep.redo.toUInt8 val₁)) flD₁))))) =
                  H (msgHSsl I (UInt64.ofNat i) c0₂
                      (H (msgHSf2 I (UInt64.ofNat i) flL₂
                        (H (msgHSf1 I (UInt64.ofNat i)
                          (H (msgHSfl I fv (UInt64.ofNat i) FRStep.redo.toUInt8 val₂)) flD₂))))) := by
        rw [hl₁, hl₂]
      unfold extractLeafCollision
      dsimp only
      split
      · rename_i h1
        refine ⟨_, rfl, ?_, hHsl⟩
        intro hm; have ⟨hc, hf⟩ := msgHSsl_inj hm
        rcases h1 with h | h
        · exact h hf
        · exact h hc
      · rename_i h1
        have ⟨hf2eq, hc0eq⟩ := eq_of_not_ne_or_ne h1
        split
        · rename_i h2
          refine ⟨_, rfl, ?_, hf2eq⟩
          intro hm; have ⟨hl, hf⟩ := msgHSf2_inj hm
          rcases h2 with h | h
          · exact h hl
          · exact h hf
        · rename_i h2
          have ⟨hflLe, hf1e⟩ := eq_of_not_ne_or_ne h2
          split
          · rename_i h3
            refine ⟨_, rfl, ?_, hf1e⟩
            intro hm; have ⟨hl, hd⟩ := msgHSf1_inj hm
            rcases h3 with h | h
            · exact h hl
            · exact h hd
          · rename_i h3
            have ⟨hfle, hflDe⟩ := eq_of_not_ne_or_ne h3
            have hvne : val₁ ≠ val₂ := by
              rcases hne with h | h
              · exact h
              · exfalso; apply h; rw [hflDe, hflLe, hc0eq]
            split
            · refine ⟨_, rfl, ?_, hfle⟩
              intro hm
              exact hvne (msgHSfl_inj hm)
            · rename_i hnv; exact absurd hvne hnv
    | down =>
      cases sib₁ <;> simp [recomputeLeaf] at hl₁
      cases sib₂ <;> simp [recomputeLeaf] at hl₂
      rename_i flR₁ flL₁ c0₁ flR₂ flL₂ c0₂
      have hHsl : H (msgHSsl I (UInt64.ofNat i) c0₁
                      (H (msgHSf2 I (UInt64.ofNat i) flL₁
                        (H (msgHSf1 I (UInt64.ofNat i) flR₁
                          (H (msgHSfl I fv (UInt64.ofNat i) FRStep.down.toUInt8 val₁))))))) =
                  H (msgHSsl I (UInt64.ofNat i) c0₂
                      (H (msgHSf2 I (UInt64.ofNat i) flL₂
                        (H (msgHSf1 I (UInt64.ofNat i) flR₂
                          (H (msgHSfl I fv (UInt64.ofNat i) FRStep.down.toUInt8 val₂))))))) := by
        rw [hl₁, hl₂]
      unfold extractLeafCollision
      dsimp only
      split
      · rename_i h1
        refine ⟨_, rfl, ?_, hHsl⟩
        intro hm; have ⟨hc, hf⟩ := msgHSsl_inj hm
        rcases h1 with h | h
        · exact h hf
        · exact h hc
      · rename_i h1
        have ⟨hf2eq, hc0eq⟩ := eq_of_not_ne_or_ne h1
        split
        · rename_i h2
          refine ⟨_, rfl, ?_, hf2eq⟩
          intro hm; have ⟨hl, hf⟩ := msgHSf2_inj hm
          rcases h2 with h | h
          · exact h hl
          · exact h hf
        · rename_i h2
          have ⟨hflLe, hf1e⟩ := eq_of_not_ne_or_ne h2
          split
          · rename_i h3
            refine ⟨_, rfl, ?_, hf1e⟩
            intro hm; have ⟨hr, hl⟩ := msgHSf1_inj hm
            rcases h3 with h | h
            · exact h hr
            · exact h hl
          · rename_i h3
            have ⟨hflRe, hfle⟩ := eq_of_not_ne_or_ne h3
            have hvne : val₁ ≠ val₂ := by
              rcases hne with h | h
              · exact h
              · exfalso; apply h; rw [hflRe, hflLe, hc0eq]
            split
            · refine ⟨_, rfl, ?_, hfle⟩
              intro hm
              exact hvne (msgHSfl_inj hm)
            · rename_i hnv; exact absurd hvne hnv

/-- Explicit collision extractor `B` for Corollary 1 (and Theorem 1):
given any `(pk, idx, π₁, π₂)` with `π₁ ≠ π₂` accepting against `pk.root`,
returns a colliding pair `(m₁, m₂)` for `H`. -/
def extractOpeningCollision (cfg : Params) (H : HashFn) (pk : PubKey)
    (idx : Index) (π₁ π₂ : Proof) : Option (Bytes × Bytes) :=
  let (i, τ) := mapSlot cfg H pk idx
  match recomputeLeaf H pk.addr pk.r_fv i τ π₁.val π₁.sib,
        recomputeLeaf H pk.addr pk.r_fv i τ π₂.val π₂.sib with
  | some l₁, some l₂ =>
      if l₁ = l₂ ∧ π₁.path = π₂.path then
        extractLeafCollision H pk.addr pk.r_fv i τ π₁.val π₂.val π₁.sib π₂.sib
      else
        extractMerkleCollision H pk.addr 0 i l₁ l₂ π₁.path π₂.path
  | _, _ => none

private theorem verifyOpening_destruct {cfg : Params} {H : HashFn} {pk : PubKey}
    {idx : Index} {π : Proof}
    (hv : verifyOpening cfg H pk idx π = true) :
    pk.WellFormed cfg ∧
    idx.ValidFor pk ∧
    π.path.length = (deriveTreeParams cfg pk.r_fv pk.r_lv).d ∧
    ∃ l, recomputeLeaf H pk.addr pk.r_fv (mapSlot cfg H pk idx).1 (mapSlot cfg H pk idx).2 π.val π.sib = some l ∧
         recomputeRoot H pk.addr (mapSlot cfg H pk idx).1 l π.path = pk.root := by
  unfold verifyOpening at hv
  dsimp only at hv
  by_cases hwf : pk.WellFormed cfg
  · simp only [hwf, ↓reduceDIte] at hv
    by_cases hval : idx.ValidFor pk
    · simp only [hval, ↓reduceDIte] at hv
      by_cases hlen : π.path.length = (deriveTreeParams cfg pk.r_fv pk.r_lv).d
      · have hlenB : (π.path.length == (deriveTreeParams cfg pk.r_fv pk.r_lv).d) = true := by
          simp [hlen]
        simp only [hlenB, ↓reduceIte] at hv
        cases hl : recomputeLeaf H pk.addr pk.r_fv (mapSlot cfg H pk idx).1 (mapSlot cfg H pk idx).2 π.val π.sib with
        | none =>
          simp [hl] at hv
        | some l =>
          simp only [hl, decide_eq_true_eq] at hv
          exact ⟨hwf, hval, hlen, l, rfl, hv⟩
      · have hlenB : (π.path.length == (deriveTreeParams cfg pk.r_fv pk.r_lv).d) = false := by
          simp [hlen]
        simp [hlenB] at hv
    · simp [hval] at hv
  · simp [hwf] at hv

/-- **Corollary 1 (Opening Uniqueness, `SECURITY.md` §3.2).**
For any (possibly malicious) `pk` and any `idx`, two distinct openings
`π₁ ≠ π₂` that both pass `verifyOpening` yield an explicit collision in `H`.
`verifyOpening` does not take a seed, so the statement is `Q`-independent, and
it applies directly to the slot-`(r, 0)` opening checked by `verifyProposer`. -/
theorem corollary1_opening_uniqueness
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (π₁ π₂ : Proof)
    (hv₁ : verifyOpening cfg H pk idx π₁ = true)
    (hv₂ : verifyOpening cfg H pk idx π₂ = true)
    (hne : π₁ ≠ π₂) :
    ∃ pair, extractOpeningCollision cfg H pk idx π₁ π₂ = some pair ∧ IsCollision H pair := by
  rcases verifyOpening_destruct hv₁ with ⟨_, _, hlen₁, l₁, hl₁, hroot₁⟩
  rcases verifyOpening_destruct hv₂ with ⟨_, _, hlen₂, l₂, hl₂, hroot₂⟩
  unfold extractOpeningCollision
  simp only [hl₁, hl₂]
  by_cases hsame : l₁ = l₂ ∧ π₁.path = π₂.path
  · simp only [hsame, and_self, ↓reduceIte]
    have hvs : π₁.val ≠ π₂.val ∨ π₁.sib ≠ π₂.sib := by
      by_cases hv : π₁.val = π₂.val
      · right
        intro hs
        apply hne
        cases π₁; cases π₂
        simp only [Proof.mk.injEq] at *
        exact ⟨hv, hs, hsame.2⟩
      · left; exact hv
    rw [hsame.1] at hl₁
    exact extractLeafCollision_spec H pk.addr pk.r_fv (mapSlot cfg H pk idx).1 (mapSlot cfg H pk idx).2
      π₁.val π₂.val π₁.sib π₂.sib l₂ hl₁ hl₂ hvs
  · simp only [hsame, ↓reduceIte]
    have hdiff : l₁ ≠ l₂ ∨ π₁.path ≠ π₂.path := by
      by_cases h : l₁ = l₂
      · right; intro hp; exact hsame ⟨h, hp⟩
      · left; exact h
    have hlen : π₁.path.length = π₂.path.length := by rw [hlen₁, hlen₂]
    have hroots : recomputeRootAux H pk.addr 0 (mapSlot cfg H pk idx).1 l₁ π₁.path =
                  recomputeRootAux H pk.addr 0 (mapSlot cfg H pk idx).1 l₂ π₂.path := by
      unfold recomputeRoot at hroot₁ hroot₂
      rw [hroot₁, hroot₂]
    exact extractMerkleCollision_spec H pk.addr 0 (mapSlot cfg H pk idx).1
      l₁ l₂ π₁.path π₂.path hlen hdiff hroots

/-- **Theorem 1 (Malicious-Key Uniqueness from Collision Resistance, `SECURITY.md` §3.2).**
For any (possibly malicious) `pk`, any `(idx, Q)`, and any two accepting pairs
`(y₁, π₁), (y₂, π₂)` with `y₁ ≠ y₂`, `extractOpeningCollision` returns a valid
collision `(m₁, m₂)` in `H`. -/
theorem theorem1_uniqueness
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (Q : Seed)
    (y₁ y₂ : Digest) (π₁ π₂ : Proof)
    (hv₁ : verify cfg H pk idx Q y₁ π₁ = true)
    (hv₂ : verify cfg H pk idx Q y₂ π₂ = true)
    (hne : y₁ ≠ y₂) :
    ∃ pair, extractOpeningCollision cfg H pk idx π₁ π₂ = some pair ∧ IsCollision H pair := by
  have ⟨ho₁, hy₁⟩ := verify_eq_true_iff.mp hv₁
  have ⟨ho₂, hy₂⟩ := verify_eq_true_iff.mp hv₂
  have hπne : π₁ ≠ π₂ := by
    intro hπ
    apply hne
    rw [hy₁, hy₂, hπ]
  exact corollary1_opening_uniqueness cfg H pk idx π₁ π₂ ho₁ ho₂ hπne

/-- **Corollary 1b (`TieBreak` Uniqueness):** Two accepted openings yielding
different tie-breaking digests yield an explicit collision in `H`. -/
theorem corollary1_tiebreak_uniqueness
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (Q : Seed) (iter : UInt64)
    (π₁ π₂ : Proof)
    (hv₁ : verifyOpening cfg H pk idx π₁ = true)
    (hv₂ : verifyOpening cfg H pk idx π₂ = true)
    (hne : tieBreak H π₁.val pk.addr Q idx iter ≠ tieBreak H π₂.val pk.addr Q idx iter) :
    ∃ pair, extractOpeningCollision cfg H pk idx π₁ π₂ = some pair ∧ IsCollision H pair := by
  have hπne : π₁ ≠ π₂ := by
    intro hπ; apply hne; rw [hπ]
  exact corollary1_opening_uniqueness cfg H pk idx π₁ π₂ hv₁ hv₂ hπne

/-- **Corollary 1c (`SeedOut` Uniqueness):** Two accepted period-0 openings
yielding different seed inputs `SeedOut` yield an explicit collision in `H`.
Only `verifyOpening` is assumed (which is strictly stronger than assuming full
`verify`), so uniqueness of `SeedOut` holds from the opening check alone. -/
theorem corollary1_seedOut_uniqueness
    (cfg : Params) (H : HashFn) (pk : PubKey) (idx : Index) (Q : Seed)
    (π₁ π₂ : Proof)
    (hv₁ : verifyOpening cfg H pk idx π₁ = true)
    (hv₂ : verifyOpening cfg H pk idx π₂ = true)
    (hne : seedOut H π₁.val pk.addr Q idx.r ≠ seedOut H π₂.val pk.addr Q idx.r) :
    ∃ pair, extractOpeningCollision cfg H pk idx π₁ π₂ = some pair ∧ IsCollision H pair := by
  have hπne : π₁ ≠ π₂ := by
    intro hπ; apply hne; rw [hπ]
  exact corollary1_opening_uniqueness cfg H pk idx π₁ π₂ hv₁ hv₂ hπne

end HashSortition
