import HashSortition.Spec

/-!
# Theorem 1 & Corollary 1: Malicious-Key Uniqueness from Collision Resistance (`SECURITY.md` §3.2)

Constructs explicit deterministic collision extractors showing that:
- **Theorem 1:** Any two accepting outputs `y₁ ≠ y₂` for the same `(pk, idx, Q)`
  (even for an arbitrarily malicious `pk`) yield an explicit collision
  `m₁ ≠ m₂ ∧ H m₁ = H m₂`.
- **Corollary 1:** Any two distinct openings `π₁ ≠ π₂` accepted by
  `verifyOpening` for the same `(pk, idx)` yield an explicit collision in `H`
  (no seed is involved, so this is `Q`-independent).
- **Corollaries 1b & 1c:** Any discrepancy in `TieBreak` or `SeedOut` between
  two accepted openings yields an explicit collision in `H`.

These bind the *credential* (opening and derived outputs) to `(pk, idx)`. They
say nothing about how many block payloads a proposer signs with it.
-/

namespace HashSortition

/-- A colliding pair `(m₁, m₂)` for `H`. -/
def IsCollision (H : HashFn) (p : Bytes × Bytes) : Prop :=
  p.1 ≠ p.2 ∧ H p.1 = H p.2

/-- Constructive collision extractor up an in-slot authentication path (`HSin`). -/
def extractInSlotCollisionAux (H : HashFn) (I : Address) (i : UInt64) :
    (lvl pos : Nat) → (acc₁ acc₂ : Digest) → (sibs₁ sibs₂ : List Digest) →
    Option (Bytes × Bytes)
  | _, _, _, _, [], _ => none
  | _, _, _, _, _, [] => none
  | 0, _, _, _, _ :: _, _ :: _ => none
  | lvl + 1, pos, acc₁, acc₂, w₁ :: ws₁, w₂ :: ws₂ =>
      let parentPos := pos / 2
      let (l₁, r₁) := if pos % 2 == 0 then (acc₁, w₁) else (w₁, acc₁)
      let (l₂, r₂) := if pos % 2 == 0 then (acc₂, w₂) else (w₂, acc₂)
      let m₁ := msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat parentPos) l₁ r₁
      let m₂ := msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat parentPos) l₂ r₂
      let h₁ := H m₁
      let h₂ := H m₂
      if h₁ = h₂ then
        if acc₁ = acc₂ ∧ w₁ = w₂ then
          extractInSlotCollisionAux H I i lvl parentPos h₁ h₂ ws₁ ws₂
        else
          some (m₁, m₂)
      else
        extractInSlotCollisionAux H I i lvl parentPos h₁ h₂ ws₁ ws₂

theorem extractInSlotCollisionAux_spec (H : HashFn) (I : Address) (i : UInt64)
    (lvl pos : Nat) (acc₁ acc₂ : Digest) (sibs₁ sibs₂ : List Digest)
    (hlen₁ : sibs₁.length = lvl)
    (hlen₂ : sibs₂.length = lvl)
    (hne : acc₁ ≠ acc₂ ∨ sibs₁ ≠ sibs₂)
    (heq : recomputeSlotAux H I i lvl pos acc₁ sibs₁ =
           recomputeSlotAux H I i lvl pos acc₂ sibs₂) :
    ∃ pair, extractInSlotCollisionAux H I i lvl pos acc₁ acc₂ sibs₁ sibs₂ = some pair ∧
            IsCollision H pair := by
  induction lvl generalizing pos acc₁ acc₂ sibs₁ sibs₂ with
  | zero =>
    cases sibs₁ with
    | cons _ _ => simp at hlen₁
    | nil =>
      cases sibs₂ with
      | cons _ _ => simp at hlen₂
      | nil =>
        simp [recomputeSlotAux] at heq
        rcases hne with h | h
        · exact absurd heq h
        · exact absurd rfl h
  | succ lvl ih =>
    cases sibs₁ with
    | nil => simp at hlen₁
    | cons w₁ ws₁ =>
      cases sibs₂ with
      | nil => simp at hlen₂
      | cons w₂ ws₂ =>
        have hlen₁' : ws₁.length = lvl := by simpa using hlen₁
        have hlen₂' : ws₂.length = lvl := by simpa using hlen₂
        unfold extractInSlotCollisionAux
        dsimp only
        simp only [recomputeSlotAux] at heq
        by_cases hmod : (pos % 2 == 0) = true
        · simp only [hmod, ↓reduceIte] at heq ⊢
          split
          · rename_i hH
            split
            · rename_i hpair
              have hws : ws₁ ≠ ws₂ := by
                rcases hne with ha | hp
                · exact absurd hpair.1 ha
                · intro h; apply hp; rw [hpair.2, h]
              exact ih (pos / 2) _ _ ws₁ ws₂ hlen₁' hlen₂' (Or.inr hws) heq
            · rename_i hpair
              refine ⟨_, rfl, ?_, hH⟩
              intro hm
              have ⟨hl, hr⟩ := msgHSin_inj hm
              exact hpair ⟨hl, hr⟩
          · rename_i hH
            exact ih (pos / 2) _ _ ws₁ ws₂ hlen₁' hlen₂' (Or.inl hH) heq
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          split
          · rename_i hH
            split
            · rename_i hpair
              have hws : ws₁ ≠ ws₂ := by
                rcases hne with ha | hp
                · exact absurd hpair.1 ha
                · intro h; apply hp; rw [hpair.2, h]
              exact ih (pos / 2) _ _ ws₁ ws₂ hlen₁' hlen₂' (Or.inr hws) heq
            · rename_i hpair
              refine ⟨_, rfl, ?_, hH⟩
              intro hm
              have ⟨hl, hr⟩ := msgHSin_inj hm
              exact hpair ⟨hr, hl⟩
          · rename_i hH
            exact ih (pos / 2) _ _ ws₁ ws₂ hlen₁' hlen₂' (Or.inl hH) heq

/-- Constructive collision extractor inside a single slot (`recomputeSlot`):
extracts either an `HSsl` leaf-hash collision or an `HSin` internal-node collision. -/
def extractInSlotCollision (H : HashFn) (I : Address) (fv i : UInt64) (s : Step)
    (val₁ val₂ : Digest) (inSib₁ inSib₂ : List Digest) : Option (Bytes × Bytes) :=
  let lf₁ := H (msgHSsl I fv i s.toUInt8 val₁)
  let lf₂ := H (msgHSsl I fv i s.toUInt8 val₂)
  if lf₁ = lf₂ ∧ inSib₁ = inSib₂ then
    if val₁ = val₂ then none
    else some (msgHSsl I fv i s.toUInt8 val₁, msgHSsl I fv i s.toUInt8 val₂)
  else
    extractInSlotCollisionAux H I i (stepInDepth s) (stepInPos s) lf₁ lf₂ inSib₁ inSib₂

theorem extractInSlotCollision_spec (H : HashFn) (I : Address) (fv i : UInt64) (s : Step)
    (val₁ val₂ : Digest) (inSib₁ inSib₂ : List Digest)
    (hlen₁ : inSib₁.length = stepInDepth s)
    (hlen₂ : inSib₂.length = stepInDepth s)
    (hne : val₁ ≠ val₂ ∨ inSib₁ ≠ inSib₂)
    (heq : recomputeSlot H I fv i s val₁ inSib₁ = recomputeSlot H I fv i s val₂ inSib₂) :
    ∃ pair, extractInSlotCollision H I fv i s val₁ val₂ inSib₁ inSib₂ = some pair ∧
            IsCollision H pair := by
  unfold extractInSlotCollision
  dsimp only
  unfold recomputeSlot at heq
  dsimp only at heq
  by_cases hsame : H (msgHSsl I fv i s.toUInt8 val₁) = H (msgHSsl I fv i s.toUInt8 val₂) ∧
                   inSib₁ = inSib₂
  · simp only [hsame, and_self, ↓reduceIte]
    have hvne : val₁ ≠ val₂ := by
      rcases hne with hv | hs
      · exact hv
      · exact absurd hsame.2 hs
    simp only [hvne, ↓reduceIte]
    refine ⟨_, rfl, ?_, hsame.1⟩
    intro hm
    exact hvne (msgHSsl_inj hm)
  · simp only [hsame, ↓reduceIte]
    have hdiff : H (msgHSsl I fv i s.toUInt8 val₁) ≠ H (msgHSsl I fv i s.toUInt8 val₂) ∨
                 inSib₁ ≠ inSib₂ := by
      by_cases hlf : H (msgHSsl I fv i s.toUInt8 val₁) = H (msgHSsl I fv i s.toUInt8 val₂)
      · right; intro hs; exact hsame ⟨hlf, hs⟩
      · left; exact hlf
    exact extractInSlotCollisionAux_spec H I i (stepInDepth s) (stepInPos s)
      (H (msgHSsl I fv i s.toUInt8 val₁)) (H (msgHSsl I fv i s.toUInt8 val₂))
      inSib₁ inSib₂ hlen₁ hlen₂ hdiff heq

/-- Constructive collision extractor up an outer Merkle authentication path (`HSnd`). -/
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

/-- Explicit collision extractor `B` for Corollary 1 (and Theorem 1):
given any `(pk, idx, π₁, π₂)` with `π₁ ≠ π₂` accepting against `pk.root`,
returns a colliding pair `(m₁, m₂)` for `H`. -/
def extractOpeningCollision (cfg : Params) (H : HashFn) (pk : PubKey)
    (idx : Index) (π₁ π₂ : Proof) : Option (Bytes × Bytes) :=
  let i := mapLeafIndex cfg H pk idx.r idx.p
  let i64 := UInt64.ofNat i
  let l₁ := recomputeSlot H pk.addr pk.r_fv i64 idx.s π₁.val π₁.inSib
  let l₂ := recomputeSlot H pk.addr pk.r_fv i64 idx.s π₂.val π₂.inSib
  if l₁ = l₂ ∧ π₁.path = π₂.path then
    extractInSlotCollision H pk.addr pk.r_fv i64 idx.s π₁.val π₂.val π₁.inSib π₂.inSib
  else
    extractMerkleCollision H pk.addr 0 i l₁ l₂ π₁.path π₂.path

private theorem verifyOpening_destruct {cfg : Params} {H : HashFn} {pk : PubKey}
    {idx : Index} {π : Proof}
    (hv : verifyOpening cfg H pk idx π = true) :
    pk.WellFormed cfg ∧
    idx.ValidFor pk ∧
    π.inSib.length = stepInDepth idx.s ∧
    π.path.length = (deriveTreeParams cfg pk.r_fv pk.r_lv).d ∧
    recomputeRoot H pk.addr (mapLeafIndex cfg H pk idx.r idx.p)
      (recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat (mapLeafIndex cfg H pk idx.r idx.p))
        idx.s π.val π.inSib)
      π.path = pk.root := by
  unfold verifyOpening at hv
  dsimp only at hv
  by_cases hwf : pk.WellFormed cfg
  · simp only [hwf, ↓reduceDIte] at hv
    by_cases hval : idx.ValidFor pk
    · simp only [hval, ↓reduceDIte] at hv
      by_cases hlen : (π.inSib.length == stepInDepth idx.s &&
          π.path.length == (deriveTreeParams cfg pk.r_fv pk.r_lv).d) = true
      · simp only [hlen, ↓reduceIte, decide_eq_true_eq] at hv
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hlen
        exact ⟨hwf, hval, hlen.1, hlen.2, hv⟩
      · have hfalse : (π.inSib.length == stepInDepth idx.s &&
            π.path.length == (deriveTreeParams cfg pk.r_fv pk.r_lv).d) = false :=
          Bool.eq_false_iff.mpr hlen
        simp [hfalse] at hv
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
  rcases verifyOpening_destruct hv₁ with ⟨_, _, hIn₁, hPath₁, hroot₁⟩
  rcases verifyOpening_destruct hv₂ with ⟨_, _, hIn₂, hPath₂, hroot₂⟩
  unfold extractOpeningCollision
  dsimp only
  generalize hi : mapLeafIndex cfg H pk idx.r idx.p = i at hroot₁ hroot₂ ⊢
  generalize hl₁ : recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat i) idx.s π₁.val π₁.inSib = l₁ at hroot₁ ⊢
  generalize hl₂ : recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat i) idx.s π₂.val π₂.inSib = l₂ at hroot₂ ⊢
  by_cases hsame : l₁ = l₂ ∧ π₁.path = π₂.path
  · simp only [hsame, and_self, ↓reduceIte]
    have hvs : π₁.val ≠ π₂.val ∨ π₁.inSib ≠ π₂.inSib := by
      by_cases hv : π₁.val = π₂.val
      · right
        intro hs
        apply hne
        cases π₁; cases π₂
        simp only [Proof.mk.injEq] at *
        exact ⟨hv, hs, hsame.2⟩
      · left; exact hv
    have hslotEq : recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat i) idx.s π₁.val π₁.inSib =
                   recomputeSlot H pk.addr pk.r_fv (UInt64.ofNat i) idx.s π₂.val π₂.inSib := by
      rw [hl₁, hl₂, hsame.1]
    exact extractInSlotCollision_spec H pk.addr pk.r_fv (UInt64.ofNat i) idx.s
      π₁.val π₂.val π₁.inSib π₂.inSib hIn₁ hIn₂ hvs hslotEq
  · simp only [hsame, ↓reduceIte]
    have hdiff : l₁ ≠ l₂ ∨ π₁.path ≠ π₂.path := by
      by_cases h : l₁ = l₂
      · right; intro hp; exact hsame ⟨h, hp⟩
      · left; exact h
    have hlen : π₁.path.length = π₂.path.length := by rw [hPath₁, hPath₂]
    have hroots : recomputeRootAux H pk.addr 0 i l₁ π₁.path =
                  recomputeRootAux H pk.addr 0 i l₂ π₂.path := by
      unfold recomputeRoot at hroot₁ hroot₂
      rw [hroot₁, hroot₂]
    exact extractMerkleCollision_spec H pk.addr 0 i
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
