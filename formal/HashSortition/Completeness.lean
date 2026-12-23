import HashSortition.Spec

/-!
# Proposition 1: Perfect Completeness (`SECURITY.md` §3.1)

Proves that for every well-formed key `(pk, sk) = KeyGen(I, r_fv, r_lv)`,
every valid index `idx`, and every seed `Q`, `Verify(pk, idx, Q, Eval(sk, pk, idx, Q)) = true`.
-/

namespace HashSortition

private theorem nat_xor_one_of_even {n : Nat} (h : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero]
    have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  | succ k =>
    have h1 : Nat.testBit 1 (k + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt : 1 < 2 ^ (k + 1) := by
        calc 1 < 2 ^ 1 := by omega
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.div_eq_of_lt hlt]
      rfl
    rw [h1, Bool.xor_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : (n + 1) / 2 ^ (k + 1) = n / 2 ^ (k + 1) := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have : (n + 1) / 2 = n / 2 := by omega
      rw [this]
    rw [hdiv]

private theorem nat_xor_one_of_odd {n : Nat} (h : n % 2 = 1) : n ^^^ 1 = n - 1 := by
  have heven : (n - 1) % 2 = 0 := by omega
  have h1 := nat_xor_one_of_even heven
  have h2 : n - 1 + 1 = n := by omega
  rw [h2] at h1
  calc n ^^^ 1 = ((n - 1) ^^^ 1) ^^^ 1 := by rw [h1]
    _ = (n - 1) ^^^ (1 ^^^ 1) := Nat.xor_assoc _ _ _
    _ = n - 1 := by simp

theorem recomputeSlotAux_inSlotPathAux
    (H : HashFn) (I : Address) (i : UInt64) (stepLf : Step → Digest)
    (lvl pos : Nat)
    (hanc : ∀ k, 1 ≤ k → k ≤ lvl → lvl - k < 9 ∧ leafAt? (lvl - k) (pos / 2 ^ k) = none) :
    recomputeSlotAux H I i lvl pos
      (inSlotNode H I i stepLf lvl pos)
      (inSlotPathAux H I i stepLf lvl pos) =
    inSlotNode H I i stepLf 0 (pos / 2 ^ lvl) := by
  induction lvl generalizing pos with
  | zero =>
    simp [recomputeSlotAux, inSlotPathAux]
  | succ lvl ih =>
    simp only [inSlotPathAux, recomputeSlotAux]
    have ⟨hlvl, hnot⟩ := hanc 1 (by omega) (by omega)
    have hlvl' : lvl < 9 := by omega
    have hnot' : leafAt? lvl (pos / 2) = none := by
      simpa only [Nat.add_sub_cancel, Nat.pow_one] using hnot
    have hstep :
        H (msgHSin I i (UInt8.ofNat lvl) (UInt8.ofNat (pos / 2))
          (if (pos % 2 == 0) = true then
            (inSlotNode H I i stepLf (lvl + 1) pos,
             inSlotNode H I i stepLf (lvl + 1) (pos ^^^ 1))
          else
            (inSlotNode H I i stepLf (lvl + 1) (pos ^^^ 1),
             inSlotNode H I i stepLf (lvl + 1) pos)).1
          (if (pos % 2 == 0) = true then
            (inSlotNode H I i stepLf (lvl + 1) pos,
             inSlotNode H I i stepLf (lvl + 1) (pos ^^^ 1))
          else
            (inSlotNode H I i stepLf (lvl + 1) (pos ^^^ 1),
             inSlotNode H I i stepLf (lvl + 1) pos)).2) =
        inSlotNode H I i stepLf lvl (pos / 2) := by
      rw [inSlotNode_internal H I i stepLf hlvl' hnot']
      by_cases hmod : pos % 2 = 0
      · have hcond : (pos % 2 == 0) = true := by simp [hmod]
        simp only [hcond, ↓reduceIte]
        have hxor : pos ^^^ 1 = pos + 1 := nat_xor_one_of_even hmod
        have hl : 2 * (pos / 2) = pos := by omega
        simp only [hl, hxor]
      · have hodd : pos % 2 = 1 := by omega
        have hcond : (pos % 2 == 0) = false := by simp [hodd]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hxor : pos ^^^ 1 = pos - 1 := nat_xor_one_of_odd hodd
        have hl : 2 * (pos / 2) = pos - 1 := by omega
        have hr : pos - 1 + 1 = pos := by omega
        simp only [hxor, hl, hr]
    rw [hstep]
    have hanc' : ∀ k, 1 ≤ k → k ≤ lvl →
        lvl - k < 9 ∧ leafAt? (lvl - k) ((pos / 2) / 2 ^ k) = none := by
      intro k hk1 hkle
      have h := hanc (k + 1) (by omega) (by omega)
      have hsub : lvl + 1 - (k + 1) = lvl - k := by omega
      have hdiv : pos / 2 ^ (k + 1) = (pos / 2) / 2 ^ k := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hsub, hdiv] at h
      exact h
    rw [ih (pos / 2) hanc']
    have hdiv : (pos / 2) / 2 ^ lvl = pos / 2 ^ (lvl + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv]

/-- Recomputing the slot root from `(val, inSlotPath)` recovers `slotLeaf` for
every valid step `s`. -/
theorem recomputeSlot_inSlotPath (H : HashFn) (K : MasterKey) (I : Address)
    (fv : UInt64) (i : Nat) (s : Step) :
    let i64 := UInt64.ofNat i
    recomputeSlot H I fv i64 s
      (stepSecret H K I fv i64 s)
      (inSlotPath H I i64 (stepLeaf H K I fv i64) s) =
    slotLeaf H K I fv i := by
  dsimp only
  unfold recomputeSlot inSlotPath slotLeaf
  have hleaf : H (msgHSsl I fv (UInt64.ofNat i) s.toUInt8 (stepSecret H K I fv (UInt64.ofNat i) s)) =
      inSlotNode H I (UInt64.ofNat i) (stepLeaf H K I fv (UInt64.ofNat i))
        (stepInDepth s) (stepInPos s) := by
    rw [inSlotNode_leaf]
    rfl
  rw [hleaf]
  rw [recomputeSlotAux_inSlotPathAux H I (UInt64.ofNat i) (stepLeaf H K I fv (UInt64.ofNat i))
    (stepInDepth s) (stepInPos s) (fun k hk1 hkle => ancestor_not_leaf s hk1 hkle)]
  rw [Nat.div_eq_of_lt (stepInPos_lt_two_pow_depth s)]

theorem recomputeRootAux_merklePathAux (H : HashFn) (I : Address) (leaf : Nat → Digest)
    (baseLvl cur rem : Nat) :
    recomputeRootAux H I baseLvl cur
      (merkleNode H I leaf baseLvl cur)
      (merklePathAux H I leaf baseLvl cur rem) =
    merkleNode H I leaf (baseLvl + rem) (cur / 2 ^ rem) := by
  induction rem generalizing baseLvl cur with
  | zero =>
    simp [recomputeRootAux, merklePathAux]
  | succ rem ih =>
    simp only [merklePathAux, recomputeRootAux]
    have hstep :
        H (msgHSnd I (UInt8.ofNat (baseLvl + 1)) (UInt64.ofNat (cur / 2))
          (if (cur % 2 == 0) = true then
            (merkleNode H I leaf baseLvl cur, merkleNode H I leaf baseLvl (cur ^^^ 1))
          else
            (merkleNode H I leaf baseLvl (cur ^^^ 1), merkleNode H I leaf baseLvl cur)).1
          (if (cur % 2 == 0) = true then
            (merkleNode H I leaf baseLvl cur, merkleNode H I leaf baseLvl (cur ^^^ 1))
          else
            (merkleNode H I leaf baseLvl (cur ^^^ 1), merkleNode H I leaf baseLvl cur)).2) =
        merkleNode H I leaf (baseLvl + 1) (cur / 2) := by
      by_cases hmod : cur % 2 = 0
      · have hcond : (cur % 2 == 0) = true := by simp [hmod]
        simp only [hcond, ↓reduceIte]
        have hxor : cur ^^^ 1 = cur + 1 := nat_xor_one_of_even hmod
        have hl : 2 * (cur / 2) = cur := by omega
        simp only [merkleNode, hl, hxor]
      · have hodd : cur % 2 = 1 := by omega
        have hcond : (cur % 2 == 0) = false := by simp [hodd]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hxor : cur ^^^ 1 = cur - 1 := nat_xor_one_of_odd hodd
        have hl : 2 * (cur / 2) = cur - 1 := by omega
        have hr : cur - 1 + 1 = cur := by omega
        simp only [merkleNode, hxor, hl, hr]
    rw [hstep, ih (baseLvl + 1) (cur / 2)]
    have hlvl : baseLvl + 1 + rem = baseLvl + (rem + 1) := by omega
    have hdiv : cur / 2 / 2 ^ rem = cur / 2 ^ (rem + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hlvl, hdiv]

/-- **Proposition 1 (Perfect Completeness, `SECURITY.md` §3.1).**
For every valid key generated by `KeyGen`, every valid logical index `idx`, and
every seed `Q`, `Verify` accepts the output `(y, π)` produced by `Eval`. -/
theorem proposition1_completeness
    (cfg : Params) (H : HashFn) (K : MasterKey) (I : Address)
    (r_fv r_lv : UInt64) (idx : Index) (Q : Seed)
    (hwf : (keyGen cfg H K I r_fv r_lv).1.WellFormed cfg)
    (hval : idx.ValidFor (keyGen cfg H K I r_fv r_lv).1) :
    let (pk, sk) := keyGen cfg H K I r_fv r_lv
    let (y, π) := eval cfg H sk pk idx Q
    verify cfg H pk idx Q y π = true := by
  dsimp only
  have hsk : (keyGen cfg H K I r_fv r_lv).2 = K := rfl
  rw [hsk]
  generalize hpk : (keyGen cfg H K I r_fv r_lv).1 = pk at hwf hval ⊢
  unfold verify verifyOpening
  simp only [hwf, hval, ↓reduceDIte]
  have hInLen : (eval cfg H K pk idx Q).2.inSib.length = stepInDepth idx.s := by
    simp [eval, inSlotPath_length]
  have hPathLen : (eval cfg H K pk idx Q).2.path.length = (deriveTreeParams cfg pk.r_fv pk.r_lv).d := by
    simp [eval, merklePath_length]
  have hLenB : ((eval cfg H K pk idx Q).2.inSib.length == stepInDepth idx.s &&
      (eval cfg H K pk idx Q).2.path.length == (deriveTreeParams cfg pk.r_fv pk.r_lv).d) = true := by
    simp [hInLen, hPathLen]
  simp only [hLenB, ↓reduceIte]
  have hslot : recomputeSlot H pk.addr pk.r_fv
      (UInt64.ofNat (mapLeafIndex cfg H pk idx.r idx.p)) idx.s
      (eval cfg H K pk idx Q).2.val (eval cfg H K pk idx Q).2.inSib =
      slotLeaf H K pk.addr pk.r_fv (mapLeafIndex cfg H pk idx.r idx.p) := by
    exact recomputeSlot_inSlotPath H K pk.addr pk.r_fv (mapLeafIndex cfg H pk idx.r idx.p) idx.s
  rw [hslot]
  have hlt : mapLeafIndex cfg H pk idx.r idx.p < 2 ^ (deriveTreeParams cfg pk.r_fv pk.r_lv).d :=
    mapLeafIndex_lt_numLeaves cfg H pk hval
  have hroot : recomputeRoot H pk.addr (mapLeafIndex cfg H pk idx.r idx.p)
      (slotLeaf H K pk.addr pk.r_fv (mapLeafIndex cfg H pk idx.r idx.p))
      (eval cfg H K pk idx Q).2.path = pk.root := by
    have hpath : (eval cfg H K pk idx Q).2.path =
        merklePath H pk.addr (slotLeaf H K pk.addr pk.r_fv) (deriveTreeParams cfg pk.r_fv pk.r_lv).d
          (mapLeafIndex cfg H pk idx.r idx.p) := rfl
    rw [hpath, recomputeRoot, merklePath]
    have hrec := recomputeRootAux_merklePathAux H pk.addr (slotLeaf H K pk.addr pk.r_fv)
      0 (mapLeafIndex cfg H pk idx.r idx.p) (deriveTreeParams cfg pk.r_fv pk.r_lv).d
    have hbase : merkleNode H pk.addr (slotLeaf H K pk.addr pk.r_fv) 0 (mapLeafIndex cfg H pk idx.r idx.p) =
        slotLeaf H K pk.addr pk.r_fv (mapLeafIndex cfg H pk idx.r idx.p) := rfl
    rw [hbase] at hrec
    rw [hrec, Nat.zero_add, Nat.div_eq_of_lt hlt, ← hpk]
    rfl
  have hy : (eval cfg H K pk idx Q).1 =
      H (msgHSso (eval cfg H K pk idx Q).2.val pk.addr Q idx.r idx.p idx.s.toUInt8) := rfl
  simp [hroot, hy]

/-- Completeness for the checked key generator: whenever `keyGen?` returns a
key, every valid index verifies. -/
theorem proposition1_completeness_checked
    (cfg : Params) (H : HashFn) (K : MasterKey) (I : Address)
    (r_fv r_lv : UInt64) (idx : Index) (Q : Seed) (out : PubKey × MasterKey)
    (hgen : keyGen? cfg H K I r_fv r_lv = some out)
    (hval : idx.ValidFor out.1) :
    verify cfg H out.1 idx Q (eval cfg H out.2 out.1 idx Q).1
      (eval cfg H out.2 out.1 idx Q).2 = true := by
  have ⟨hout, hwf⟩ := keyGen?_eq_some hgen
  subst hout
  exact proposition1_completeness cfg H K I r_fv r_lv idx Q hwf hval

end HashSortition
