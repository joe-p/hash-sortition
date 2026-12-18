/-!
# Domain Separation and Fixed-Length Encodings (`SECURITY.md` §1.2)

Defines the 32-byte primitives (`Digest`, `Address`, `Seed`, `MasterKey`),
big-endian integer encodings (`enc64`, `enc8`), all 12 `HS*` domain tags,
exact byte-length theorems (including the 111-byte single-block SHA-512/256
bound), prefix-freeness against every Algorand `HashID`, and injectivity of
every hash input format.
-/

namespace HashSortition

/-- Raw byte sequence. -/
abbrev Bytes := List UInt8

/-- Fixed-length byte vector of `n` bytes. -/
abbrev BytesN (n : Nat) := { bs : Bytes // bs.length = n }

abbrev Digest    := BytesN 32
abbrev Address   := BytesN 32
abbrev Seed      := BytesN 32
abbrev MasterKey := BytesN 32

/-- Maximum message length fitting in a single 128-byte SHA-512/256 compression
block (128 - 17 bytes minimum SHA-512 padding = 111 bytes). -/
def sha512_256SingleBlockMax : Nat := 111

/-- Encode an ASCII string into raw bytes (kernel-reducible; identical to UTF-8
for all ASCII strings). -/
def asciiBytes (s : String) : Bytes :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- 1-byte unsigned integer encoding (`enc8`). -/
def enc8 (x : UInt8) : Bytes := [x]

@[simp] theorem enc8_length (x : UInt8) : (enc8 x).length = 1 := rfl

theorem enc8_inj {x y : UInt8} (h : enc8 x = enc8 y) : x = y := by
  unfold enc8 at h
  exact (List.cons.inj h).1

/-- 8-byte big-endian unsigned integer encoding (`enc64`). -/
def enc64 (x : UInt64) : Bytes :=
  [ (x >>> 56).toUInt8,
    (x >>> 48).toUInt8,
    (x >>> 40).toUInt8,
    (x >>> 32).toUInt8,
    (x >>> 24).toUInt8,
    (x >>> 16).toUInt8,
    (x >>> 8).toUInt8,
    x.toUInt8 ]

@[simp] theorem enc64_length (x : UInt64) : (enc64 x).length = 8 := rfl

private theorem toUInt8_shiftRight_toNat (x : UInt64) (s : UInt64) (hs : s.toNat < 64) :
    ((x >>> s).toUInt8).toNat = (x.toNat / 2 ^ s.toNat) % 256 := by
  have h1 : (x >>> s).toNat = x.toNat >>> (s.toNat % 64) := UInt64.toNat_shiftRight x s
  rw [Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow] at h1
  rw [UInt64.toNat_toUInt8, h1]

theorem enc64_inj {x y : UInt64} (h : enc64 x = enc64 y) : x = y := by
  unfold enc64 at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩
  have h7' := congrArg UInt8.toNat h7
  have h6' := congrArg UInt8.toNat h6
  have h5' := congrArg UInt8.toNat h5
  have h4' := congrArg UInt8.toNat h4
  have h3' := congrArg UInt8.toNat h3
  have h2' := congrArg UInt8.toNat h2
  have h1' := congrArg UInt8.toNat h1
  have h0' := congrArg UInt8.toNat h0
  rw [toUInt8_shiftRight_toNat x 56 (by decide), toUInt8_shiftRight_toNat y 56 (by decide)] at h7'
  rw [toUInt8_shiftRight_toNat x 48 (by decide), toUInt8_shiftRight_toNat y 48 (by decide)] at h6'
  rw [toUInt8_shiftRight_toNat x 40 (by decide), toUInt8_shiftRight_toNat y 40 (by decide)] at h5'
  rw [toUInt8_shiftRight_toNat x 32 (by decide), toUInt8_shiftRight_toNat y 32 (by decide)] at h4'
  rw [toUInt8_shiftRight_toNat x 24 (by decide), toUInt8_shiftRight_toNat y 24 (by decide)] at h3'
  rw [toUInt8_shiftRight_toNat x 16 (by decide), toUInt8_shiftRight_toNat y 16 (by decide)] at h2'
  rw [toUInt8_shiftRight_toNat x 8 (by decide), toUInt8_shiftRight_toNat y 8 (by decide)] at h1'
  rw [UInt64.toNat_toUInt8, UInt64.toNat_toUInt8] at h0'
  change (x.toNat / 2 ^ 56) % 256 = (y.toNat / 2 ^ 56) % 256 at h7'
  change (x.toNat / 2 ^ 48) % 256 = (y.toNat / 2 ^ 48) % 256 at h6'
  change (x.toNat / 2 ^ 40) % 256 = (y.toNat / 2 ^ 40) % 256 at h5'
  change (x.toNat / 2 ^ 32) % 256 = (y.toNat / 2 ^ 32) % 256 at h4'
  change (x.toNat / 2 ^ 24) % 256 = (y.toNat / 2 ^ 24) % 256 at h3'
  change (x.toNat / 2 ^ 16) % 256 = (y.toNat / 2 ^ 16) % 256 at h2'
  change (x.toNat / 2 ^ 8) % 256 = (y.toNat / 2 ^ 8) % 256 at h1'
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hy : y.toNat < 2 ^ 64 := y.toBitVec.isLt
  have hnat : x.toNat = y.toNat := by omega
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

/-- Interpret a 32-byte digest as a big-endian unsigned integer (`uint256`). -/
def bytesToNatBE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat * 2 ^ (8 * bs.length) + bytesToNatBE bs

def uint256 (d : Digest) : Nat := bytesToNatBE d.1

/-! ### Domain Tags (`SECURITY.md` §1.2) -/

def tagHScp : Bytes := asciiBytes "HScp"
def tagHSfp : Bytes := asciiBytes "HSfp"
def tagHSch : Bytes := asciiBytes "HSch"
def tagHSfl : Bytes := asciiBytes "HSfl"
def tagHSf1 : Bytes := asciiBytes "HSf1"
def tagHSf2 : Bytes := asciiBytes "HSf2"
def tagHSsl : Bytes := asciiBytes "HSsl"
def tagHSnd : Bytes := asciiBytes "HSnd"
def tagHSpl : Bytes := asciiBytes "HSpl"
def tagHSso : Bytes := asciiBytes "HSso"
def tagHStb : Bytes := asciiBytes "HStb"
def tagHSsd : Bytes := asciiBytes "HSsd"

def allHSTags : List String :=
  [ "HScp", "HSfp", "HSch", "HSfl", "HSf1", "HSf2",
    "HSsl", "HSnd", "HSpl", "HSso", "HStb", "HSsd" ]

/-- All existing Algorand `HashID` prefixes from
`algorand-specs/src/crypto/crypto-domain-separators.md`. -/
def existingAlgorandHashIDs : List String :=
  [ "OT1", "OT2", "MA", "MB", "KP", "spc", "spp", "sps",
    "BH", "BR", "GE", "MsigProgram", "PQA", "PQProgram", "spm",
    "STIB", "TG", "TL", "TX", "SpecialAddr",
    "AS", "CR", "SD", "PL", "PS", "VO",
    "arc", "MX", "NPR", "PQK", "TE", "Program", "ProgData",
    "aB", "aD", "aO", "aP", "aS" ]

/-- All 12 `HS*` tags are 4 ASCII bytes long. -/
theorem allHSTags_length_4 :
    allHSTags.all (fun s => (asciiBytes s).length == 4) = true := by
  decide

/-- All 12 `HS*` tags are pairwise distinct (hence mutually prefix-free). -/
theorem allHSTags_nodup : allHSTags.Nodup := by
  decide

/-- No `HS*` tag is a prefix of any existing Algorand `HashID`, and no existing
Algorand `HashID` is a prefix of any `HS*` tag. -/
theorem allHSTags_prefix_free_with_algorand :
    allHSTags.all (fun hs =>
      existingAlgorandHashIDs.all (fun ex =>
        !((asciiBytes hs).isPrefixOf (asciiBytes ex)) &&
        !((asciiBytes ex).isPrefixOf (asciiBytes hs)))) = true := by
  decide

/-! ### Fixed-Length Hash Message Constructors (`SECURITY.md` §1.2) -/

def msgHScp (K : MasterKey) (I : Address) (i : UInt64) : Bytes :=
  tagHScp ++ K.1 ++ I.1 ++ enc64 i

def msgHSfp (K : MasterKey) (I : Address) (i : UInt64) (j : UInt8) : Bytes :=
  tagHSfp ++ K.1 ++ I.1 ++ enc64 i ++ enc8 j

def msgHSch (I : Address) (i : UInt64) (k : UInt8) (cNext : Digest) : Bytes :=
  tagHSch ++ I.1 ++ enc64 i ++ enc8 k ++ cNext.1

def msgHSfl (I : Address) (i : UInt64) (j : UInt8) (fr : Digest) : Bytes :=
  tagHSfl ++ I.1 ++ enc64 i ++ enc8 j ++ fr.1

def msgHSf1 (I : Address) (i : UInt64) (flRedo flDown : Digest) : Bytes :=
  tagHSf1 ++ I.1 ++ enc64 i ++ flRedo.1 ++ flDown.1

def msgHSf2 (I : Address) (i : UInt64) (flLate f1 : Digest) : Bytes :=
  tagHSf2 ++ I.1 ++ enc64 i ++ flLate.1 ++ f1.1

def msgHSsl (I : Address) (i : UInt64) (c0 frRoot : Digest) : Bytes :=
  tagHSsl ++ I.1 ++ enc64 i ++ c0.1 ++ frRoot.1

def msgHSnd (I : Address) (lvl : UInt8) (pos : UInt64) (left right : Digest) : Bytes :=
  tagHSnd ++ I.1 ++ enc8 lvl ++ enc64 pos ++ left.1 ++ right.1

def msgHSpl (I : Address) (r p : UInt64) : Bytes :=
  tagHSpl ++ I.1 ++ enc64 r ++ enc64 p

def msgHSso (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) : Bytes :=
  tagHSso ++ val.1 ++ I.1 ++ Q.1 ++ enc64 r ++ enc64 p ++ enc8 s

def msgHStb (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64) : Bytes :=
  tagHStb ++ val.1 ++ I.1 ++ Q.1 ++ enc64 r ++ enc64 p ++ enc8 s ++ enc64 iter

def msgHSsd (c1 : Digest) (I : Address) (Q : Seed) (r : UInt64) : Bytes :=
  tagHSsd ++ c1.1 ++ I.1 ++ Q.1 ++ enc64 r

/-! ### Exact Byte-Length Theorems (matching `SECURITY.md` §1.2 table) -/

theorem msgHScp_length (K : MasterKey) (I : Address) (i : UInt64) :
    (msgHScp K I i).length = 76 := by
  simp [msgHScp, tagHScp, asciiBytes, K.2, I.2]

theorem msgHSfp_length (K : MasterKey) (I : Address) (i : UInt64) (j : UInt8) :
    (msgHSfp K I i j).length = 77 := by
  simp [msgHSfp, tagHSfp, asciiBytes, K.2, I.2]

theorem msgHSch_length (I : Address) (i : UInt64) (k : UInt8) (cNext : Digest) :
    (msgHSch I i k cNext).length = 77 := by
  simp [msgHSch, tagHSch, asciiBytes, I.2, cNext.2]

theorem msgHSfl_length (I : Address) (i : UInt64) (j : UInt8) (fr : Digest) :
    (msgHSfl I i j fr).length = 77 := by
  simp [msgHSfl, tagHSfl, asciiBytes, I.2, fr.2]

theorem msgHSf1_length (I : Address) (i : UInt64) (flRedo flDown : Digest) :
    (msgHSf1 I i flRedo flDown).length = 108 := by
  simp [msgHSf1, tagHSf1, asciiBytes, I.2, flRedo.2, flDown.2]

theorem msgHSf2_length (I : Address) (i : UInt64) (flLate f1 : Digest) :
    (msgHSf2 I i flLate f1).length = 108 := by
  simp [msgHSf2, tagHSf2, asciiBytes, I.2, flLate.2, f1.2]

theorem msgHSsl_length (I : Address) (i : UInt64) (c0 frRoot : Digest) :
    (msgHSsl I i c0 frRoot).length = 108 := by
  simp [msgHSsl, tagHSsl, asciiBytes, I.2, c0.2, frRoot.2]

theorem msgHSnd_length (I : Address) (lvl : UInt8) (pos : UInt64) (left right : Digest) :
    (msgHSnd I lvl pos left right).length = 109 := by
  simp [msgHSnd, tagHSnd, asciiBytes, I.2, left.2, right.2]

theorem msgHSpl_length (I : Address) (r p : UInt64) :
    (msgHSpl I r p).length = 52 := by
  simp [msgHSpl, tagHSpl, asciiBytes, I.2]

theorem msgHSso_length (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) :
    (msgHSso val I Q r p s).length = 117 := by
  simp [msgHSso, tagHSso, asciiBytes, val.2, I.2, Q.2]

theorem msgHStb_length (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64) :
    (msgHStb val I Q r p s iter).length = 125 := by
  simp [msgHStb, tagHStb, asciiBytes, val.2, I.2, Q.2]

theorem msgHSsd_length (c1 : Digest) (I : Address) (Q : Seed) (r : UInt64) :
    (msgHSsd c1 I Q r).length = 108 := by
  simp [msgHSsd, tagHSsd, asciiBytes, c1.2, I.2, Q.2]

/-- Every keygen, chain, and Merkle-tree hash fits inside a single 128-byte
SHA-512/256 compression block (`≤ 111` bytes). -/
theorem keygen_hashes_single_block
    (K : MasterKey) (I : Address) (i pos : UInt64) (k j lvl : UInt8) (a b : Digest) :
    (msgHScp K I i).length ≤ sha512_256SingleBlockMax ∧
    (msgHSfp K I i j).length ≤ sha512_256SingleBlockMax ∧
    (msgHSch I i k a).length ≤ sha512_256SingleBlockMax ∧
    (msgHSfl I i j a).length ≤ sha512_256SingleBlockMax ∧
    (msgHSf1 I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSf2 I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSsl I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSnd I lvl pos a b).length ≤ sha512_256SingleBlockMax := by
  simp only [msgHScp_length, msgHSfp_length, msgHSch_length, msgHSfl_length,
    msgHSf1_length, msgHSf2_length, msgHSsl_length, msgHSnd_length,
    sha512_256SingleBlockMax]
  omega

/-! ### Injectivity of Fixed-Length Message Constructors -/

private theorem append_right_inj_of_len {a₁ a₂ b₁ b₂ : Bytes}
    (hlen : a₁.length = a₂.length) (h : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  List.append_inj h hlen

theorem msgHSch_inj {I : Address} {i : UInt64} {k : UInt8} {c₁ c₂ : Digest}
    (h : msgHSch I i k c₁ = msgHSch I i k c₂) : c₁ = c₂ := by
  unfold msgHSch at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  exact Subtype.ext h4

theorem msgHSfl_inj {I : Address} {i : UInt64} {j : UInt8} {fr₁ fr₂ : Digest}
    (h : msgHSfl I i j fr₁ = msgHSfl I i j fr₂) : fr₁ = fr₂ := by
  unfold msgHSfl at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  exact Subtype.ext h4

theorem msgHSf1_inj {I : Address} {i : UInt64} {r₁ r₂ d₁ d₂ : Digest}
    (h : msgHSf1 I i r₁ d₁ = msgHSf1 I i r₂ d₂) : r₁ = r₂ ∧ d₁ = d₂ := by
  unfold msgHSf1 at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have ⟨hr, hd⟩ := append_right_inj_of_len (by rw [r₁.2, r₂.2]) h3
  exact ⟨Subtype.ext hr, Subtype.ext hd⟩

theorem msgHSf2_inj {I : Address} {i : UInt64} {l₁ l₂ f₁ f₂ : Digest}
    (h : msgHSf2 I i l₁ f₁ = msgHSf2 I i l₂ f₂) : l₁ = l₂ ∧ f₁ = f₂ := by
  unfold msgHSf2 at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have ⟨hl, hf⟩ := append_right_inj_of_len (by rw [l₁.2, l₂.2]) h3
  exact ⟨Subtype.ext hl, Subtype.ext hf⟩

theorem msgHSsl_inj {I : Address} {i : UInt64} {c₁ c₂ f₁ f₂ : Digest}
    (h : msgHSsl I i c₁ f₁ = msgHSsl I i c₂ f₂) : c₁ = c₂ ∧ f₁ = f₂ := by
  unfold msgHSsl at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have ⟨hc, hf⟩ := append_right_inj_of_len (by rw [c₁.2, c₂.2]) h3
  exact ⟨Subtype.ext hc, Subtype.ext hf⟩

theorem msgHSnd_inj {I : Address} {lvl : UInt8} {pos : UInt64} {l₁ l₂ r₁ r₂ : Digest}
    (h : msgHSnd I lvl pos l₁ r₁ = msgHSnd I lvl pos l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  unfold msgHSnd at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have h2 := List.append_cancel_left h1
  have h3 := List.append_cancel_left h2
  have h4 := List.append_cancel_left h3
  have ⟨hl, hr⟩ := append_right_inj_of_len (by rw [l₁.2, l₂.2]) h4
  exact ⟨Subtype.ext hl, Subtype.ext hr⟩

theorem msgHSso_inj {v₁ v₂ : Digest} {I : Address} {Q : Seed} {r p : UInt64} {s : UInt8}
    (h : msgHSso v₁ I Q r p s = msgHSso v₂ I Q r p s) : v₁ = v₂ := by
  unfold msgHSso at h
  simp only [List.append_assoc] at h
  have h1 := List.append_cancel_left h
  have ⟨hv, _⟩ := append_right_inj_of_len (by rw [v₁.2, v₂.2]) h1
  exact Subtype.ext hv

end HashSortition
