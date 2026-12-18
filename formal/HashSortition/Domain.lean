/-!
# Domain Separation and Fixed-Length Encodings (`SECURITY.md` §1.2)

Defines the 32-byte primitives (`Digest`, `Address`, `Seed`, `MasterKey`),
big-endian integer encodings (`enc64`, `enc8`), all 12 `HS*` domain tags,
exact byte-length theorems (including the 111-byte single-block SHA-512/256
bound), prefix-freeness against every `HashID` in the pinned `go-algorand`,
full-tuple injectivity of all 12 hash input formats, and disjointness of the
12 domains (`HashInput.encode_injective`).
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

/-- The 12 `HS*` tags, listed as the very constants the message constructors
below use, so the registry theorems cannot drift from the constructors. -/
def allHSTags : List Bytes :=
  [ tagHScp, tagHSfp, tagHSch, tagHSfl, tagHSf1, tagHSf2,
    tagHSsl, tagHSnd, tagHSpl, tagHSso, tagHStb, tagHSsd ]

/-- Every `HashID` constant in the pinned `go-algorand/protocol/hash.go`
(a superset of `algorand-specs/src/crypto/crypto-domain-separators.md`).
`formal/scripts/check-hashids.sh` (run by `mise run verify`) fails if this list
and `hash.go` differ. -/
def existingAlgorandHashIDs : List String :=
  [ "AS", "B256", "BH", "BR", "CR", "GE", "KP", "MA", "MB", "MX",
    "MsigProgram", "NIC", "NIR", "NIV", "NPR", "OA", "ORP", "OT1", "OT2",
    "PF", "PK", "PL", "PQA", "PQK", "PQProgram", "PS", "ProgData", "Program",
    "SD", "STIB", "SpecialAddr", "TE", "TG", "TL", "TX", "VO",
    "aB", "aD", "aO", "aP", "aS", "appID", "arc",
    "spc", "spm", "spp", "sps", "spv" ]

/-- All 12 `HS*` tags are 4 bytes long. -/
theorem allHSTags_length_4 :
    allHSTags.all (fun t => t.length == 4) = true := by
  decide

/-- All 12 `HS*` tags are pairwise distinct (hence mutually prefix-free). -/
theorem allHSTags_nodup : allHSTags.Nodup := by
  decide

/-- No `HS*` tag is a prefix of any existing Algorand `HashID`, and no existing
Algorand `HashID` is a prefix of any `HS*` tag. -/
theorem allHSTags_prefix_free_with_algorand :
    allHSTags.all (fun hs =>
      existingAlgorandHashIDs.all (fun ex =>
        !(hs.isPrefixOf (asciiBytes ex)) &&
        !((asciiBytes ex).isPrefixOf hs))) = true := by
  decide

/-! ### Fixed-Length Hash Message Constructors (`SECURITY.md` §1.2)

The four secret-bearing keygen domains (`HScp`, `HSfp`, `HSch`, `HSfl`) carry
the key's first valid round `fv = r_fv` next to the account address, so two
registrations of one account with different validity starts never share a
tweak. -/

def msgHScp (K : MasterKey) (I : Address) (fv i : UInt64) : Bytes :=
  tagHScp ++ K.1 ++ I.1 ++ enc64 fv ++ enc64 i

def msgHSfp (K : MasterKey) (I : Address) (fv i : UInt64) (j : UInt8) : Bytes :=
  tagHSfp ++ K.1 ++ I.1 ++ enc64 fv ++ enc64 i ++ enc8 j

def msgHSch (I : Address) (fv i : UInt64) (k : UInt8) (cNext : Digest) : Bytes :=
  tagHSch ++ I.1 ++ enc64 fv ++ enc64 i ++ enc8 k ++ cNext.1

def msgHSfl (I : Address) (fv i : UInt64) (j : UInt8) (fr : Digest) : Bytes :=
  tagHSfl ++ I.1 ++ enc64 fv ++ enc64 i ++ enc8 j ++ fr.1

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

theorem msgHScp_length (K : MasterKey) (I : Address) (fv i : UInt64) :
    (msgHScp K I fv i).length = 84 := by
  simp [msgHScp, tagHScp, asciiBytes, K.2, I.2]

theorem msgHSfp_length (K : MasterKey) (I : Address) (fv i : UInt64) (j : UInt8) :
    (msgHSfp K I fv i j).length = 85 := by
  simp [msgHSfp, tagHSfp, asciiBytes, K.2, I.2]

theorem msgHSch_length (I : Address) (fv i : UInt64) (k : UInt8) (cNext : Digest) :
    (msgHSch I fv i k cNext).length = 85 := by
  simp [msgHSch, tagHSch, asciiBytes, I.2, cNext.2]

theorem msgHSfl_length (I : Address) (fv i : UInt64) (j : UInt8) (fr : Digest) :
    (msgHSfl I fv i j fr).length = 85 := by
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
    (K : MasterKey) (I : Address) (fv i pos : UInt64) (k j lvl : UInt8) (a b : Digest) :
    (msgHScp K I fv i).length ≤ sha512_256SingleBlockMax ∧
    (msgHSfp K I fv i j).length ≤ sha512_256SingleBlockMax ∧
    (msgHSch I fv i k a).length ≤ sha512_256SingleBlockMax ∧
    (msgHSfl I fv i j a).length ≤ sha512_256SingleBlockMax ∧
    (msgHSf1 I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSf2 I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSsl I i a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSnd I lvl pos a b).length ≤ sha512_256SingleBlockMax := by
  simp only [msgHScp_length, msgHSfp_length, msgHSch_length, msgHSfl_length,
    msgHSf1_length, msgHSf2_length, msgHSsl_length, msgHSnd_length,
    sha512_256SingleBlockMax]
  omega

/-! ### Full Injectivity of Every Message Constructor

Each constructor is injective in its whole argument tuple: the encoded bytes
determine every field. Fields are peeled from the right, using that each has a
fixed length. -/

private theorem d32 {a b : BytesN 32} : a.1.length = b.1.length := by rw [a.2, b.2]

theorem msgHScp_injective {K K' : MasterKey} {I I' : Address} {fv fv' i i' : UInt64}
    (h : msgHScp K I fv i = msgHScp K' I' fv' i') :
    K = K' ∧ I = I' ∧ fv = fv' ∧ i = i' := by
  unfold msgHScp at h
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hK := List.append_cancel_left h
  exact ⟨Subtype.ext hK, Subtype.ext hI, enc64_inj hfv, enc64_inj hi⟩

theorem msgHSfp_injective {K K' : MasterKey} {I I' : Address} {fv fv' i i' : UInt64}
    {j j' : UInt8} (h : msgHSfp K I fv i j = msgHSfp K' I' fv' i' j') :
    K = K' ∧ I = I' ∧ fv = fv' ∧ i = i' ∧ j = j' := by
  unfold msgHSfp at h
  have ⟨h, hj⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hK := List.append_cancel_left h
  exact ⟨Subtype.ext hK, Subtype.ext hI, enc64_inj hfv, enc64_inj hi, enc8_inj hj⟩

theorem msgHSch_injective {I I' : Address} {fv fv' i i' : UInt64} {k k' : UInt8}
    {c c' : Digest} (h : msgHSch I fv i k c = msgHSch I' fv' i' k' c') :
    I = I' ∧ fv = fv' ∧ i = i' ∧ k = k' ∧ c = c' := by
  unfold msgHSch at h
  have ⟨h, hc⟩ := List.append_inj' h d32
  have ⟨h, hk⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hfv, enc64_inj hi, enc8_inj hk, Subtype.ext hc⟩

theorem msgHSfl_injective {I I' : Address} {fv fv' i i' : UInt64} {j j' : UInt8}
    {fr fr' : Digest} (h : msgHSfl I fv i j fr = msgHSfl I' fv' i' j' fr') :
    I = I' ∧ fv = fv' ∧ i = i' ∧ j = j' ∧ fr = fr' := by
  unfold msgHSfl at h
  have ⟨h, hc⟩ := List.append_inj' h d32
  have ⟨h, hj⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hfv, enc64_inj hi, enc8_inj hj, Subtype.ext hc⟩

private theorem two_digest_injective {tag : Bytes} {I I' : Address} {i i' : UInt64}
    {a a' b b' : Digest}
    (h : tag ++ I.1 ++ enc64 i ++ a.1 ++ b.1 = tag ++ I'.1 ++ enc64 i' ++ a'.1 ++ b'.1) :
    I = I' ∧ i = i' ∧ a = a' ∧ b = b' := by
  have ⟨h, hb⟩ := List.append_inj' h d32
  have ⟨h, ha⟩ := List.append_inj' h d32
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hi, Subtype.ext ha, Subtype.ext hb⟩

theorem msgHSf1_injective {I I' : Address} {i i' : UInt64} {a a' b b' : Digest}
    (h : msgHSf1 I i a b = msgHSf1 I' i' a' b') : I = I' ∧ i = i' ∧ a = a' ∧ b = b' :=
  two_digest_injective h

theorem msgHSf2_injective {I I' : Address} {i i' : UInt64} {a a' b b' : Digest}
    (h : msgHSf2 I i a b = msgHSf2 I' i' a' b') : I = I' ∧ i = i' ∧ a = a' ∧ b = b' :=
  two_digest_injective h

theorem msgHSsl_injective {I I' : Address} {i i' : UInt64} {a a' b b' : Digest}
    (h : msgHSsl I i a b = msgHSsl I' i' a' b') : I = I' ∧ i = i' ∧ a = a' ∧ b = b' :=
  two_digest_injective h

theorem msgHSnd_injective {I I' : Address} {lvl lvl' : UInt8} {pos pos' : UInt64}
    {l l' r r' : Digest} (h : msgHSnd I lvl pos l r = msgHSnd I' lvl' pos' l' r') :
    I = I' ∧ lvl = lvl' ∧ pos = pos' ∧ l = l' ∧ r = r' := by
  unfold msgHSnd at h
  have ⟨h, hr⟩ := List.append_inj' h d32
  have ⟨h, hl⟩ := List.append_inj' h d32
  have ⟨h, hpos⟩ := List.append_inj' h (by simp)
  have ⟨h, hlvl⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc8_inj hlvl, enc64_inj hpos, Subtype.ext hl, Subtype.ext hr⟩

theorem msgHSpl_injective {I I' : Address} {r r' p p' : UInt64}
    (h : msgHSpl I r p = msgHSpl I' r' p') : I = I' ∧ r = r' ∧ p = p' := by
  unfold msgHSpl at h
  have ⟨h, hp⟩ := List.append_inj' h (by simp)
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hr, enc64_inj hp⟩

theorem msgHSso_injective {v v' : Digest} {I I' : Address} {Q Q' : Seed}
    {r r' p p' : UInt64} {s s' : UInt8}
    (h : msgHSso v I Q r p s = msgHSso v' I' Q' r' p' s') :
    v = v' ∧ I = I' ∧ Q = Q' ∧ r = r' ∧ p = p' ∧ s = s' := by
  unfold msgHSso at h
  have ⟨h, hs⟩ := List.append_inj' h (by simp)
  have ⟨h, hp⟩ := List.append_inj' h (by simp)
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have ⟨h, hQ⟩ := List.append_inj' h d32
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hv := List.append_cancel_left h
  exact ⟨Subtype.ext hv, Subtype.ext hI, Subtype.ext hQ, enc64_inj hr, enc64_inj hp,
    enc8_inj hs⟩

theorem msgHStb_injective {v v' : Digest} {I I' : Address} {Q Q' : Seed}
    {r r' p p' : UInt64} {s s' : UInt8} {it it' : UInt64}
    (h : msgHStb v I Q r p s it = msgHStb v' I' Q' r' p' s' it') :
    v = v' ∧ I = I' ∧ Q = Q' ∧ r = r' ∧ p = p' ∧ s = s' ∧ it = it' := by
  unfold msgHStb at h
  have ⟨h, hit⟩ := List.append_inj' h (by simp)
  have ⟨h, hs⟩ := List.append_inj' h (by simp)
  have ⟨h, hp⟩ := List.append_inj' h (by simp)
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have ⟨h, hQ⟩ := List.append_inj' h d32
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hv := List.append_cancel_left h
  exact ⟨Subtype.ext hv, Subtype.ext hI, Subtype.ext hQ, enc64_inj hr, enc64_inj hp,
    enc8_inj hs, enc64_inj hit⟩

theorem msgHSsd_injective {c c' : Digest} {I I' : Address} {Q Q' : Seed} {r r' : UInt64}
    (h : msgHSsd c I Q r = msgHSsd c' I' Q' r') : c = c' ∧ I = I' ∧ Q = Q' ∧ r = r' := by
  unfold msgHSsd at h
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have ⟨h, hQ⟩ := List.append_inj' h d32
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hc := List.append_cancel_left h
  exact ⟨Subtype.ext hc, Subtype.ext hI, Subtype.ext hQ, enc64_inj hr⟩

/-! Payload-only corollaries used by the collision extractors. -/

theorem msgHSch_inj {I : Address} {fv i : UInt64} {k : UInt8} {c₁ c₂ : Digest}
    (h : msgHSch I fv i k c₁ = msgHSch I fv i k c₂) : c₁ = c₂ :=
  (msgHSch_injective h).2.2.2.2

theorem msgHSfl_inj {I : Address} {fv i : UInt64} {j : UInt8} {fr₁ fr₂ : Digest}
    (h : msgHSfl I fv i j fr₁ = msgHSfl I fv i j fr₂) : fr₁ = fr₂ :=
  (msgHSfl_injective h).2.2.2.2

theorem msgHSf1_inj {I : Address} {i : UInt64} {r₁ r₂ d₁ d₂ : Digest}
    (h : msgHSf1 I i r₁ d₁ = msgHSf1 I i r₂ d₂) : r₁ = r₂ ∧ d₁ = d₂ :=
  (msgHSf1_injective h).2.2

theorem msgHSf2_inj {I : Address} {i : UInt64} {l₁ l₂ f₁ f₂ : Digest}
    (h : msgHSf2 I i l₁ f₁ = msgHSf2 I i l₂ f₂) : l₁ = l₂ ∧ f₁ = f₂ :=
  (msgHSf2_injective h).2.2

theorem msgHSsl_inj {I : Address} {i : UInt64} {c₁ c₂ f₁ f₂ : Digest}
    (h : msgHSsl I i c₁ f₁ = msgHSsl I i c₂ f₂) : c₁ = c₂ ∧ f₁ = f₂ :=
  (msgHSsl_injective h).2.2

theorem msgHSnd_inj {I : Address} {lvl : UInt8} {pos : UInt64} {l₁ l₂ r₁ r₂ : Digest}
    (h : msgHSnd I lvl pos l₁ r₁ = msgHSnd I lvl pos l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  (msgHSnd_injective h).2.2.2

/-! ### One Injective Encoding for All 12 Domains

`HashInput` is the disjoint union of the 12 argument tuples and `encode` maps
each to its hash input. `HashInput.encode_injective` therefore states both
facts the ROM/QROM arguments use: a hash input determines its domain (inputs
from different domains never coincide) and, within a domain, every field. -/

inductive HashInput where
  | cp (K : MasterKey) (I : Address) (fv i : UInt64)
  | fp (K : MasterKey) (I : Address) (fv i : UInt64) (j : UInt8)
  | ch (I : Address) (fv i : UInt64) (k : UInt8) (c : Digest)
  | fl (I : Address) (fv i : UInt64) (j : UInt8) (fr : Digest)
  | f1 (I : Address) (i : UInt64) (a b : Digest)
  | f2 (I : Address) (i : UInt64) (a b : Digest)
  | sl (I : Address) (i : UInt64) (a b : Digest)
  | nd (I : Address) (lvl : UInt8) (pos : UInt64) (l r : Digest)
  | pl (I : Address) (r p : UInt64)
  | so (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8)
  | tb (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64)
  | sd (c1 : Digest) (I : Address) (Q : Seed) (r : UInt64)

def HashInput.tag : HashInput → Bytes
  | .cp .. => tagHScp | .fp .. => tagHSfp | .ch .. => tagHSch | .fl .. => tagHSfl
  | .f1 .. => tagHSf1 | .f2 .. => tagHSf2 | .sl .. => tagHSsl | .nd .. => tagHSnd
  | .pl .. => tagHSpl | .so .. => tagHSso | .tb .. => tagHStb | .sd .. => tagHSsd

def HashInput.encode : HashInput → Bytes
  | .cp K I fv i => msgHScp K I fv i
  | .fp K I fv i j => msgHSfp K I fv i j
  | .ch I fv i k c => msgHSch I fv i k c
  | .fl I fv i j fr => msgHSfl I fv i j fr
  | .f1 I i a b => msgHSf1 I i a b
  | .f2 I i a b => msgHSf2 I i a b
  | .sl I i a b => msgHSsl I i a b
  | .nd I lvl pos l r => msgHSnd I lvl pos l r
  | .pl I r p => msgHSpl I r p
  | .so v I Q r p s => msgHSso v I Q r p s
  | .tb v I Q r p s it => msgHStb v I Q r p s it
  | .sd c I Q r => msgHSsd c I Q r

/-- The first four bytes of every hash input are its domain tag. -/
theorem HashInput.take_encode (x : HashInput) : x.encode.take 4 = x.tag := by
  cases x <;>
    simp only [HashInput.encode, HashInput.tag, msgHScp, msgHSfp, msgHSch, msgHSfl,
      msgHSf1, msgHSf2, msgHSsl, msgHSnd, msgHSpl, msgHSso, msgHStb, msgHSsd,
      List.append_assoc] <;>
    exact List.take_left' rfl

/-- Inputs from different domains never coincide. -/
theorem HashInput.encode_ne_of_tag_ne {a b : HashInput} (h : a.tag ≠ b.tag) :
    a.encode ≠ b.encode := by
  intro he
  apply h
  rw [← HashInput.take_encode a, ← HashInput.take_encode b, he]

/-- Position of each domain in `allHSTags`. -/
def HashInput.code : HashInput → Nat
  | .cp .. => 0 | .fp .. => 1 | .ch .. => 2 | .fl .. => 3
  | .f1 .. => 4 | .f2 .. => 5 | .sl .. => 6 | .nd .. => 7
  | .pl .. => 8 | .so .. => 9 | .tb .. => 10 | .sd .. => 11

theorem HashInput.idxOf_tag (x : HashInput) : allHSTags.idxOf x.tag = x.code := by
  cases x <;> simp only [HashInput.tag, HashInput.code] <;> decide

/-- The encoding is injective across all 12 domains and all fields. -/
theorem HashInput.encode_injective {a b : HashInput} (h : a.encode = b.encode) : a = b := by
  have ht : a.tag = b.tag := by
    rw [← HashInput.take_encode a, ← HashInput.take_encode b, h]
  have hc : a.code = b.code := by
    rw [← HashInput.idxOf_tag a, ← HashInput.idxOf_tag b, ht]
  cases a <;> cases b <;>
    first
      | (simp [HashInput.code] at hc; done)
      | skip
  case cp.cp =>
    rcases msgHScp_injective h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case fp.fp =>
    rcases msgHSfp_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case ch.ch =>
    rcases msgHSch_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case fl.fl =>
    rcases msgHSfl_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case f1.f1 =>
    rcases msgHSf1_injective h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case f2.f2 =>
    rcases msgHSf2_injective h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case sl.sl =>
    rcases msgHSsl_injective h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  case nd.nd =>
    rcases msgHSnd_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case pl.pl =>
    rcases msgHSpl_injective h with ⟨rfl, rfl, rfl⟩
    rfl
  case so.so =>
    rcases msgHSso_injective h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case tb.tb =>
    rcases msgHStb_injective h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case sd.sd =>
    rcases msgHSsd_injective h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

end HashSortition
