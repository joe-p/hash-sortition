/-!
# Domain Separation and Fixed-Length Encodings (`SECURITY.md` §1.2)

Defines the 32-byte primitives (`Digest`, `Address`, `Seed`, `MasterKey`),
big-endian integer encodings (`enc64`, `enc8`), all 8 `HS*` domain tags,
exact byte-length theorems (including the 111-byte single-block SHA-512/256
bound), prefix-freeness against every `HashID` in the pinned `go-algorand`,
full-tuple injectivity of all 8 hash input formats, and disjointness of the
8 domains (`HashInput.encode_injective`).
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

def tagHSsp : Bytes := asciiBytes "HSsp"
def tagHSsl : Bytes := asciiBytes "HSsl"
def tagHSin : Bytes := asciiBytes "HSin"
def tagHSnd : Bytes := asciiBytes "HSnd"
def tagHSpl : Bytes := asciiBytes "HSpl"
def tagHSso : Bytes := asciiBytes "HSso"
def tagHStb : Bytes := asciiBytes "HStb"
def tagHSsd : Bytes := asciiBytes "HSsd"

/-- The 8 `HS*` tags, listed as the very constants the message constructors
below use, so the registry theorems cannot drift from the constructors. -/
def allHSTags : List Bytes :=
  [ tagHSsp, tagHSsl, tagHSin, tagHSnd,
    tagHSpl, tagHSso, tagHStb, tagHSsd ]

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

/-- All 8 `HS*` tags are 4 bytes long. -/
theorem allHSTags_length_4 :
    allHSTags.all (fun t => t.length == 4) = true := by
  decide

/-- All 8 `HS*` tags are pairwise distinct (hence mutually prefix-free). -/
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

The two secret-bearing keygen domains (`HSsp`, `HSsl`) carry the key's first
valid round `fv = r_fv` next to the account address, so two registrations of
one account with different validity starts never share a tweak. `HSpl` hashes
the key's Merkle `root` so pool assignments are bound to the specific key
registration. -/

def msgHSsp (K : MasterKey) (I : Address) (fv i : UInt64) (s : UInt8) : Bytes :=
  tagHSsp ++ K.1 ++ I.1 ++ enc64 fv ++ enc64 i ++ enc8 s

def msgHSsl (I : Address) (fv i : UInt64) (s : UInt8) (val : Digest) : Bytes :=
  tagHSsl ++ I.1 ++ enc64 fv ++ enc64 i ++ enc8 s ++ val.1

def msgHSin (I : Address) (i : UInt64) (lvl pos : UInt8) (left right : Digest) : Bytes :=
  tagHSin ++ I.1 ++ enc64 i ++ enc8 lvl ++ enc8 pos ++ left.1 ++ right.1

def msgHSnd (I : Address) (lvl : UInt8) (pos : UInt64) (left right : Digest) : Bytes :=
  tagHSnd ++ I.1 ++ enc8 lvl ++ enc64 pos ++ left.1 ++ right.1

def msgHSpl (root : Digest) (r p : UInt64) : Bytes :=
  tagHSpl ++ root.1 ++ enc64 r ++ enc64 p

def msgHSso (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) : Bytes :=
  tagHSso ++ val.1 ++ I.1 ++ Q.1 ++ enc64 r ++ enc64 p ++ enc8 s

def msgHStb (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64) : Bytes :=
  tagHStb ++ val.1 ++ I.1 ++ Q.1 ++ enc64 r ++ enc64 p ++ enc8 s ++ enc64 iter

def msgHSsd (val : Digest) (I : Address) (Q : Seed) (r : UInt64) : Bytes :=
  tagHSsd ++ val.1 ++ I.1 ++ Q.1 ++ enc64 r

/-! ### Exact Byte-Length Theorems (matching `SECURITY.md` §1.2 table) -/

theorem msgHSsp_length (K : MasterKey) (I : Address) (fv i : UInt64) (s : UInt8) :
    (msgHSsp K I fv i s).length = 85 := by
  simp [msgHSsp, tagHSsp, asciiBytes, K.2, I.2]

theorem msgHSsl_length (I : Address) (fv i : UInt64) (s : UInt8) (val : Digest) :
    (msgHSsl I fv i s val).length = 85 := by
  simp [msgHSsl, tagHSsl, asciiBytes, I.2, val.2]

theorem msgHSin_length (I : Address) (i : UInt64) (lvl pos : UInt8) (left right : Digest) :
    (msgHSin I i lvl pos left right).length = 110 := by
  simp [msgHSin, tagHSin, asciiBytes, I.2, left.2, right.2]

theorem msgHSnd_length (I : Address) (lvl : UInt8) (pos : UInt64) (left right : Digest) :
    (msgHSnd I lvl pos left right).length = 109 := by
  simp [msgHSnd, tagHSnd, asciiBytes, I.2, left.2, right.2]

theorem msgHSpl_length (root : Digest) (r p : UInt64) :
    (msgHSpl root r p).length = 52 := by
  simp [msgHSpl, tagHSpl, asciiBytes, root.2]

theorem msgHSso_length (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) :
    (msgHSso val I Q r p s).length = 117 := by
  simp [msgHSso, tagHSso, asciiBytes, val.2, I.2, Q.2]

theorem msgHStb_length (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64) :
    (msgHStb val I Q r p s iter).length = 125 := by
  simp [msgHStb, tagHStb, asciiBytes, val.2, I.2, Q.2]

theorem msgHSsd_length (val : Digest) (I : Address) (Q : Seed) (r : UInt64) :
    (msgHSsd val I Q r).length = 108 := by
  simp [msgHSsd, tagHSsd, asciiBytes, val.2, I.2, Q.2]

/-- Every keygen, in-slot tree, outer Merkle tree, pool-mapping, and seed hash
fits inside a single 128-byte SHA-512/256 compression block (`≤ 111` bytes). -/
theorem keygen_hashes_single_block
    (K : MasterKey) (I : Address) (Q : Seed) (fv i r p pos64 : UInt64)
    (s lvl pos8 : UInt8) (a b : Digest) :
    (msgHSsp K I fv i s).length ≤ sha512_256SingleBlockMax ∧
    (msgHSsl I fv i s a).length ≤ sha512_256SingleBlockMax ∧
    (msgHSin I i lvl pos8 a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSnd I lvl pos64 a b).length ≤ sha512_256SingleBlockMax ∧
    (msgHSpl a r p).length ≤ sha512_256SingleBlockMax ∧
    (msgHSsd a I Q r).length ≤ sha512_256SingleBlockMax := by
  simp only [msgHSsp_length, msgHSsl_length, msgHSin_length, msgHSnd_length,
    msgHSpl_length, msgHSsd_length, sha512_256SingleBlockMax]
  omega

/-! ### Full Injectivity of Every Message Constructor

Each constructor is injective in its whole argument tuple: the encoded bytes
determine every field. Fields are peeled from the right, using that each has a
fixed length. -/

private theorem d32 {a b : BytesN 32} : a.1.length = b.1.length := by rw [a.2, b.2]

theorem msgHSsp_injective {K K' : MasterKey} {I I' : Address} {fv fv' i i' : UInt64}
    {s s' : UInt8} (h : msgHSsp K I fv i s = msgHSsp K' I' fv' i' s') :
    K = K' ∧ I = I' ∧ fv = fv' ∧ i = i' ∧ s = s' := by
  unfold msgHSsp at h
  have ⟨h, hs⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hK := List.append_cancel_left h
  exact ⟨Subtype.ext hK, Subtype.ext hI, enc64_inj hfv, enc64_inj hi, enc8_inj hs⟩

theorem msgHSsl_injective {I I' : Address} {fv fv' i i' : UInt64} {s s' : UInt8}
    {v v' : Digest} (h : msgHSsl I fv i s v = msgHSsl I' fv' i' s' v') :
    I = I' ∧ fv = fv' ∧ i = i' ∧ s = s' ∧ v = v' := by
  unfold msgHSsl at h
  have ⟨h, hv⟩ := List.append_inj' h d32
  have ⟨h, hs⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have ⟨h, hfv⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hfv, enc64_inj hi, enc8_inj hs, Subtype.ext hv⟩

theorem msgHSin_injective {I I' : Address} {i i' : UInt64} {lvl lvl' pos pos' : UInt8}
    {l l' r r' : Digest} (h : msgHSin I i lvl pos l r = msgHSin I' i' lvl' pos' l' r') :
    I = I' ∧ i = i' ∧ lvl = lvl' ∧ pos = pos' ∧ l = l' ∧ r = r' := by
  unfold msgHSin at h
  have ⟨h, hr⟩ := List.append_inj' h d32
  have ⟨h, hl⟩ := List.append_inj' h d32
  have ⟨h, hpos⟩ := List.append_inj' h (by simp)
  have ⟨h, hlvl⟩ := List.append_inj' h (by simp)
  have ⟨h, hi⟩ := List.append_inj' h (by simp)
  have hI := List.append_cancel_left h
  exact ⟨Subtype.ext hI, enc64_inj hi, enc8_inj hlvl, enc8_inj hpos,
    Subtype.ext hl, Subtype.ext hr⟩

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

theorem msgHSpl_injective {root root' : Digest} {r r' p p' : UInt64}
    (h : msgHSpl root r p = msgHSpl root' r' p') : root = root' ∧ r = r' ∧ p = p' := by
  unfold msgHSpl at h
  have ⟨h, hp⟩ := List.append_inj' h (by simp)
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have hroot := List.append_cancel_left h
  exact ⟨Subtype.ext hroot, enc64_inj hr, enc64_inj hp⟩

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

theorem msgHSsd_injective {v v' : Digest} {I I' : Address} {Q Q' : Seed} {r r' : UInt64}
    (h : msgHSsd v I Q r = msgHSsd v' I' Q' r') : v = v' ∧ I = I' ∧ Q = Q' ∧ r = r' := by
  unfold msgHSsd at h
  have ⟨h, hr⟩ := List.append_inj' h (by simp)
  have ⟨h, hQ⟩ := List.append_inj' h d32
  have ⟨h, hI⟩ := List.append_inj' h d32
  have hv := List.append_cancel_left h
  exact ⟨Subtype.ext hv, Subtype.ext hI, Subtype.ext hQ, enc64_inj hr⟩

/-! Payload-only corollaries used by the collision extractors. -/

theorem msgHSsl_inj {I : Address} {fv i : UInt64} {s : UInt8} {v₁ v₂ : Digest}
    (h : msgHSsl I fv i s v₁ = msgHSsl I fv i s v₂) : v₁ = v₂ :=
  (msgHSsl_injective h).2.2.2.2

theorem msgHSin_inj {I : Address} {i : UInt64} {lvl pos : UInt8} {l₁ l₂ r₁ r₂ : Digest}
    (h : msgHSin I i lvl pos l₁ r₁ = msgHSin I i lvl pos l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  (msgHSin_injective h).2.2.2.2

theorem msgHSnd_inj {I : Address} {lvl : UInt8} {pos : UInt64} {l₁ l₂ r₁ r₂ : Digest}
    (h : msgHSnd I lvl pos l₁ r₁ = msgHSnd I lvl pos l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  (msgHSnd_injective h).2.2.2

/-! ### One Injective Encoding for All 8 Domains

`HashInput` is the disjoint union of the 8 argument tuples and `encode` maps
each to its hash input. `HashInput.encode_injective` therefore states both
facts the ROM/QROM arguments use: a hash input determines its domain (inputs
from different domains never coincide) and, within a domain, every field. -/

inductive HashInput where
  | sp (K : MasterKey) (I : Address) (fv i : UInt64) (s : UInt8)
  | sl (I : Address) (fv i : UInt64) (s : UInt8) (val : Digest)
  | inNode (I : Address) (i : UInt64) (lvl pos : UInt8) (l r : Digest)
  | nd (I : Address) (lvl : UInt8) (pos : UInt64) (l r : Digest)
  | pl (root : Digest) (r p : UInt64)
  | so (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8)
  | tb (val : Digest) (I : Address) (Q : Seed) (r p : UInt64) (s : UInt8) (iter : UInt64)
  | sd (val : Digest) (I : Address) (Q : Seed) (r : UInt64)

def HashInput.tag : HashInput → Bytes
  | .sp ..     => tagHSsp
  | .sl ..     => tagHSsl
  | .inNode .. => tagHSin
  | .nd ..     => tagHSnd
  | .pl ..     => tagHSpl
  | .so ..     => tagHSso
  | .tb ..     => tagHStb
  | .sd ..     => tagHSsd

def HashInput.encode : HashInput → Bytes
  | .sp K I fv i s           => msgHSsp K I fv i s
  | .sl I fv i s val         => msgHSsl I fv i s val
  | .inNode I i lvl pos l r  => msgHSin I i lvl pos l r
  | .nd I lvl pos l r        => msgHSnd I lvl pos l r
  | .pl root r p             => msgHSpl root r p
  | .so v I Q r p s          => msgHSso v I Q r p s
  | .tb v I Q r p s it       => msgHStb v I Q r p s it
  | .sd v I Q r              => msgHSsd v I Q r

/-- The first four bytes of every hash input are its domain tag. -/
theorem HashInput.take_encode (x : HashInput) : x.encode.take 4 = x.tag := by
  cases x <;>
    simp only [HashInput.encode, HashInput.tag, msgHSsp, msgHSsl, msgHSin, msgHSnd,
      msgHSpl, msgHSso, msgHStb, msgHSsd, List.append_assoc] <;>
    exact List.take_left' rfl

/-- Inputs from different domains never coincide. -/
theorem HashInput.encode_ne_of_tag_ne {a b : HashInput} (h : a.tag ≠ b.tag) :
    a.encode ≠ b.encode := by
  intro he
  apply h
  rw [← HashInput.take_encode a, ← HashInput.take_encode b, he]

/-- Position of each domain in `allHSTags`. -/
def HashInput.code : HashInput → Nat
  | .sp ..     => 0
  | .sl ..     => 1
  | .inNode .. => 2
  | .nd ..     => 3
  | .pl ..     => 4
  | .so ..     => 5
  | .tb ..     => 6
  | .sd ..     => 7

theorem HashInput.idxOf_tag (x : HashInput) : allHSTags.idxOf x.tag = x.code := by
  cases x <;> simp only [HashInput.tag, HashInput.code] <;> decide

/-- The encoding is injective across all 8 domains and all fields. -/
theorem HashInput.encode_injective {a b : HashInput} (h : a.encode = b.encode) : a = b := by
  have ht : a.tag = b.tag := by
    rw [← HashInput.take_encode a, ← HashInput.take_encode b, h]
  have hc : a.code = b.code := by
    rw [← HashInput.idxOf_tag a, ← HashInput.idxOf_tag b, ht]
  cases a <;> cases b <;>
    first
      | (simp [HashInput.code] at hc; done)
      | skip
  case sp.sp =>
    rcases msgHSsp_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case sl.sl =>
    rcases msgHSsl_injective h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl
  case inNode.inNode =>
    rcases msgHSin_injective h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
