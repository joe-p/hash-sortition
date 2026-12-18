import HashSortition

/-!
# Cross-implementation vectors from the Lean definitions

Evaluates `keyGen`, `eval`, `tieBreak` and `seedOut` from `Spec.lean` with a toy
hash and tiny parameters, and prints the results. `ref/lean_test.go` runs the Go
reference implementation with the same toy hash and compares.

The toy hash (FNV-1a based) is not cryptographic. It exists only so that the
Lean definitions, which are generic in `H`, can be executed.
-/

open HashSortition

def fnvPrime : UInt64 := 0x100000001b3

def toyHash : HashFn := fun bs =>
  let h := bs.foldl (fun (h : UInt64) b => (h ^^^ b.toUInt64) * fnvPrime) 0xcbf29ce484222325
  let h1 := (h ^^^ 1) * fnvPrime
  let h2 := (h1 ^^^ 2) * fnvPrime
  let h3 := (h2 ^^^ 3) * fnvPrime
  let h4 := (h3 ^^^ 4) * fnvPrime
  ⟨enc64 h1 ++ enc64 h2 ++ enc64 h3 ++ enc64 h4, by simp⟩

def toyParams : Params where
  P     := 2
  rho   := 6
  M_min := 4
  R_max := 16
  hP    := by omega
  hrho  := by omega
  hMmin := by omega
  hRmax := by omega
  hdMax := by decide

/-- 32 bytes `base, base+1, …`. -/
def ramp (base : Nat) : BytesN 32 :=
  ⟨(List.range 32).map (fun i => UInt8.ofNat (base + i)), by simp⟩

def mkStep (n : Nat) : Step :=
  if h : n < 39 then .ord ⟨n, h⟩
  else if n = 253 then .fr .late
  else if n = 254 then .fr .redo
  else .fr .down

/-- In-slot siblings in the canonical wire order of `SPEC.md` §4.5. -/
def sibFields : InSlotSib → List Digest
  | .ord frRoot => [frRoot]
  | .late f1 c0 => [f1, c0]
  | .redo flDown flLate c0 => [flDown, flLate, c0]
  | .down flRedo flLate c0 => [flRedo, flLate, c0]

/-- Canonical credential bytes `val ‖ sib_in ‖ path`. -/
def encodeProof (π : Proof) : Bytes :=
  π.val.1 ++ (sibFields π.sib).flatMap (·.1) ++ π.path.flatMap (·.1)

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

def hex (bs : Bytes) : String :=
  String.ofList (bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def cases : List (Nat × Nat × Nat) :=
  [ (10, 0, 0), (10, 0, 1), (12, 1, 2), (14, 1, 38),
    (11, 0, 253), (11, 0, 254), (13, 1, 255),
    (12, 2, 3), (12, 7, 254), (14, 1099511627776, 0) ]

def main : IO Unit := do
  let K := ramp 1
  let I := ramp 160
  let Q := ramp 48
  let (pk, sk) := keyGen toyParams toyHash K I 10 14
  let tp := deriveTreeParams toyParams 10 14
  IO.println s!"d {tp.d}"
  IO.println s!"M {tp.M}"
  IO.println s!"root {hex pk.root.1}"
  for (r, p, s) in cases do
    let idx : Index := ⟨UInt64.ofNat r, UInt64.ofNat p, mkStep s⟩
    let (y, π) := eval toyParams toyHash sk pk idx Q
    let ok := verify toyParams toyHash pk idx Q y π
    IO.println s!"case {r} {p} {s}"
    IO.println s!"leaf {(mapSlot toyParams toyHash pk idx).1}"
    IO.println s!"y {hex y.1}"
    IO.println s!"cred {hex (encodeProof π)}"
    IO.println s!"tiebreak {hex (tieBreak toyHash π.val I Q idx 3).1}"
    IO.println s!"seedout {hex (seedOut toyHash π.val I Q idx.r).1}"
    IO.println s!"verify {ok}"
