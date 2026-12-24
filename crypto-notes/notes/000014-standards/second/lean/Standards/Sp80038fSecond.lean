import Standards.Modes

/-!
# SP 800-38F, Methods for Key Wrapping (December 2012), second text

In the notation of 4.4, `0^s` is `zeros s`, `[x]_s` is `binary x s`, `⊕` is `^^^` and
`||` is `++`. The KEK and the designated cipher function enter every algorithm together, as `CIPH_K` or its
inverse `CIPH'_K`.
-/
namespace Standards.Sp80038fSecond

/-! ## 4 Definitions and notation -/

/-- 4.1. -/
abbrev Block := Vector Bool 128
abbrev Semiblock := Vector Bool 64

/-- 4.3. -/
def ICV1 : Vector Bool 64 := bitsMsb 0xA6A6A6A6A6A6A6A6#64
def ICV2 : Vector Bool 32 := bitsMsb 0xA65959A6#32

/-! ## 5 Preliminaries -/

/-- Table 1: the bit lengths of `a` to `b` units of `unit` bits. -/
def Range (a b unit len : Nat) : Prop := unit ∣ len ∧ a * unit ≤ len ∧ len ≤ b * unit

def KW.Plaintext : Nat → Prop := Range 2 (2 ^ 54 - 1) 64
def KW.Ciphertext : Nat → Prop := Range 3 (2 ^ 54) 64
def KWP.Plaintext : Nat → Prop := Range 1 (2 ^ 32 - 1) 8
def KWP.Ciphertext : Nat → Prop := Range 2 (2 ^ 29) 64

/-- 5.3.2: a set of valid lengths, in bits, within an entry of Table 1. -/
structure ValidLengths (Limits : Nat → Prop) where
  valid : Nat → Prop
  within : ∀ {len}, valid len → Limits len

/-! ## 6 Specifications of KW and KWP -/

/-- 6.1: the bit lengths of the inputs of `W` and `W⁻¹`. -/
def Wrappable (len : Nat) : Prop := 64 ∣ len ∧ 3 ≤ len / 64 ∧ 6 * (len / 64 - 1) < 2 ^ 64

/-- Algorithm 1: `W(S)`. `R[0]` and `R[1]` are not used. -/
def W (CIPH_K : Block → Block) (S : Bits) (h : Wrappable len(S)) : Vector Bool len(S) := Id.run do
  let n := len(S) / 64
  have : len(S) = 64 * n ∧ 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := (by unfold Wrappable at h; omega)
  -- 1a.
  let s := 6 * (n - 1)
  -- 1b.
  let S (i : Nat) (h : 1 ≤ i ∧ i ≤ n := by bound) : Semiblock := block 64 S ⟨i - 1, by omega⟩
  -- 1c.
  let mut A := S 1
  -- 1d.
  let mut R : Vector Semiblock (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 2 n do
    R := R.set i (S i)
  for ⟨t, _⟩ in between 1 s do
    let (A', R') := (A, R)
    -- 2a.
    A := MSB 64 (CIPH_K (A' ++ R'[2])) ^^^ binary t 64
    -- 2b.
    for ⟨i, _⟩ in between 2 (n - 1) do
      R := R.set i R'[i + 1]
    -- 2c.
    R := R.set n (LSB 64 (CIPH_K (A' ++ R'[2])))
  -- 3a., 3b., 3c.
  return (A ++ (Vector.ofFn fun i : Fin (n - 1) => R[i.val + 2]).flatten).cast (by omega)

/-- Algorithm 2: `W⁻¹(C)`. `R[0]` and `R[1]` are not used. -/
def W' (CIPH'_K : Block → Block) (C : Bits) (h : Wrappable len(C)) : Vector Bool len(C) := Id.run do
  let n := len(C) / 64
  have : len(C) = 64 * n ∧ 3 ≤ n ∧ 6 * (n - 1) < 2 ^ 64 := (by unfold Wrappable at h; omega)
  -- 1a.
  let s := 6 * (n - 1)
  -- 1b.
  let C (i : Nat) (h : 1 ≤ i ∧ i ≤ n := by bound) : Semiblock := block 64 C ⟨i - 1, by omega⟩
  -- 1c.
  let mut A := C 1
  -- 1d.
  let mut R : Vector Semiblock (n + 1) := .replicate _ (zeros 64)
  for ⟨i, _⟩ in between 2 n do
    R := R.set i (C i)
  for ⟨t, _⟩ in (between 1 s).reverse do
    let (A', R') := (A, R)
    -- 2a.
    A := MSB 64 (CIPH'_K ((A' ^^^ binary t 64) ++ R'[n]))
    -- 2b.
    R := R.set 2 (LSB 64 (CIPH'_K ((A' ^^^ binary t 64) ++ R'[n])))
    -- 2c.
    for ⟨i, _⟩ in between 2 (n - 1) do
      R := R.set (i + 1) R'[i]
  -- 3a., 3b., 3c.
  return (A ++ (Vector.ofFn fun i : Fin (n - 1) => R[i.val + 2]).flatten).cast (by omega)

/-- Algorithm 3: `KW-AE(P)`. -/
def KW_AE (CIPH_K : Block → Block) (L : ValidLengths KW.Plaintext) (P : Bits) (h : L.valid len(P)) :
    Vector Bool (64 + len(P)) :=
  -- 1., 2.
  let S : Bits := ICV1 ++ P
  -- 3.
  (W CIPH_K S (by have := L.within h; simp [Wrappable, KW.Plaintext, Range, S] at *; omega)).cast (by simp [S])

/-- Algorithm 4: `KW-AD(C)`. FAIL is `none`. -/
def KW_AD (CIPH'_K : Block → Block) (L : ValidLengths KW.Ciphertext) (C : Bits) (h : L.valid len(C)) :
    Option (Vector Bool (64 * (len(C) / 64 - 1))) :=
  let n := len(C) / 64
  have : len(C) = 64 * n ∧ 3 ≤ n ∧ n ≤ 2 ^ 54 := by have := L.within h; unfold KW.Ciphertext Range at this; omega
  -- 1., 2.
  let S := W' CIPH'_K C (by unfold Wrappable; omega)
  -- 3.
  if MSB 64 S ≠ ICV1 then none else
  -- 4.
  some (LSB (64 * (n - 1)) S)

/-- Algorithm 5: `KWP-AE(P)`. -/
def KWP_AE (CIPH_K : Block → Block) (L : ValidLengths KWP.Plaintext) (P : Bits) (h : L.valid len(P)) :
    Vector Bool (64 + 64 * ceilDiv len(P) 64) :=
  have : 8 ∣ len(P) ∧ 1 ≤ len(P) / 8 ∧ len(P) / 8 < 2 ^ 32 := by
    have := L.within h; unfold KWP.Plaintext Range at this; omega
  -- 1., 2.
  let padlen := 8 * ceilDiv len(P) 64 - len(P) / 8
  -- 3.
  let PAD := zeros (8 * padlen)
  -- 4.
  let S : Bits := ICV2 ++ binary (len(P) / 8) 32 ++ P ++ PAD
  have length : len(S) = 64 + 64 * ceilDiv len(P) 64 := by simp +zetaDelta [ceilDiv]; omega
  -- 5.
  if h : len(P) ≤ 64 then
    (CIPH_K (first 128 S (by unfold ceilDiv at length; omega))).cast (by unfold ceilDiv; omega)
  else (W CIPH_K S (by unfold Wrappable ceilDiv at *; omega)).cast length

/-- Algorithm 6: `KWP-AD(C)`. FAIL is `none`. -/
def KWP_AD (CIPH'_K : Block → Block) (L : ValidLengths KWP.Ciphertext) (C : Bits) (h : L.valid len(C)) :
    Option Bits :=
  -- 1.
  let n := len(C) / 64
  have : len(C) = 64 * n ∧ 2 ≤ n ∧ n ≤ 2 ^ 29 := by have := L.within h; unfold KWP.Ciphertext Range at this; omega
  -- 2., 3.
  let S : Vector Bool len(C) :=
    if h : n = 2 then (CIPH'_K (first 128 C)).cast (by omega)
    else W' CIPH'_K C (by unfold Wrappable; omega)
  -- 4.
  if MSB 32 S ≠ ICV2 then none else
  -- 5.
  let Plen := int (LSB 32 (MSB 64 S))
  -- 6.
  let padlen : Int := 8 * (n - 1) - Plen
  -- 7.
  if h : padlen < 0 ∨ padlen > 7 then none else
  -- 8.
  if LSB (8 * padlen.toNat) S ≠ zeros (8 * padlen.toNat) then none else
  -- 9.
  some (MSB (8 * Plen) (LSB (64 * (n - 1)) S))

end Standards.Sp80038fSecond
