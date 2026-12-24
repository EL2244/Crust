import Standards.Modes

/-!
# SP 800-38C, the CCM mode for authentication and confidentiality (May 2004), second text

In the notation of 4.2.2, `[x]_s` is `binary x s`, `⊕` is `^^^`, `||` is `++` and
`⌈x / 128⌉` is `ceilDiv x 128`. The block cipher and the key enter together, as the function `CIPH_K`.
-/
namespace Standards.Sp80038cSecond

/-! ## 5 Preliminaries -/

/-- 5.1. -/
abbrev Block := Vector Bool 128

/-- 5.4: the blocks `B_0, …, B_r`. -/
structure Formatted where
  r : Nat
  B : Vector Block (r + 1)

/-- 5.4: a formatting function and a counter generation function, for MACs of `Tlen` bits. `counters N m` is
`Ctr_0, …, Ctr_m`, or `none` if the function has no such blocks, which does not happen for valid data. -/
structure Functions (Tlen : Nat) where
  validTlen : 32 ≤ Tlen ∧ Tlen ≤ 128
  validN : Bits → Bool
  validA : Bits → Bool
  validP : Bits → Bool
  format : (N A P : Bits) → validN N ∧ validA A ∧ validP P → Formatted
  counters : (N : Bits) → (m : Nat) → Option (Vector Block (m + 1))
  enough : ∀ N P, validN N → validP P → (counters N (ceilDiv len(P) 128)).isSome

variable {Tlen : Nat}

/-- 5.2: counter blocks differ within an invocation, and between invocations, which have different nonces. -/
def Functions.DistinctCounters (F : Functions Tlen) : Prop :=
  ∀ N m Ctr N' m' Ctr', F.counters N m = some Ctr → F.counters N' m' = some Ctr' →
    ∀ (i : Fin (m + 1)) (j : Fin (m' + 1)), Ctr[i] = Ctr'[j] → N = N' ∧ i.val = j.val

/-- 5.4, property 1. -/
def Functions.DeterminesNonce (F : Functions Tlen) : Prop :=
  ∀ N A P h N' A' P' h', (F.format N A P h).B[0] = (F.format N' A' P' h').B[0] → N = N'

/-- 5.4, property 2. -/
def Functions.DeterminesData (F : Functions Tlen) : Prop :=
  ∀ N A P h A' P' h', (A, P) ≠ (A', P') →
    ∃ (i : Nat) (_ : i ≤ (F.format N A P h).r) (_ : i ≤ (F.format N A' P' h').r),
      (F.format N A P h).B[i] ≠ (F.format N A' P' h').B[i]

/-- 5.4, property 3. -/
def Functions.AvoidsCounters (F : Functions Tlen) : Prop :=
  ∀ N A P h N' m Ctr, F.counters N' m = some Ctr → (F.format N A P h).B[0] ∉ Ctr

/-! ## 6 CCM specification -/

/-- 6.1. -/
def generationEncryption (CIPH_K : Block → Block) (F : Functions Tlen) (N : Bits) {Plen : Nat}
    (P : Vector Bool Plen) (A : Bits) (h : F.validN N ∧ F.validA A ∧ F.validP P) :
    Vector Bool (Plen + Tlen) := Id.run do
  have := F.validTlen
  -- 1.
  let ⟨r, B⟩ := F.format N A P h
  -- 2.
  let mut Y := CIPH_K B[0]
  -- 3.
  for ⟨i, _⟩ in between 1 r do
    Y := CIPH_K (B[i] ^^^ Y)
  -- 4.
  let T := MSB Tlen Y
  -- 5.
  let m := ceilDiv Plen 128
  let Ctr := (F.counters N m).get (by have := F.enough N P h.1 h.2.2; rwa [Vector.length_toList] at this)
  -- 6.
  let S_ : Vector Block (m + 1) := .ofFn fun j => CIPH_K Ctr[j]
  -- 7.
  let S := (Vector.ofFn fun j : Fin m => S_[j.val + 1]).flatten
  -- 8.
  return (P ^^^ MSB Plen S (by simpa using le_ceilDiv_mul Plen 128)) ++ (T ^^^ MSB Tlen S_[0])

/-- 6.2. INVALID is `none`. -/
def decryptionVerification (CIPH_K : Block → Block) (F : Functions Tlen) (N A : Bits) {Clen : Nat}
    (C : Vector Bool Clen) : Option (Vector Bool (Clen - Tlen)) := do
  have := F.validTlen
  -- 1.
  if _ : Clen < Tlen then none else
  -- 2.
  let m := ceilDiv (Clen - Tlen) 128
  let Ctr ← F.counters N m
  -- 3.
  let S_ : Vector Block (m + 1) := .ofFn fun j => CIPH_K Ctr[j]
  -- 4.
  let S := (Vector.ofFn fun j : Fin m => S_[j.val + 1]).flatten
  -- 5.
  let P := MSB (Clen - Tlen) C ^^^ MSB (Clen - Tlen) S (by simpa using le_ceilDiv_mul (Clen - Tlen) 128)
  -- 6.
  let T := LSB Tlen C ^^^ MSB Tlen S_[0]
  -- 7.
  if h : ¬(F.validN N ∧ F.validA A ∧ F.validP P) then none else
  let ⟨r, B⟩ := F.format N A P (Decidable.not_not.1 h)
  -- 8.
  let mut Y := CIPH_K B[0]
  -- 9.
  for ⟨i, _⟩ in between 1 r do
    Y := CIPH_K (B[i] ^^^ Y)
  -- 10.
  if T ≠ MSB Tlen Y then none else return P

/-! ## Appendix A: a formatting and counter generation function -/

namespace A

/-- A.1: the conditions on the octet lengths of `T`, `Q` and `N`. -/
class Lengths (t q n : Nat) : Prop where
  t_mem : t ∈ [4, 6, 8, 10, 12, 14, 16]
  q_mem : q ∈ [2, 3, 4, 5, 6, 7, 8]
  n_mem : n ∈ [7, 8, 9, 10, 11, 12, 13]
  sum : n + q = 15

/-- What the encodings need of A.1. -/
theorem Lengths.bounds (t q n : Nat) [L : Lengths t q n] : 4 ≤ t ∧ t ≤ 16 ∧ 2 ≤ q ∧ q ≤ 8 ∧ n + q = 15 := by
  have := L.t_mem; have := L.q_mem; have := L.sum; simp at *; omega

/-- A.1: the octet length of a string. -/
abbrev octets (X : Bits) : Nat := len(X) / 8

/-- A.1: the conditions on the input strings. -/
abbrev ValidN (n : Nat) (N : Bits) : Prop := 8 ∣ len(N) ∧ octets N = n
abbrev ValidA (A : Bits) : Prop := 8 ∣ len(A) ∧ octets A < 2 ^ 64
abbrev ValidP (q : Nat) (P : Bits) : Prop := 8 ∣ len(P) ∧ octets P < 2 ^ (8 * q)

variable (t q n : Nat) [Lengths t q n]

/-- Table 1. -/
def flagsB₀ (a : Nat) : Vector Bool 8 :=
  have := Lengths.bounds t q n
  let Reserved : Bool := 0
  let Adata : Bool := if a = 0 then 0 else 1
  #v[Reserved, Adata] ++ binary ((t - 2) / 2) 3 ++ binary (q - 1) 3

/-- Table 2. -/
def B₀ (N : Bits) (a p : Nat) (h : ValidN n N ∧ p < 2 ^ (8 * q)) : Block :=
  have := Lengths.bounds t q n
  let Q := binary p (8 * q)
  first 128 (flagsB₀ t q n a ++ N ++ Q)

/-- A.2.2: the encoding of `a`. -/
def encode (a : Nat) (h : 0 < a ∧ a < 2 ^ 64 := by bound) : Bits :=
  if _ : a < 2 ^ 16 - 2 ^ 8 then binary a 16
  else if _ : a < 2 ^ 32 then binary 0xff 8 ++ binary 0xfe 8 ++ binary a 32
  else binary 0xff 8 ++ binary 0xff 8 ++ binary a 64

/-- A.2.2, A.2.3: the blocks of `X` followed by the fewest zeros that complete a block. -/
def partition (X : Bits) : Vector Block (ceilDiv len(X) 128) :=
  let padded : Bits := X ++ zeros (128 * ceilDiv len(X) 128 - len(X))
  .ofFn fun i => block 128 padded ⟨i, by have := i.isLt; simp [padded, ceilDiv] at *; omega⟩

/-- A.2.2: the blocks `B_1, …, B_u`. -/
def formatA (A : Bits) (h : ValidA A) : List Block :=
  let a := octets A
  if _ : a = 0 then [] else partition (encode a ++ A)

/-- A.2. -/
def format (N A P : Bits) (h : ValidN n N ∧ ValidA A ∧ ValidP q P) : Formatted :=
  let Bs := formatA A h.2.1
  let u := Bs.length
  let r := u + ceilDiv (octets P) 16
  ⟨r, first (r + 1) (B₀ t q n N (octets A) (octets P) (by bound) :: Bs ++ partition P)
    (by have := h.2.2.1; simp [r, u, octets]; simp only [ceilDiv]; omega)⟩

/-- Table 4. -/
def flagsCtr : Vector Bool 8 :=
  have := Lengths.bounds t q n
  let Reserved : Bool := 0
  #v[Reserved, Reserved, 0, 0, 0] ++ binary (q - 1) 3

/-- Table 3. -/
def Ctr (N : Bits) (i : Nat) (h : ValidN n N ∧ i < 2 ^ (8 * q)) : Block :=
  have := Lengths.bounds t q n
  first 128 (flagsCtr t q n ++ N ++ binary i (8 * q))

/-- A.3. -/
def counters (N : Bits) (m : Nat) : Option (Vector Block (m + 1)) :=
  if h : ValidN n N ∧ m < 2 ^ (8 * q) then some (.ofFn fun i => Ctr t q n N i (by bound)) else none

/-- A. -/
def functions : Functions (8 * t) where
  validTlen := by have := Lengths.bounds t q n; omega
  validN N := ValidN n N
  validA A := ValidA A
  validP P := ValidP q P
  format N A P h := format t q n N A P (by simpa only [decide_eq_true_eq] using h)
  counters := counters t q n
  enough N P hN hP := by
    simp only [decide_eq_true_eq] at hN hP
    have : ceilDiv len(P) 128 ≤ octets P := ceilDiv_le (by simp only [octets, ValidP] at *; omega)
    simp only [counters, Option.isSome_dite]; exact ⟨hN, by omega⟩

end A

end Standards.Sp80038cSecond
