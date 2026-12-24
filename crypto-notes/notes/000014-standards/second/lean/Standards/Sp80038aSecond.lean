import Standards.Modes

/-!
# SP 800-38A, Block Cipher Modes of Operation (December 2001), second text

This text has the CBC mode, which the addendum builds on, the CFB mode and the counter blocks of Appendix B.
In the notation of 4.2.2, `|` is `++` and `⊕` is `^^^`. `[x]_m` is `binary x m`.
The block cipher and the key enter together, as the function `CIPH_K` or its inverse `CIPH_K'`. A sequence
`X_1, …, X_n` is a vector whose entry `j - 1` is `X_j`.
-/
namespace Standards.Sp80038aSecond

/-- 4.1: a data block of `b` bits, and a data segment of `s` bits. -/
abbrev Block (b : Nat) := Vector Bool b
abbrev Segment (s : Nat) := Vector Bool s

variable {b s m n : Nat}

/-! ## 6 Block cipher modes of operation -/

/-- 6.2: CBC encryption. Ciphertext blocks are zero until they are set. -/
def CBC_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Vector (Block b) n)
    (_h : 1 ≤ n := by bound) : Vector (Block b) n := Id.run do
  let mut C : Vector (Block b) n := .replicate n (zeros b)
  for ⟨j, _⟩ in between 1 n do
    C := C.set (j - 1) (if j = 1 then CIPH_K (P[0] ^^^ IV) else CIPH_K (P[j - 1] ^^^ C[j - 2]))
  return C

/-- 6.2: CBC decryption. -/
def CBC_Decrypt (CIPH_K' : Block b → Block b) (IV : Block b) (C : Vector (Block b) n)
    (_h : 1 ≤ n := by bound) : Vector (Block b) n :=
  .ofFn fun i =>
    let j := i.val + 1
    if j = 1 then CIPH_K' C[0] ^^^ IV else CIPH_K' C[j - 1] ^^^ C[j - 2]

/-- 6.3: CFB encryption. `I` holds the latest input block, and ciphertext segments are zero until they are set. -/
def CFB_Encrypt (CIPH_K : Block b → Block b) (IV : Block b) (P : Vector (Segment s) n)
    (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b := by bound) : Vector (Segment s) n := Id.run do
  let mut I := IV
  let mut C : Vector (Segment s) n := .replicate n (zeros s)
  for ⟨j, _⟩ in between 1 n do
    if 2 ≤ j then I := (LSB (b - s) I ++ C[j - 2]).cast (by omega)
    let O := CIPH_K I
    C := C.set (j - 1) (P[j - 1] ^^^ MSB s O)
  return C

/-- 6.3: CFB decryption, in the same form. -/
def CFB_Decrypt (CIPH_K : Block b → Block b) (IV : Block b) (C : Vector (Segment s) n)
    (h : 1 ≤ n ∧ 1 ≤ s ∧ s ≤ b := by bound) : Vector (Segment s) n := Id.run do
  let mut I := IV
  let mut P : Vector (Segment s) n := .replicate n (zeros s)
  for ⟨j, _⟩ in between 1 n do
    if 2 ≤ j then I := (LSB (b - s) I ++ C[j - 2]).cast (by omega)
    let O := CIPH_K I
    P := P.set (j - 1) (C[j - 1] ^^^ MSB s O)
  return P

/-! ## Appendix B Generation of counter blocks -/

/-- B.1: the standard incrementing function on strings of `m` bits. -/
def increment (X : Vector Bool m) : Vector Bool m :=
  let x := int X
  binary ((x + 1) mod 2 ^ m) m (Fin.isLt _)

/-- B.1: the set of `m` bits of a block to be incremented, as their positions from the left in increasing order. -/
structure Part (b m : Nat) where
  position : Vector (Fin b) m
  increasing : ∀ (i j : Fin m), i < j → position[i] < position[j]
  positive : 1 ≤ m

/-- B.1: the `m` least significant bits, as in the example. The entire block is the case `m = b`. -/
def Part.least (m : Nat) (h : 1 ≤ m ∧ m ≤ b := by bound) : Part b m where
  position := .ofFn fun i => ⟨b - m + i, by omega⟩
  increasing := by simp [Fin.lt_def]
  positive := h.1

/-- B.1: the standard incrementing function applied to a part of a block. -/
def Part.increment (part : Part b m) (T : Block b) : Block b := Id.run do
  let X := Sp80038aSecond.increment (part.position.map fun p => T[p])
  let mut T := T
  for i in List.finRange m do
    T := T.set part.position[i] X[i]
  return T

/-- B.1: the counter blocks `T_1, …, T_n` that an incrementing function derives from `T_1`. -/
def counters (incrementing : Block b → Block b) (T₁ : Block b) (n : Nat) (_h : 1 ≤ n := by bound) :
    Vector (Block b) n := Id.run do
  let mut T := Vector.replicate n T₁
  for ⟨j, _⟩ in between 2 n do
    T := T.set (j - 1) (incrementing T[j - 2])
  return T

/-- B.2, the first approach: the initial counter block of the message after one with the counter blocks `T`. -/
def nextInitial (part : Part b m) (T : Vector (Block b) n) (h : 1 ≤ n := by bound) : Block b :=
  part.increment T[n - 1]

/-- B.2, the second approach: the length of the message nonce, and the number `m` of remaining bits. -/
abbrev nonceLength (b : Nat) : Nat := ceilDiv b 2
abbrev indexLength (b : Nat) : Nat := b - nonceLength b

/-- B.2, the second approach: the counter blocks of a message of `n` blocks with the message nonce `N`. -/
def nonceCounters (N : Vector Bool (nonceLength b)) (n : Nat)
    (h : 1 ≤ n ∧ n < 2 ^ indexLength b := by bound) : Vector (Block b) n :=
  .ofFn fun i =>
    let j := i.val + 1
    (N ++ binary j (indexLength b)).cast (by simp only [indexLength, nonceLength, ceilDiv]; omega)

end Standards.Sp80038aSecond
