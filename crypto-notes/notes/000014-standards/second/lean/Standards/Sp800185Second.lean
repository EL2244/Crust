import Standards.Fips202.Fast

/-!
# SP 800-185, SHA-3 Derived Functions (December 2016), second text

In the notation of 2.2, `0^s` is `zeros s`, `len(X)` is `X.length`, `||` is `++` and the empty string is `[]`.
The definitions of Appendix A are in the namespace `A`.
-/
namespace Standards.Sp800185Second
open Fips202 (KECCAK SHAKE128 SHAKE256)
set_option exponentiation.threshold 2040

/-! ## 2 Glossary -/

/-- 2.2. -/
def enc8 (i : Fin 256) : Vector Bool 8 := bitsLsb (BitVec.ofFin i)

/-- 2: a character string. -/
def chars (s : List Char) (h : ∀ c ∈ s, c.toNat < 128 := by decide) : Bits :=
  s.attach.flatMap fun c => enc8 ⟨c.val.toNat, by have := h c c.property; omega⟩

/-- 2.3.1: the integers that can be encoded. -/
abbrev Valid (x : Nat) : Prop := x < 2 ^ 2040

/-- 2.3.1: the smallest integer from `n` on whose number of bytes holds `x`. The search ends because
`n < 2 ^ (8 * n)`. -/
def smallest (x n : Nat) : Nat := if 2 ^ (8 * n) > x then n else smallest x (n + 1)
termination_by x - n
decreasing_by have := Nat.lt_two_pow_self (n := 8 * n); omega

theorem lt_smallest (x n : Nat) : x < 2 ^ (8 * smallest x n) := by
  fun_induction smallest x n <;> assumption

theorem smallest_le {x n k : Nat} (h : x < 2 ^ (8 * k)) (hn : n ≤ k) : smallest x n ≤ k := by
  fun_induction smallest x n with
  | case1 => assumption
  | case2 n hx ih => exact ih (Nat.lt_of_le_of_ne hn fun e => hx (e ▸ h))

/-- 2.3.1. -/
def right_encode (x : Nat) (h : Valid x := by bound) : Bits :=
  -- 1.
  let n := smallest x 1
  -- 2.
  let xs : Vector Byte n := bytesBE (.ofNatLT x (lt_smallest x 1))
  -- 3.
  let O := xs.toList.map fun xi => enc8 xi.toFin
  -- 4.
  let last := enc8 ⟨n, Nat.lt_succ_of_le (smallest_le (k := 255) h (by omega))⟩
  -- 5.
  (O ++ [last]).flatMap (·.toList)

/-- 2.3.1. -/
def left_encode (x : Nat) (h : Valid x := by bound) : Bits :=
  -- 1.
  let n := smallest x 1
  -- 2.
  let xs : Vector Byte n := bytesBE (.ofNatLT x (lt_smallest x 1))
  -- 3.
  let O := xs.toList.map fun xi => enc8 xi.toFin
  -- 4.
  let O0 := enc8 ⟨n, Nat.lt_succ_of_le (smallest_le (k := 255) h (by omega))⟩
  -- 5.
  ([O0] ++ O).flatMap (·.toList)

/-- 2.3.2. -/
def encode_string (S : Bits) (h : Valid S.length := by bound) : Bits :=
  -- 1.
  left_encode S.length ++ S

/-- 2.3.3: the first loop. It ends because each pass leaves one bit fewer to the next multiple of 8. -/
def bytepad.bits (z : Bits) : Bits :=
  -- 2.
  if z.length mod 8 ≠ 0 then bits (z ++ [0]) else z
termination_by (-z.length mod 8).val
decreasing_by simp [Standards.mod, Fin.ext_iff] at *; omega

/-- 2.3.3: the second loop. It ends because each pass leaves one byte fewer to the next multiple of `w`. -/
def bytepad.bytes (w : Nat) [NeZero w] (z : Bits) : Bits :=
  -- 3.
  if (z.length / 8) mod w ≠ 0 then bytes w (z ++ [0, 0, 0, 0, 0, 0, 0, 0]) else z
termination_by ceilDiv (z.length / 8) w * w - z.length / 8
decreasing_by
  rename_i h
  have e : (z ++ [0, 0, 0, 0, 0, 0, 0, 0]).length / 8 = z.length / 8 + 1 := by simp
  have ne : ceilDiv (z.length / 8) w * w ≠ z.length / 8 := fun e => h (by
    have : ((z.length / 8 : Nat) : Int) % w = 0 := by rw [← e]; simp
    simpa [Standards.mod, Fin.ext_iff] using Int.le_of_eq this)
  have := le_ceilDiv_mul (z.length / 8) w
  have := Nat.mul_le_mul_right w (ceilDiv_le (m := z.length / 8 + 1) (n := w) (k := ceilDiv (z.length / 8) w) (by omega))
  rw [e]; omega

/-- 2.3.3. -/
def bytepad (X : Bits) (w : Nat) [NeZero w] (h : Valid w := by decide +kernel) : Bits :=
  -- 1.
  let z := left_encode w ++ X
  -- 2.
  let z := bytepad.bits z
  -- 3.
  let z := bytepad.bytes w z
  -- 4.
  z

/-- 2.3.4. -/
def substring (X : Bits) (a b : Nat) : Bits :=
  -- 1.
  if h₁ : a ≥ b ∨ a ≥ X.length then []
  -- 2.
  else if h₂ : b ≤ X.length then first (b - a) (X.drop a)
  -- 3.
  else first (X.length - a) (X.drop a)

/-! ## 3 cSHAKE -/

/-- 3.3. -/
def cSHAKE128 (X : Bits) (L : Nat) (N S : Bits) (h : Valid N.length ∧ Valid S.length := by bound) :
    Vector Bool L :=
  -- 1.
  if N = [] ∧ S = [] then SHAKE128 X L
  -- 2.
  else KECCAK 256 (bytepad (encode_string N h.1 ++ encode_string S h.2) 168 ++ X ++ [0, 0]) L

/-- 3.3. -/
def cSHAKE256 (X : Bits) (L : Nat) (N S : Bits) (h : Valid N.length ∧ Valid S.length := by bound) :
    Vector Bool L :=
  -- 1.
  if N = [] ∧ S = [] then SHAKE256 X L
  -- 2.
  else KECCAK 512 (bytepad (encode_string N h.1 ++ encode_string S h.2) 136 ++ X ++ [0, 0]) L

/-! ## 4 KMAC -/

/-- 4.3: the function name. -/
def Name.KMAC : Bits := chars ['K', 'M', 'A', 'C']

/-- 4.3. -/
def KMAC128 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 168 ++ X ++ right_encode L h.2.1
  -- 2.
  cSHAKE128 newX L Name.KMAC S ⟨by decide, h.2.2⟩

/-- 4.3. -/
def KMAC256 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 136 ++ X ++ right_encode L h.2.1
  -- 2.
  cSHAKE256 newX L Name.KMAC S ⟨by decide, h.2.2⟩

/-- 4.3.1. -/
def KMACXOF128 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 168 ++ X ++ right_encode 0 (by decide)
  -- 2.
  cSHAKE128 newX L Name.KMAC S ⟨by decide, h.2⟩

/-- 4.3.1. -/
def KMACXOF256 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 136 ++ X ++ right_encode 0 (by decide)
  -- 2.
  cSHAKE256 newX L Name.KMAC S ⟨by decide, h.2⟩

/-! ## 5 TupleHash -/

/-- 5.3: the function name. -/
def Name.TupleHash : Bits := chars ['T', 'u', 'p', 'l', 'e', 'H', 'a', 's', 'h']

/-- 5.3: the steps with which every version begins. -/
def encodeTuple (X : List Bits) (h : ∀ s ∈ X, Valid s.length) : Bits := Id.run do
  -- 1.
  let mut z : Bits := []
  -- 2.
  let n := X.length
  -- 3.
  for i in between 1 n do
    z := z ++ encode_string (X[i.val - 1]'(by omega)) (h _ (List.getElem_mem _))
  return z

/-- 5.3. -/
def TupleHash128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode L h.2.1
  -- 5.
  cSHAKE128 newX L Name.TupleHash S ⟨by decide, h.2.2⟩

/-- 5.3. -/
def TupleHash256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode L h.2.1
  -- 5.
  cSHAKE256 newX L Name.TupleHash S ⟨by decide, h.2.2⟩

/-- 5.3.1. -/
def TupleHashXOF128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode 0 (by decide)
  -- 5.
  cSHAKE128 newX L Name.TupleHash S ⟨by decide, h.2⟩

/-- 5.3.1. -/
def TupleHashXOF256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode 0 (by decide)
  -- 5.
  cSHAKE256 newX L Name.TupleHash S ⟨by decide, h.2⟩

/-! ## 6 ParallelHash -/

/-- 6.3: the function name. -/
def Name.ParallelHash : Bits := chars ['P', 'a', 'r', 'a', 'l', 'l', 'e', 'l', 'H', 'a', 's', 'h']

/-- The bound that the count of blocks needs. -/
theorem valid_blocks {m B : Nat} [NeZero B] (h : Valid (ceilDiv m B)) [NeZero (8 * B)] : Valid (ceilDiv m (8 * B)) :=
  Nat.lt_of_le_of_lt (ceilDiv_le (Nat.le_trans (le_ceilDiv_mul m B) (Nat.mul_le_mul_left _ (by omega)))) h

/-- 6.3: the steps with which every version begins, for the function `H` that hashes a block. -/
def hashBlocks {d : Nat} (H : Bits → Vector Bool d) (X : Bits) (B : Nat) [NeZero B]
    (h : Valid B ∧ Valid (ceilDiv X.length B)) : {n // Valid n} × Bits := Id.run do
  -- 1.
  let n := ceilDiv X.length (8 * B)
  -- 2.
  let mut z := left_encode B h.1
  -- 3.
  for i in List.finRange n do
    z := z ++ H (substring X (i * B * 8) ((i + 1) * B * 8))
  return (⟨n, valid_blocks h.2⟩, z)

/-- 6.3. -/
def ParallelHash128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => cSHAKE128 x 256 [] [] (by decide)) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode L h.2.1
  -- 5.
  let newX := z
  -- 6.
  cSHAKE128 newX L Name.ParallelHash S ⟨by decide, h.2.2⟩

/-- 6.3. -/
def ParallelHash256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => cSHAKE256 x 512 [] [] (by decide)) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode L h.2.1
  -- 5.
  let newX := z
  -- 6.
  cSHAKE256 newX L Name.ParallelHash S ⟨by decide, h.2.2⟩

/-- 6.3.1. -/
def ParallelHashXOF128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => cSHAKE128 x 256 [] [] (by decide)) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode 0 (by decide)
  -- 5.
  let newX := z
  -- 6.
  cSHAKE128 newX L Name.ParallelHash S ⟨by decide, h.2⟩

/-- 6.3.1. -/
def ParallelHashXOF256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => cSHAKE256 x 512 [] [] (by decide)) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode 0 (by decide)
  -- 5.
  let newX := z
  -- 6.
  cSHAKE256 newX L Name.ParallelHash S ⟨by decide, h.2⟩

/-! ## A In terms of KECCAK[c] -/

/-- A. -/
def A.KMAC128 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 168 ++ X ++ right_encode L h.2.1
  -- 2.
  let T := bytepad (encode_string Name.KMAC (by decide) ++ encode_string S h.2.2) 168
  -- 3.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.KMAC256 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 136 ++ X ++ right_encode L h.2.1
  -- 2.
  let T := bytepad (encode_string Name.KMAC (by decide) ++ encode_string S h.2.2) 136
  -- 3.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.KMACXOF128 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 168 ++ X ++ right_encode 0 (by decide)
  -- 2.
  let T := bytepad (encode_string Name.KMAC (by decide) ++ encode_string S h.2) 168
  -- 3.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.KMACXOF256 (K X : Bits) (L : Nat) (S : Bits)
    (h : Valid K.length ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1.
  let newX := bytepad (encode_string K h.1) 136 ++ X ++ right_encode 0 (by decide)
  -- 2.
  let T := bytepad (encode_string Name.KMAC (by decide) ++ encode_string S h.2) 136
  -- 3.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.TupleHash128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode L h.2.1
  -- 5.
  let T := bytepad (encode_string Name.TupleHash (by decide) ++ encode_string S h.2.2) 168
  -- 6.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.TupleHash256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode L h.2.1
  -- 5.
  let T := bytepad (encode_string Name.TupleHash (by decide) ++ encode_string S h.2.2) 136
  -- 6.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.TupleHashXOF128 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode 0 (by decide)
  -- 5.
  let T := bytepad (encode_string Name.TupleHash (by decide) ++ encode_string S h.2) 168
  -- 6.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.TupleHashXOF256 (X : List Bits) (L : Nat) (S : Bits)
    (h : (∀ s ∈ X, Valid s.length) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let z := encodeTuple X h.1
  -- 4.
  let newX := z ++ right_encode 0 (by decide)
  -- 5.
  let T := bytepad (encode_string Name.TupleHash (by decide) ++ encode_string S h.2) 136
  -- 6.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.ParallelHash128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => KECCAK 256 (x ++ [1, 1, 1, 1]) 256) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode L h.2.1
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string Name.ParallelHash (by decide) ++ encode_string S h.2.2) 168
  -- 7.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.ParallelHash256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid L ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => KECCAK 512 (x ++ [1, 1, 1, 1]) 512) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode L h.2.1
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string Name.ParallelHash (by decide) ++ encode_string S h.2.2) 136
  -- 7.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.ParallelHashXOF128 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => KECCAK 256 (x ++ [1, 1, 1, 1]) 256) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode 0 (by decide)
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string Name.ParallelHash (by decide) ++ encode_string S h.2) 168
  -- 7.
  KECCAK 256 (T ++ newX ++ [0, 0]) L

/-- A. -/
def A.ParallelHashXOF256 (X : Bits) (B : Nat) [NeZero B] (L : Nat) (S : Bits)
    (h : (Valid B ∧ Valid (ceilDiv X.length B)) ∧ Valid S.length := by bound) : Vector Bool L :=
  -- 1., 2., 3.
  let (n, z) := hashBlocks (fun x => KECCAK 512 (x ++ [1, 1, 1, 1]) 512) X B h.1
  -- 4.
  let z := z ++ right_encode n n.property ++ right_encode 0 (by decide)
  -- 5.
  let newX := z
  -- 6.
  let T := bytepad (encode_string Name.ParallelHash (by decide) ++ encode_string S h.2) 136
  -- 7.
  KECCAK 512 (T ++ newX ++ [0, 0]) L

/-! ## B Hashing into a range -/

/-- B: `⌈lg(R)⌉`, the smallest integer from `e` on with `R ≤ 2 ^ e`. The search ends because `e < 2 ^ e`. -/
def ceilLg (R : Nat) (e : Nat := 0) : Nat := if R ≤ 2 ^ e then e else ceilLg R (e + 1)
termination_by R - e
decreasing_by have := Nat.lt_two_pow_self (n := e); omega

/-- B. -/
def bits_to_integer (b : Bits) : Nat :=
  -- 1.
  let n := b.length
  -- 2.
  let x := ((between 1 n).map fun i => 2 ^ (n - i.val) * (b[i.val - 1]'(by omega)).toNat).sum
  -- 3.
  x

/-- B. -/
def intoRange.k (R : Nat) : Nat :=
  -- 1.
  ceilLg R + 128

/-- B: `H` is the hash function on its other inputs, and `L` the length requested of it. -/
def intoRange (H : (L : Nat) → Vector Bool L) (R : Nat) [NeZero R] (L : Nat)
    (_ : intoRange.k R ≤ L := by bound) : Fin R :=
  -- 2.
  let Z := H L
  -- 3.
  bits_to_integer Z mod R

end Standards.Sp800185Second
