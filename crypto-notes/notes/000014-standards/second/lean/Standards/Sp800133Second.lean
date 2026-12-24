import Standards.Fips198

/-!
# SP 800-133 Revision 2, Recommendation for Cryptographic Key Generation (June 2020), second text

A bit string is read as a number in binary notation, so that its leftmost bit is the most significant one, and the
operations on strings are sums over powers of two. A requirement is a proposition about the inputs.
-/
namespace Standards.Sp800133Second

/-! ## 2 Definitions, acronyms and symbols -/

/-- 2.1: a bit string, as its length and the number that it writes. -/
structure BitString where
  len : Nat
  value : BitVec len
  deriving DecidableEq

/-- 2.1: the bits from left to right, and the string that has given bits. -/
def BitString.bits (x : BitString) : Bits := bitsMsb x.value
def number {n : Nat} (x : Vector Bool n) : BitVec n := .ofNat n (natOfBitsMsb x)

/-- 2.3: `X₁ ⊕ … ⊕ Xₙ` has in each place the sum of the bits in that place, modulo 2. -/
def exclusiveOr {len n : Nat} (X : Vector (BitVec len) n) : BitVec len :=
  .ofNat len (Vector.ofFn fun e : Fin len => 2 ^ e.val * ((X.map fun x => x[e].toNat).sum % 2)).sum

/-- 2.3: the number of bits in the strings after place `i`. -/
def lengthAfter {n : Nat} (X : Vector BitString n) (i : Fin n) : Nat :=
  (Vector.ofFn fun j : Fin n => if i < j then X[j].len else 0).sum

/-- 2.3: `X₁ || … || Xₙ`, in which each string stands to the left of all later ones. -/
def concatenation {n : Nat} (X : Vector BitString n) : BitString where
  len := (X.map (·.len)).sum
  value := .ofNat _ (Vector.ofFn fun i : Fin n => X[i].value.toNat * 2 ^ lengthAfter X i).sum

/-- 2.3: `T(x, l)` drops all places but the `l` highest. -/
def T {len : Nat} (x : BitVec len) (l : Nat) (h : l ≤ len := by bound) : BitVec l :=
  .ofNatLT (x.toNat / 2 ^ (len - l)) (Nat.div_lt_of_lt_mul (by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]; exact x.isLt))

/-- 2.3: an approved hash function, as FIPS 198-1 takes it. -/
structure HashFunction where
  B : Nat
  L : Nat
  bitOrder : Fips198.BitOrder
  H : Fips198.HashFunction B L

/-- 2.3: `H(x)`. -/
def HashFunction.hash (f : HashFunction) (x : BitString) (h : x.len < 2 ^ f.B := by bound) : BitVec (8 * f.L) :=
  number (f.H x.bits (by simpa [BitString.bits]))

/-! ## 3 General discussion -/

/-- 3.3. -/
abbrev Supports (provided required : Nat) : Prop := provided ≥ required

/-- 3.3: what the strength of a key depends on. The algorithm and the size of the key give one strength, the process
that generated it another, and each method that has handled it one more. -/
structure KeyHistory where
  algorithmAndSize : Nat
  generation : Nat
  handling : List Nat

/-- 3.3: a key supports a strength that all of these support. -/
abbrev KeyHistory.Supports (k : KeyHistory) (required : Nat) : Prop :=
  ∀ s ∈ k.algorithmAndSize :: k.generation :: k.handling, Sp800133Second.Supports s required

/-- 3.3: `ss_K`, the least of them. -/
def KeyHistory.ss_K (k : KeyHistory) : Nat := (k.algorithmAndSize :: k.generation :: k.handling).min (by simp)

/-! ## 4 Using the output of a random bit generator -/

/-- 4: `B = U ⊕ V`, where `none` is a failure of the generator. -/
def B {bLen : Nat} (U : Option (BitVec bLen)) (V : BitVec bLen) : Option (BitVec bLen) :=
  U.map fun U => exclusiveOr #v[U, V]

/-- 4: example 4, `V = T(H(V′), bLen)`. -/
def hashedV (f : HashFunction) (V' : BitString) (bLen : Nat) (h : V'.len < 2 ^ f.B ∧ bLen ≤ 8 * f.L := by bound) :
    BitVec bLen :=
  T (f.hash V') bLen

/-- 4: the two examples of a use of `B`, each with the security strength in question. -/
inductive Use
  | AES_key (required : Nat)
  | RSA_seed (strength_of_n : Nat)

/-- 4: the lengths that these uses allow. -/
def Use.Allows : Use → (bLen : Nat) → Prop
  | AES_key required, bLen => bLen ∈ [128, 192, 256] ∧ Supports bLen required
  | RSA_seed strength_of_n, bLen => bLen = 2 * strength_of_n

/-- 4: what is known of the generator of `U`. -/
structure Generator where
  strength : Nat
  seedEntropy : Nat

/-- 4: the requirement in the definition of `U`, and the one in the paragraph on entropy. -/
abbrev Generator.StrongEnough (g : Generator) (required : Nat) : Prop := Supports g.strength required
abbrev Generator.SeededFor (g : Generator) (bLen : Nat) : Prop := g.seedEntropy ≥ bLen

/-! ## 5 Generation of key pairs for asymmetric-key algorithms -/

/-- 5.1: values of `B` in place of the draws `U` of an algorithm that takes random bytes. -/
def randomValues {n : Nat} (U : Nat → RBG n) (V : Nat → BitVec (8 * n)) : Nat → RBG n := fun j =>
  (B ((U j).map fun u => .ofNat _ (natOfBytesBE u.toList)) (V j)).map bytesBE

/-! ## 6 Generation of keys for symmetric-key algorithms -/

/-- 6.1. -/
def directKey {kLen : Nat} (U : Option (BitVec kLen)) (V : BitVec kLen) : Option (BitVec kLen) := B U V

/-- 6.2.3: how a password was made. -/
inductive Password
  | chosen
  | generated (RBG_strength RBG_outlen : Nat)

/-- 6.2.3: the values that may be claimed for `password_strength`. -/
def Password.Bounds : Password → (password_strength : Nat) → Prop
  | chosen, s => s = 0
  | generated RBG_strength RBG_outlen, s => s ≤ RBG_strength ∧ s ≤ RBG_outlen

/-- 6.3: the methods for `n` keys and `m` items of data. By note 3h, place `i` of the input to HMAC holds item
`order[i]` of `K₁, …, Kₙ, D₁, …, Dₘ`. -/
inductive Method (n m : Nat)
  | concatenate
  | xor
  | extract (hash : HashFunction) (salt : Bytes) (order : Vector (Fin (n + m)) (n + m) := .ofFn id)

section
variable {n m : Nat}

/-- 6.3: strings that all have one length. -/
def ofLength {kLen : Nat} (X : Vector BitString n) (h : ∀ i : Fin n, X[i].len = kLen) : Vector (BitVec kLen) n :=
  .ofFn fun i => X[i].value.cast (h i)

/-- 6.3: the key and the text of HMAC in method 3. -/
def HashFunction.key (f : HashFunction) (salt : Bytes) : Bits := salt.flatMap fun b => f.bitOrder b
def arranged (K : Vector BitString n) (D : Vector BitString m) (order : Vector (Fin (n + m)) (n + m)) : BitString :=
  concatenation (order.map fun i => (K ++ D)[i])

/-- 6.3: the notes on numbers, lengths and values. -/
def Method.Permits (M : Method n m) (K : Vector BitString n) (D : Vector BitString m) (kLen : Nat) : Prop :=
  match M with
  | concatenate =>
    m = 0 ∧
    -- 1a.
    n ≥ 2 ∧
    -- 1b.
    (concatenation K).len = kLen
  | xor =>
    -- 2a.
    (∀ i : Fin n, K[i].len = kLen) ∧ n ≥ 1 ∧ n + m ≥ 2 ∧
    ∃ h : ∀ j : Fin m, D[j].len = kLen, n = 1 → exclusiveOr (ofLength D h) ≠ 0
  | extract f salt order =>
    -- 3c., 3d.
    n ≥ 1 ∧
    -- 3f.
    8 * f.L ≥ kLen ∧
    -- 3h.
    (∀ i, i ∈ order) ∧
    -- 3b.
    (f.L ≤ f.B ∧ (f.key salt).length < 2 ^ f.B) ∧
    (arranged K D order).len + 8 * f.B < 2 ^ f.B ∧ 8 * f.L + 8 * f.B < 2 ^ f.B

/-- 6.3: the key `K`. -/
def Method.combine (M : Method n m) (K : Vector BitString n) (D : Vector BitString m) (kLen : Nat)
    (h : M.Permits K D kLen) : BitVec kLen :=
  match M, h with
  -- 1.
  | concatenate, h => (concatenation K).value.cast h.2.2
  -- 2.
  | xor, h => exclusiveOr (ofLength K h.1 ++ ofLength D h.2.2.2.1)
  -- 3., 3e.
  | extract f salt order, ⟨_, h3f, _, hK, h⟩ =>
    T (number (Fips198.HMAC f.bitOrder (@f.H) (f.key salt) (arranged K D order).bits hK
      (by simp only [BitString.bits, Vector.length_toList]; omega))) kLen

/-- 6.3: what is known of the methods behind the component keys, with min-entropies in `E`, and of the HMAC. -/
structure Assessment (E : Type) (n : Nat) where
  ss_M : Vector Nat n
  minEntropy : Vector E n
  HMAC_strength : Nat

variable {E : Type} [Add E] [Zero E] [LE E]

/-- 6.3: the requirements on strength and min-entropy, for a key with the targets given. -/
def Method.Suffices (M : Method n m) (A : Assessment E n) (strength : Nat) (minEntropy : E) : Prop :=
  (∀ i : Fin n, Supports A.ss_M[i] strength) ∧
  match M with
  -- 1c.
  | concatenate => A.minEntropy.sum ≥ minEntropy
  -- 2b.
  | xor => ∃ i : Fin n, A.minEntropy[i] ≥ minEntropy
  -- 3a., 3g.
  | extract .. => Supports A.HMAC_strength strength ∧ A.minEntropy.sum ≥ minEntropy

/-- 6.3: the recommendation in note 3g. -/
abbrev Assessment.Twice (A : Assessment E n) (minEntropy : E) : Prop := A.minEntropy.sum ≥ minEntropy + minEntropy

end

instance (u : Use) (bLen : Nat) : Decidable (u.Allows bLen) := by cases u <;> unfold Use.Allows <;> infer_instance
instance (p : Password) (s : Nat) : Decidable (p.Bounds s) := by cases p <;> unfold Password.Bounds <;> infer_instance
instance {n m : Nat} (M : Method n m) (K D kLen) : Decidable (M.Permits K D kLen) := by
  cases M <;> unfold Method.Permits <;> infer_instance
instance {n m : Nat} (M : Method n m) (A : Assessment Nat n) (s e) : Decidable (M.Suffices A s e) := by
  cases M <;> unfold Method.Suffices <;> infer_instance

end Standards.Sp800133Second
