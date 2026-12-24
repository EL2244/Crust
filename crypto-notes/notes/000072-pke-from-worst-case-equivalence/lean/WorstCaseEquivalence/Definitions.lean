import Mathlib
import Shared.Algebra.Codes.Defs
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.Encodings
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Code equivalence, the encryption scheme, and Babai's theorem

Linear codes, finite probability (`Law`), circuits (`Bits`, `HasRandomCirc`), Turing machines (`Coded`, `PolyTimeIn`) and the
syntax of an encryption scheme come from the shared library.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix

/-! ## Finite fields -/

/-- A finite field, given by its characteristic `q` and an irreducible polynomial modulo `q`. -/
structure GivenField where
  q : ℕ
  [prime : Fact q.Prime]
  modulus : Polynomial (ZMod q)
  monic : modulus.Monic
  [irreducible : Fact (Irreducible modulus)]

namespace GivenField
attribute [instance] prime irreducible

/-- The elements of the field are the polynomials modulo the given one. -/
@[coe] def Element (K : GivenField) : Type := AdjoinRoot K.modulus

instance : CoeSort GivenField Type := ⟨Element⟩
variable {K : GivenField}
instance : Field K := inferInstanceAs (Field (AdjoinRoot K.modulus))

/-- An element is written as the coefficients of its remainder. -/
def coefficients (x : K) (i : Fin K.modulus.natDegree) : ZMod K.q := (AdjoinRoot.modByMonicHom K.monic x).coeff i

theorem coefficients_injective : Function.Injective K.coefficients := (AdjoinRoot.powerBasis' K.monic).basis.equivFun.injective

/-- Circuits and machines both get the coefficients in binary. -/
instance : Bits K := bitsOfInjective coefficients coefficients_injective
instance : Coded K := .comap (fun x i => Binary.mk (coefficients x i)) fun _ _ h =>
  coefficients_injective (funext fun i => Binary.mk.inj (congrFun h i))

/-- A machine gets the field as `q` and the coefficients of the modulus, all in binary. -/
instance : Coded GivenField :=
  .comap (fun K => (Binary.mk K.q, (List.range (K.modulus.natDegree + 1)).map fun i => Binary.mk (K.modulus.coeff i).val)) <| by
    rintro ⟨q, f, _⟩ ⟨q', g, _⟩ h
    obtain ⟨hq, h⟩ := Prod.mk.inj h
    obtain rfl : q = q' := Binary.mk.inj hq
    have degree : f.natDegree = g.natDegree := by simpa using congrArg List.length h
    dsimp only at h
    rw [degree, List.map_inj_left] at h
    congr
    exact (Polynomial.ext_iff_natDegree_le degree.le le_rfl).2 fun i hi =>
      ZMod.val_injective q (Binary.mk.inj (h i (List.mem_range.2 (by omega))))

end GivenField

/-! ## Code equivalence -/

section Problem
variable {F : Type} [Field F] {n : ℕ}

/-- Moving each coordinate `i` to the place `g i` maps the code `C` onto `C'`. -/
def IsEquivalence (C C' : LinearCode F (Fin n)) (g : Perm (Fin n)) : Prop := ∀ x, x ∘ g ∈ C ↔ x ∈ C'

/-- An instance is two codes of length `n`. Each is given by `n` words that span it, such as a basis padded with zeros. -/
abbrev TwoCodes (F : Type) (n : ℕ) : Type := Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F

/-- A correct answer is an equivalence in the group `G`, or the true report that there is none. In the plain problem, `G` is
the group `⊤` of all permutations. -/
def TwoCodes.IsAnswer (I : TwoCodes F n) (G : Subgroup (Perm (Fin n))) : Option (Perm (Fin n)) → Prop
  | some g => g ∈ G ∧ IsEquivalence (.ofGenerator I.1) (.ofGenerator I.2) g
  | none => ∀ g ∈ G, ¬IsEquivalence (.ofGenerator I.1) (.ofGenerator I.2) g

/-- The randomized algorithm `solver` is right on every instance with probability at least 2/3. -/
def SolvesEveryInstance (solver : TwoCodes F n → Law (Option (Perm (Fin n)))) : Prop :=
  ∀ I, 2 / 3 ≤ (solver I).pr (I.IsAnswer ⊤)

end Problem

/-- Equivalence of codes of length `n` over `K` is `2 ^ s`-hard in the worst case: no randomized circuit of that size solves
every instance. -/
def Hard (K : GivenField) (n : ℕ) (s : ℝ) : Prop :=
  ¬∃ solver : TwoCodes K n → Law (Option (Perm (Fin n))), HasRandomCirc solver ⌊(2 : ℝ) ^ s⌋₊ ∧ SolvesEveryInstance solver

/-! ## The scheme (Construction 6.1) -/

namespace Scheme
variable (n : ℕ)

/-- The number of rows of the matrix `A`. -/
def k : ℕ := n ^ 4
/-- The number of its columns. -/
def m : ℕ := n ^ 5 - n ^ 4
/-- The width of the errors. -/
def w : ℕ := 8 * n ^ 8

/-- The modulus is the least prime above `4 n⁵ w + 2`. It has nothing to do with the field of the codes. -/
def Q : ℕ := Nat.find (Nat.exists_infinite_primes (4 * n ^ 5 * w n + 3))

instance : Fact (Q n).Prime := ⟨(Nat.find_spec (Nat.exists_infinite_primes _)).2⟩

/-- A vector whose entries are independent and uniform in `{-w, …, w}`. -/
def error (length : ℕ) : Law (Fin length → ZMod (Q n)) :=
  law fun (e : Fin length → Fin (2 * w n + 1)) i => ((e i).val - w n : ZMod (Q n))

/-- A matrix of zeros and ones, read modulo `Q`. -/
def ofBits {a b : ℕ} (Y : Matrix (Fin a) (Fin b) F2) : Matrix (Fin a) (Fin b) (ZMod (Q n)) := Y.map fun y => (y.val : ZMod (Q n))

end Scheme
open Scheme

/-- The first part `A` of a public key. Circuits get residues modulo `Q` in binary. Machines get them in unary, which is harmless
since `Q ≤ 64 n¹³ + 4`. -/
abbrev KeyMatrix (n : ℕ) : Type := Matrix (Fin (k n)) (Fin (m n)) (ZMod (Q n))
abbrev PublicKey (n : ℕ) : Type := KeyMatrix n × Matrix (Fin n) (Fin (k n)) (ZMod (Q n))
abbrev SecretKey (n : ℕ) : Type := Matrix (Fin n) (Fin (m n)) F2
abbrev Ciphertext (n : ℕ) : Type := (Fin (m n) → ZMod (Q n)) × (Fin n → ZMod (Q n))

/-- Key generation, encryption and decryption on these types. -/
abbrev Algorithms (n : ℕ) : Type := Encryption (PublicKey n) (SecretKey n) (Str n) (Ciphertext n)

/-- The variant of dual Regev encryption, for messages of `n` bits. Its only parameter is `n`. -/
def scheme (n : ℕ) : Algorithms n where
  gen := do
    let A ← unif (KeyMatrix n)
    let Y₁ ← unif (Matrix (Fin n) (Fin (k n)) F2)
    let Y₂ ← unif (Matrix (Fin n) (Fin (m n)) F2)
    pure ((A, ofBits n Y₁ + ofBits n Y₂ * Aᵀ), Y₂)
  enc := fun (A, P) μ => do
    let e₁ ← error n (k n)
    let e₂ ← error n (m n)
    pure (e₂ - Aᵀ *ᵥ e₁, (fun i => ((Q n / 2 * (μ i).val : ℕ) : ZMod (Q n))) - P *ᵥ e₁)
  dec := fun Y₂ (c, z) => some fun i => if Q n < 4 * ((z - ofBits n Y₂ *ᵥ c) i).valMinAbs.natAbs then 1 else 0

/-! ## Chosen-plaintext attacks -/

/-- An attacker sees a public key, and names two messages. It remembers any number of bits. Then it sees an encryption of one
of the messages, and guesses which. -/
structure Attacker (n : ℕ) where
  memory : ℕ
  choose : PublicKey n → Law ((F2 → Str n) × Str memory)
  guess : Str memory × Ciphertext n → Law F2

namespace Attacker
variable {n : ℕ} (A : Attacker n)

/-- The probability that the guess is correct, in an attack on `E`. -/
def success (E : Algorithms n) : ℝ :=
  E.gen.ex fun (pk, _) => (unif F2).ex fun b => (A.choose pk).ex fun (messages, state) =>
    (E.enc pk (messages b)).ex fun c => (A.guess (state, c)).pr (· = b)

def advantage : ℝ := |A.success (scheme n) - 1 / 2|

/-- Each stage is a randomized circuit of size `S`. -/
def HasSize (S : ℕ) : Prop := HasRandomCirc A.choose S ∧ HasRandomCirc A.guess S

end Attacker

/-- The scheme with parameter `n` is `2 ^ s`-secure: every attacker of that size has advantage less than `2 ^ (-s)`. -/
def Secure (n : ℕ) (s : ℝ) : Prop := ∀ A : Attacker n, A.HasSize ⌊(2 : ℝ) ^ s⌋₊ → A.advantage < (2 : ℝ) ^ (-s)

/-! ## The range of the theorem -/

/-- The threshold `κ₀` of equation (1.1). It is zero once `q > n ^ (34 n)`. -/
def κ₀ (n q : ℕ) : ℕ := ⌊34 * n * Real.logb 2 n / Real.logb 2 q⌋₊

/-- The number `B(n, q)` of sets of at most `κ₀` coordinates. -/
def searchSize (n q : ℕ) : ℕ := ∑ i ∈ Finset.range (κ₀ n q + 1), n.choose i

/-- The conditions of Theorem 1.1 on the field `K` and the exponent `s`. -/
structure InRange (a c₁ n : ℕ) (K : GivenField) (s : ℝ) : Prop where
  characteristic : n < K.q
  fieldSize : Real.logb 2 (Nat.card K) ≤ n ^ a
  lower : Real.logb 2 (searchSize n K.q) + Real.logb 2 n ^ c₁ ≤ s
  upper : s ≤ n

/-- On the input `x`, a Turing machine with fair coins draws from `f x` in time polynomial in `T x` and the length of `x`.
It first writes down, in unary, how many coins it wants. The rest takes time polynomial in the input and that number. -/
def RandomizedTimeIn {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] (T : X → ℕ) (f : ∀ x, Law (Y x)) : Prop :=
  ∃ (coins : X → ℕ) (run : ∀ x, Str (coins x) → Y x), PolyTimeIn T coins ∧ Efficient run ∧ ∀ x, f x = law (run x)

/-! ## Babai's theorem, which is assumed -/

/-- An instance of string isomorphism: generators of a group of permutations of `ℓ` positions, and two strings. -/
abbrev TwoStrings : Type := Σ ℓ : ℕ, List (Perm (Fin ℓ)) × (Fin ℓ → Fin ℓ) × (Fin ℓ → Fin ℓ)

/-- Some element of the group maps the first string to the second. -/
def TwoStrings.Isomorphic : TwoStrings → Prop
  | ⟨_, generators, x, y⟩ => ∃ g ∈ Subgroup.closure {s | s ∈ generators}, ∀ i, y (g i) = x i

open Classical in
/-- **String isomorphism can be decided in quasi-polynomial time** (L. Babai, *Graph isomorphism in quasipolynomial time*,
STOC 2016 and arXiv:1512.03547, with the correction of January 2017). -/
def Babai : Prop :=
  ∃ T : ℕ → ℕ, Shared.QuasiPolyBounded T ∧ PolyTimeIn (fun I : TwoStrings => T I.1) fun I => decide I.Isomorphic

end WorstCaseEquivalence
