import ApproximateObfuscation.Definitions
import Shared.Complexity.Bits.Linear
import Shared.Cryptography.Spaces
import Shared.Probability.Basic

/-!
# The construction (Section 3)

The function answers seven kinds of query, which we call services. This file defines it from any function `H`, any five
permutations and any matrix. Extraction works whatever these are. Hiding needs them to be pseudorandom.

Unlike the paper's, our instructions may name any gate with two inputs, and not only NAND. This spares the extractor a
conversion of the circuit. Also, each kind of argument has a field of its own, so the lengths differ from the printed ones.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography
open scoped Matrix

/-! ## Ciphertexts and instructions -/

/-- A nonce and a masked bit. -/
abbrev Ciphertext (n : ℕ) : Type := Str n × F2

/-- A position in an `n`-bit string, written in binary. -/
abbrev Position (n : ℕ) : Type := Idx (Fin n) → F2

/-- A request for one bit of a hidden string: the index `σ` of the string, and the position of the bit. -/
abbrev Load (n : ℕ) : Type := Str n × Position n

/-- A request to apply a gate: its truth table, and three ciphertexts for each of its two inputs. -/
abbrev Apply (n : ℕ) : Type := (F2 → F2 → F2) × (Fin 3 → Ciphertext n) × (Fin 3 → Ciphertext n)

/-- The first bit of an instruction says which of its two requests counts. -/
abbrev Instruction (n : ℕ) : Type := F2 × Load n × Apply n

/-- A tuple of `n` nonces and one further string. The services `Mask` and `Key` take such a point. -/
abbrev Point (n : ℕ) : Type := (Fin n → Str n) × Str n

/-- The bit of `x` at a position that is given in binary, and zero if the position is out of range. -/
def bitAt {n : ℕ} (x : Str n) (p : Position n) : F2 := Function.extend bits x (fun _ => 0) p

/-- The majority of three bits. -/
def maj (b : Fin 3 → F2) : F2 := b 0 * b 1 + b 0 * b 2 + b 1 * b 2

/-- The matrix of the linear hash. -/
abbrev HashMatrix (n : ℕ) : Type := Matrix (Fin n) (Idx (Instruction n)) F2

/-- The linear hash `M q ⊕ t`. -/
def HashMatrix.hash {n : ℕ} (M : HashMatrix n) (v : Instruction n × Str n) : Str n := M *ᵥ bits v.1 + v.2

/-- What the key specifies. -/
structure Secrets (n : ℕ) where
  H : Str n → F2
  (π₁ π₂ π₃ π₄ π₅ : Equiv.Perm (Str n))
  M : HashMatrix n

namespace Secrets

variable {n : ℕ} (s : Secrets n)

/-- The bit that a ciphertext encrypts. -/
def decrypt (c : Ciphertext n) : F2 := c.2 + s.H c.1

/-- The value of an instruction: a bit of the hidden string `π₄ σ`, or a gate applied to two majorities. -/
def val (q : Instruction n) : F2 :=
  if q.1 = 0 then bitAt (s.π₄ q.2.1.1) q.2.1.2
  else q.2.2.1 (maj fun j => s.decrypt (q.2.2.2.1 j)) (maj fun j => s.decrypt (q.2.2.2.2 j))

/-- The map `(r, σ) ↦ (r, y(σ, r))` of (3.1) and (3.2). The masked bits `y` are those that make the nonces `r` an encryption of
`π₅ (π₄ σ)`. -/
def matching (p : Point n) : Point n := (p.1, (fun i => s.H (p.1 i)) + s.π₅ (s.π₄ p.2))

end Secrets

/-! ## The services -/

/-- Seven services, honest or not. The answers of the last two lie in the space `K` of keys. -/
structure Services (n : ℕ) (K : Type) where
  perm : Str n → Str n
  (lab₁ lab₂ : Instruction n × Str n → Str n)
  add : Str n × Str n → Str n
  hom : Instruction n × Str n → F2
  (mask key : Point n → K)

/-- The five services that compute, together with any two functions for `Mask` and `Key`. -/
def Secrets.services {n : ℕ} {K : Type} (s : Secrets n) (mask key : Point n → K) : Services n K where
  perm x := s.π₅ x
  lab₁ v := s.π₁ (s.M.hash v)
  lab₂ v := s.π₂ (s.M.hash v)
  add u := s.π₃ (s.π₁.symm u.1 + s.π₂.symm u.2)
  hom v := s.H (s.π₃ (s.M.hash v)) + s.val v.1
  mask := mask
  key := key

/-! ## One function for all the services -/

/-- Room for the arguments of any service. What a service does not read is padding. -/
abbrev Arguments (n : ℕ) : Type := (Instruction n × Str n) × (Str n × Str n) × Point n

/-- Three bits select the service. -/
abbrev Query (n : ℕ) : Type := (F2 × F2 × F2) × Arguments n

/-- An answer is a string, a bit or an element of `K`, extended by zeros. -/
abbrev Answer (n : ℕ) (K : Type) : Type := Str n × F2 × K

variable {n : ℕ} {K : Type} [AddCommGroup K]

/-- The function that offers all the services. The eighth selector gives zero. -/
def Services.answer (S : Services n K) (x : Query n) : Answer n K :=
  if x.1 = (0, 0, 0) then (S.perm x.2.2.1.1, 0, 0)
  else if x.1 = (0, 0, 1) then (S.lab₁ x.2.1, 0, 0)
  else if x.1 = (0, 1, 0) then (S.lab₂ x.2.1, 0, 0)
  else if x.1 = (0, 1, 1) then (S.add x.2.2.1, 0, 0)
  else if x.1 = (1, 0, 0) then (0, S.hom x.2.1, 0)
  else if x.1 = (1, 0, 1) then (0, 0, S.mask x.2.2.2)
  else if x.1 = (1, 1, 0) then (0, 0, S.key x.2.2.2)
  else (0, 0, 0)

/-- **The function `f_{k,ρ}`,** where `R` is the function that `ρ` specifies. At matching points, the answers of `Mask` and `Key`
add up to `k`. -/
def Secrets.function (s : Secrets n) (k : K) (R : Point n → K) : Query n → Answer n K :=
  (s.services R fun p => k - R (s.matching p)).answer

/-! ## Errors -/

/-- The query to `Mask` that goes with a query to `Key`. -/
def Secrets.partner (s : Secrets n) (x : Query n) : Query n := ((1, 0, 1), x.2.1, x.2.2.1, s.matching x.2.2.2)

/-- **Definition 3.1.** The answer `y` to `x` is an error. An answer of `Key` is judged together with the answer `y'` to its
partner, so that `R` is not needed. Unlike the paper, we also count a nonzero answer on the eighth selector. -/
def Secrets.Errs (s : Secrets n) (k : K) (x : Query n) (y y' : Answer n K) : Prop :=
  if x.1 = (1, 1, 0) then y.2.2 + y'.2.2 ≠ k
  else x.1 ≠ (1, 0, 1) ∧ y ≠ (s.services (fun _ => 0) fun _ => 0).answer x

/-- The error rate of any function `g`. -/
def Secrets.errorRate (s : Secrets n) (k : K) (g : Query n → Answer n K) : ℝ :=
  (unif (Query n)).pr fun x => s.Errs k x (g x) (g (s.partner x))

/-! ## First properties -/

theorem bitAt_bits (x : Str n) (i : Fin n) : bitAt x (bits i) = x i := Faithful.inj.extend_apply ..

theorem HashMatrix.hash_add (M : HashMatrix n) (v v' : Instruction n × Str n) : M.hash (v + v') = M.hash v + M.hash v' := by
  have linear : bits (v.1 + v'.1) = bits v.1 + bits v'.1 := funext fun i => LinearBits.bit_add i _ _
  simp only [hash, Prod.fst_add, Prod.snd_add, linear, Matrix.mulVec_add]
  abel

/-- **Equation (3.3).** The nonce of an answer of `Hom` can be computed from two shares of the query. -/
theorem Secrets.add_labels (s : Secrets n) (mask key : Point n → K) (v v' : Instruction n × Str n) :
    (s.services mask key).add ((s.services mask key).lab₁ v, (s.services mask key).lab₂ v') = s.π₃ (s.M.hash (v + v')) := by
  simp [services, HashMatrix.hash_add]

/-- **Equation (3.2)** defines a permutation. -/
theorem Secrets.matching_bijective (s : Secrets n) : Function.Bijective s.matching := by
  refine Finite.injective_iff_bijective.1 ?_
  rintro ⟨r, σ⟩ ⟨r', σ'⟩ h
  obtain ⟨rfl, h⟩ : r = r' ∧ _ := Prod.mk.inj h
  simpa using h

end ApproximateObfuscation
