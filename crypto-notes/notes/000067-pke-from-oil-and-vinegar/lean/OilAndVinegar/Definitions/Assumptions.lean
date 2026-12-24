import Mathlib
import Shared.Cryptography.Definitions.Pseudorandomness
import Shared.LinearAlgebra.Definitions.Growth

/-!
# Oil-and-vinegar keys, and what it means for them to be hard

`F` is a finite field, the paper's 𝔽_q. Attackers have to read and write these objects, so a bilinear form is given by
its matrix, a quadratic form by its coefficients, and a subspace that an attacker finds by a basis. In Mathlib,
`M.toBilin'` is the bilinear form of the matrix `M`, whose values are `x ⬝ᵥ M *ᵥ y`.

From the shared library: `(unif X).cond P` is the uniform distribution on the elements of `X` that satisfy `P`, and
`HasCirc A S` says that a Boolean circuit with at most `S` gates computes `A`.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Matrix

variable {F : Type} [Field F] {o n K : ℕ}

/-! ## Bilinear forms -/

/-- The two types of bilinear form. -/
inductive FormType
  | alternating
  | symmetric

/-- Symmetric forms are considered only over fields of odd order. -/
def FormType.AllowedOver (type : FormType) (F : Type) [Fintype F] : Prop :=
  type = .symmetric → Odd (Fintype.card F)

/-- `M` is the matrix of a form of the given type. -/
def IsForm : FormType → Matrix (Fin n) (Fin n) F → Prop
  | .alternating, M => M.toBilin'.IsAlt
  | .symmetric, M => M.toBilin'.IsSymm

/-- The form is zero on `O × O`. -/
def VanishesOn (M : Matrix (Fin n) (Fin n) F) (O : Submodule F (Fin n → F)) : Prop :=
  ∀ x ∈ O, ∀ y ∈ O, x ⬝ᵥ M *ᵥ y = 0

/-- The `o` vectors `B` are a basis of a subspace on which all the forms `M` vanish. -/
def IsSolution (M : Fin K → Matrix (Fin n) (Fin n) F) (B : Fin o → Fin n → F) : Prop :=
  LinearIndependent F B ∧ ∀ u, VanishesOn (M u) (Submodule.span F (Set.range B))

/-! ## Quadratic forms -/

/-- The coefficients of a quadratic form in `n` variables, one for each monomial `x i * x j` with `i ≤ j`. -/
abbrev Quadratic (F : Type) (n : ℕ) : Type := {ij : Fin n × Fin n // ij.1 ≤ ij.2} → F

/-- The quadratic form with these coefficients. Mathlib's `proj i j` is the monomial `x i * x j`. -/
def Quadratic.form (p : Quadratic F n) : QuadraticForm F (Fin n → F) :=
  ∑ ij, p ij • QuadraticMap.proj ij.val.1 ij.val.2

/-- The matrix of the polar form `p(x + y) - p(x) - p(y)`. -/
def Quadratic.polar (p : Quadratic F n) : Matrix (Fin n) (Fin n) F := LinearMap.BilinForm.toMatrix' p.form.polarBilin

/-- A public key of the signature scheme: `o` quadratic forms in `n` variables. -/
abbrev PublicKey (F : Type) (o n : ℕ) : Type := Fin o → Quadratic F n

/-- The public map, from `F ^ n` to `F ^ o`. -/
def publicMap (P : PublicKey F o n) (x : Fin n → F) : Fin o → F := fun u => (P u).form x

/-! ## Random instances -/

variable (F) [Fintype F]

/-- A uniform subspace of dimension `o ≤ n`. -/
def randomSubspace (o n : ℕ) : Law (Submodule F (Fin n → F)) :=
  (unif (Submodule F (Fin n → F))).cond fun O => Module.finrank F O = o

/-- The distribution 𝒵(o; n, K): `K` forms that are uniform subject to vanishing on a uniform subspace of dimension
`o`. -/
def randomForms (type : FormType) (o n K : ℕ) : Law (Fin K → Matrix (Fin n) (Fin n) F) := do
  let O ← randomSubspace F o n
  (unif (Fin K → Matrix (Fin n) (Fin n) F)).cond fun M => ∀ u, IsForm type (M u) ∧ VanishesOn (M u) O

/-- The same forms, together with the subspace that was planted in them. -/
def plantedForms (type : FormType) (o n K : ℕ) :
    Law (Submodule F (Fin n → F) × (Fin K → Matrix (Fin n) (Fin n) F)) := do
  let O ← randomSubspace F o n
  let M ← (unif (Fin K → Matrix (Fin n) (Fin n) F)).cond fun M => ∀ u, IsForm type (M u) ∧ VanishesOn (M u) O
  return (O, M)

/-- A textbook key of the signature scheme: a uniform oil space, and a public key that is uniform subject to vanishing
on it. -/
def randomKey (o n : ℕ) : Law (Submodule F (Fin n → F) × PublicKey F o n) := do
  let O ← randomSubspace F o n
  let P ← (unif (PublicKey F o n)).cond fun P => ∀ x ∈ O, publicMap P x = 0
  return (O, P)

/-- The public part of such a key. -/
def randomPublicKey (o n : ℕ) : Law (PublicKey F o n) := (randomKey F o n).map Prod.snd

/-- The type that polar forms have: alternating for even `q` and symmetric for odd `q`. -/
def polarType : FormType := if Even (Fintype.card F) then .alternating else .symmetric

/-! ## Parameters -/

/-- The dimension of the oil space, when there are `r` times as many variables. -/
def oilDimension (r : ℝ) (n : ℕ) : ℕ := ⌊n / r⌋₊

/-- The parameters that Theorem 1.1 covers: `2 < r ≤ n ^ c` and `n ^ g ≤ K ≤ n ^ O(1)` for large `n`. The paper asks
for `2 + ε ≤ r`, but the proof does not need the `ε`. -/
def InRange (g c : ℝ) (r : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  Shared.PolyBounded K ∧ ∀ᶠ n : ℕ in atTop, 2 < r n ∧ r n ≤ (n : ℝ) ^ c ∧ (n : ℝ) ^ g ≤ K n

/-! ## The assumptions -/

/-- The probability that `solver`, given forms from 𝒵(o; n, K), finds no subspace on which they all vanish. -/
def failureRate (type : FormType) (solver : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F) : ℝ :=
  (randomForms F type o n K).pr fun M => ¬IsSolution M (solver M)

variable [Bits F]

/-- **The hypothesis of Theorem 1.1.** For every `C` and all large `n`, every circuit of size `n ^ C` fails with
probability above `q ^ (-n ^ (1 + c))`. -/
def SearchSometimesFails (type : FormType) (c : ℝ) (r : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ solver : (Fin (K n) → Matrix (Fin n) (Fin n) F) → Fin (oilDimension (r n) n) → Fin n → F,
      HasCirc solver (n ^ C) → (Fintype.card F : ℝ) ^ (-(n : ℝ) ^ (1 + c)) < failureRate F type solver

/-- **The oil space of a signature key is hard to find.** For every `C` and all large `n`, no circuit of size `n ^ C`
finds it from the public key with probability above `p`. -/
def OilSpaceIsHidden (r p : ℝ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ finder : PublicKey F (oilDimension r n) n → Fin (oilDimension r n) → Fin n → F, HasCirc finder (n ^ C) →
      ((randomKey F (oilDimension r n) n).pr fun (O, P) => Submodule.span F (Set.range (finder P)) = O) ≤ p

/-- **The planted subspace is hard to recover.** For every `C` and all large `n`, no circuit of size `n ^ C` finds it from
`K n` forms that vanish on it with probability above `p`. Its dimension is `o n`. -/
def PlantedSpaceIsHidden (type : FormType) (o K : ℕ → ℕ) (p : ℝ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ finder : (Fin (K n) → Matrix (Fin n) (Fin n) F) → Fin (o n) → Fin n → F, HasCirc finder (n ^ C) →
      ((plantedForms F type (o n) n (K n)).pr fun (O, M) => Submodule.span F (Set.range (finder M)) = O) ≤ p

/-- **The public map is one-way.** Given a public key and the image of a uniform point, circuits of polynomial size find
a preimage with negligible probability. -/
def PublicMapIsOneWay (r : ℝ) : Prop :=
  Polynomially fun n => OneWayFamily (randomPublicKey F (oilDimension r n) n) publicMap

/-- **Signatures are hard to forge.** A signature is a preimage of a hash value. Given a public key and a value drawn from
`hash`, circuits of polynomial size find a preimage with negligible probability. -/
def SignaturesAreHardToForge (r : ℝ) (hash : ∀ n, PublicKey F (oilDimension r n) n → Law (Fin (oilDimension r n) → F)) :
    Prop :=
  Polynomially fun n size ε =>
    ∀ forger : PublicKey F (oilDimension r n) n × (Fin (oilDimension r n) → F) → Fin n → F, HasCirc forger size →
      ((randomPublicKey F (oilDimension r n) n).ex fun P => (hash n P).pr fun y => publicMap P (forger (P, y)) = y) ≤ ε

end OilAndVinegar
