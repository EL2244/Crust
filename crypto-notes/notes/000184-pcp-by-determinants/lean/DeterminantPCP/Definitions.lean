import Shared.Probability.Definitions
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.Promise
import Shared.Complexity.Definitions.Satisfiability

/-!
# Definitions

Turing machines, polynomial time, NP, circuits, finite probability distributions (`Law`) and the degree of a polynomial
function come from the shared library. Everything else is Mathlib's.

A `Coded` instance says how an object is written on a tape. Here it is always the tuple of the object's fields, with
numbers in unary and functions as full tables. So whatever a polynomial-time algorithm writes has polynomial length.
-/

noncomputable section

namespace DeterminantPCP

open Complexity

/-- A Boolean circuit with one output. Its gates have two arguments. -/
abbrev BooleanCircuit : Type := Σ n, Netlist (Fin n) Unit

/-- A nonempty list, in which items may repeat. The paper calls it a multiset. -/
structure Listing (α : Type) : Type where
  last : ℕ
  item : Fin (last + 1) → α

/-- A uniformly random item of the list. -/
def Listing.random {α : Type} (l : Listing α) : Law α := law l.item

/-! ## Constraints on a string -/

/-- A constraint reads `k` places of a string of length `n` over the alphabet `A`, and allows some of the results. -/
structure Constraint (A : Type) (k n : ℕ) : Type where
  place : Fin k → Fin n
  allows : (Fin k → A) → Bool

def Constraint.Holds {A : Type} {k n : ℕ} (c : Constraint A k n) (π : Fin n → A) : Prop :=
  c.allows (fun i => π (c.place i)) = true

/-- A list of constraints on a string over `A`, each of which involves at most `k` symbols. -/
structure ConstraintSystem (A : Type) (k : ℕ) : Type where
  length : ℕ
  constraints : Listing (Constraint A k length)

/-! ## The class PCP(log n, 1) -/

/-- The languages that have a verifier with logarithmically many coins and a constant number of queries. From the input `x`
and the coins `r`, the verifier computes a list of places. It reads the bits of the proof `π` at those places, and decides. -/
def PCP : Set Lang :=
  {L | ∃ (places : List Bool × List Bool → List ℕ) (accepts : List Bool × List Bool × List Bool → Bool) (c : ℕ),
    PolyTime places ∧ PolyTime accepts ∧ (∀ x r, (places (x, r)).length ≤ c) ∧ ∀ x,
      let acceptance (π : ℕ → Bool) :=
        coinProb (c * x.length.log2 + c) fun r => accepts (x, r, (places (x, r)).map π) = true
      (x ∈ L → ∃ π, acceptance π = 1) ∧ (x ∉ L → ∀ π, acceptance π ≤ 1 / 2)}

/-! ## Directions -/

section
variable (F : Type) [Field F] {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- A random direction is **`η`-evading** if it lies in any given affine hyperplane with probability at most `η`
(Definition 5.2). -/
def Evading (H : Law X) (η : ℝ) : Prop := ∀ β : X →ₗ[F] F, β ≠ 0 → ∀ a, H.pr (fun h => β h = a) ≤ η

/-- `f` has **degree at most `d` along `h`** if it is a polynomial of degree at most `d` on every line in that direction
(Definition 5.5). -/
def DegreeAlong (f : X → Y) (d : ℕ) (h : X) : Prop :=
  ∀ x, ∃ y : Fin (d + 1) → Y, ∀ t : F, f (x + t • h) = ∑ i : Fin (d + 1), t ^ i.val • y i

/-! ## The low-degree test -/

/-- A uniformly random tuple of `d + 1` distinct nonzero elements of the field, which must have at least `d + 2`. -/
def offsets [Finite F] (d : ℕ) : Law (Fin (d + 1) → F) :=
  (unif (Fin (d + 1) → F)).cond fun t => Function.Injective t ∧ ∀ i, t i ≠ 0

variable {F} in
/-- The value that Lagrange interpolation predicts for `f` at `x`, from its values at the points `x + t i • h`, where the
offsets `t i` are distinct. -/
def predict {d : ℕ} (h : X) (t : Fin (d + 1) → F) (f : X → Y) (x : X) : Y :=
  ∑ i, (Lagrange.basis Finset.univ t i).eval 0 • f (x + t i • h)

/-- The probability that the test for degree `d` rejects `f`. The test takes a random direction, random offsets and a random
point, and compares the value there with the predicted one. It makes `d + 2` queries. -/
def rejection [Finite F] [Finite X] (H : Law X) (d : ℕ) (f : X → Y) : ℝ :=
  ((H.prod (offsets F d)).prod (unif X)).pr fun ((h, t), x) => f x ≠ predict h t f x

end

/-! ## The algebraic form of the PCP -/

variable (F : Type) [Field F]

/-- A constraint `Q₁ (f x₁) + ⋯ + Q₁₁ (f x₁₁) = 0` on a function `f : X → F⁴`, where the `Qᵢ` are polynomials of total degree
at most 2 (Definition 8.1). -/
structure QuadraticConstraint (X : Type) : Type where
  point : Fin 11 → X
  Q : Fin 11 → {Q : (Fin 4 → F) → F // HasDegreeLE Q 2}

variable {F} in
def QuadraticConstraint.Holds {X : Type} (c : QuadraticConstraint F X) (f : X → Fin 4 → F) : Prop :=
  ∑ i, (c.Q i).val (f (c.point i)) = 0

/-- A vector space `F ^ dim`, a list of directions in it, and a list of constraints on a function from it to `F⁴`. -/
structure AlgebraicSystem : Type where
  dim : ℕ
  directions : Listing (Fin dim → F)
  constraints : Listing (QuadraticConstraint F (Fin dim → F))

/-! ## How these objects are written -/

instance {α : Type} [Coded α] : Coded (Listing α) :=
  .comap (fun l => (⟨l.last, l.item⟩ : Σ n, Fin (n + 1) → α)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance {A : Type} [Finite A] [Coded A] {k n : ℕ} : Coded (Constraint A k n) :=
  .comap (fun c => (c.place, c.allows)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance {A : Type} [Finite A] [Coded A] {k : ℕ} : Coded (ConstraintSystem A k) :=
  .comap (fun S => (⟨S.length, S.constraints⟩ : Σ n, Listing (Constraint A k n))) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance [Finite F] [Coded F] {X : Type} [Coded X] : Coded (QuadraticConstraint F X) :=
  .comap (fun c => (c.point, c.Q)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

instance [Finite F] [Coded F] : Coded (AlgebraicSystem F) :=
  .comap (fun S => (⟨S.dim, S.directions, S.constraints⟩ :
      Σ m, Listing (Fin m → F) × Listing (QuadraticConstraint F (Fin m → F))))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

end DeterminantPCP
