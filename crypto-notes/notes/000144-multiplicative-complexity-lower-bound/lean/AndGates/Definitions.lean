import Mathlib
import Shared.Complexity.Definitions.Circuit
import Shared.Complexity.Definitions.PolyTime
import Shared.Probability.Fourier.Definitions

/-!
# Definitions

Multiplicative complexity, dispersers, monomials and correlation. Circuits, polynomial time and finite probability are
those of the shared library. Affine subspaces, fields and the trace are Mathlib's.
-/

noncomputable section

namespace AndGates

open Complexity Module
open scoped fwdDiff

/-- The field with two elements, in which `+` is XOR and `*` is AND. -/
scoped notation "𝔽₂" => ZMod 2

/-- The strings of `n` bits. -/
abbrev Vec (n : ℕ) : Type := Fin n → 𝔽₂

variable {n m : ℕ}

/-! ## Multiplicative complexity -/

/-- AND and XOR of two arguments. A circuit may also use the constants 0 and 1. -/
def andXor : GateSet := fun g => g = .and 2 ∨ g = .mod 2 2

/-- The number of AND gates in a circuit. -/
def andCount (C : Circuit (Fin n) (Fin m)) : ℕ := Nat.card {j // C.gate j = .and 2}

/-- The circuit `C` computes `f`, where 1 is read as true and 0 as false. -/
def Computes (C : Circuit (Fin n) (Fin m)) (f : Vec n → Vec m) : Prop :=
  ∀ x k, C.eval (fun i => decide (x i = 1)) k = decide (f x k = 1)

/-- The multiplicative complexity of a map: the least number of AND gates in a circuit for it, whatever its depth and
its number of XOR gates. -/
def MCMap (f : Vec n → Vec m) : ℕ := sInf {A | ∃ C, C.Over andXor ∧ Computes C f ∧ andCount C = A}

/-- The multiplicative complexity of a function with one output. -/
def MC (f : Vec n → 𝔽₂) : ℕ := MCMap fun x (_ : Fin 1) => f x

/-- A family of functions is explicit if one Turing machine computes all of them in polynomial time. -/
def Explicit (f : ∀ n, Vec n → 𝔽₂) : Prop := PolyTime fun x : Σ n, Vec n => f x.1 x.2

/-- The same for a family of maps with `n` outputs. -/
def ExplicitMap (f : ∀ n, Vec n → Vec n) : Prop := PolyTime fun x : Σ n, Vec n => f x.1 x.2

/-- The correlation `|E (-1)^(f(x) + g(x))|`, for uniform `x`. -/
def correlation (f g : Vec n → 𝔽₂) : ℝ := |(unif (Vec n)).ex fun x => bitSign (f x + g x)|

/-! ## Dispersers and extractors

The derivative of `f` in direction `d` is Mathlib's forward difference, `Δ_[d] f x = f (x + d) - f x`. Over `𝔽₂` this is
the paper's `f x + f (x + d)`, which says whether adding `d` flips the output. Mathlib counts the empty set as an
affine subspace, so we ask for `Nonempty F`. -/

/-- **Definition 1.1.** The function `f` is a directional affine disperser for dimension `k`: each derivative in a
nonzero direction takes both values on every affine subspace of dimension `k`. -/
def IsDirectionalDisperser (k : ℕ) (f : Vec n → 𝔽₂) : Prop :=
  ∀ d ≠ 0, ∀ (F : AffineSubspace 𝔽₂ (Vec n)) [Nonempty F], finrank 𝔽₂ F.direction = k → ∀ b, ∃ x ∈ F, Δ_[d] f x = b

/-- The function `f` is an affine non-malleable extractor for dimension `k` with error `ε`. For a uniform point `x` of
an affine subspace of dimension at least `k`, and an affine map `T` without fixed points, the bit `f x` is within
statistical distance `ε` of uniform, even given `f (T x)`. -/
def IsNonMalleableExtractor (k ε : ℝ) (f : Vec n → 𝔽₂) : Prop :=
  ∀ (F : AffineSubspace 𝔽₂ (Vec n)) [Nonempty F], k ≤ finrank 𝔽₂ F.direction →
    ∀ T : Vec n →ᵃ[𝔽₂] Vec n, (∀ x, T x ≠ x) →
      Close ε (law fun x : F => (f x, f (T x))) ((unif 𝔽₂).prod (law fun x : F => f (T x)))

/-! ## Monomials -/

/-- A field with `2 ^ n` elements, identified with the strings of `n` bits by any basis. -/
structure BinaryField (n : ℕ) where
  carrier : Type
  [field : Field carrier]
  [algebra : Algebra 𝔽₂ carrier]
  /-- The element with the given coordinates. -/
  ofBits : Vec n ≃ₗ[𝔽₂] carrier

namespace BinaryField

attribute [instance] field algebra

instance : CoeSort (BinaryField n) Type := ⟨carrier⟩

/-- The map `x ↦ x ^ e`, from `n` bits to `n` bits. -/
def power (L : BinaryField n) (e : ℕ) (x : Vec n) : Vec n := L.ofBits.symm (L.ofBits x ^ e)

/-- The function `x ↦ Tr(α x ^ e)`, from `n` bits to one. -/
def traceMonomial (L : BinaryField n) (α : L) (e : ℕ) (x : Vec n) : 𝔽₂ := Algebra.trace 𝔽₂ L (α * L.ofBits x ^ e)

end BinaryField

end AndGates
