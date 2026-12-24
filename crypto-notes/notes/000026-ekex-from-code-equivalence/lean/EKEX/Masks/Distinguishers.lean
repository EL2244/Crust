import EKEX.Hiding
import EKEX.Cost.Sizes

/-! # Coordinate distinguishers

Every question about a mask comes down to one: does this coordinate of one code correspond to that coordinate of an
equivalent code? This file names the observers who try to answer it, and the three ways in which we bound them. -/

noncomputable section
namespace EKEX
open Complexity
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I]

/-- A code with one of its coordinates. -/
@[ext] structure Pointed (p : ℕ) [Modulus p] (I : Type) : Type where
  code : Code p I
  point : I

instance : Bits (Pointed p I) := writtenAs fun x => (x.code, x.point)

/-- The same code and coordinate after a permutation. -/
def Pointed.permute (x : Pointed p I) (π : Equiv.Perm I) : Pointed p I := ⟨x.code.restrict π, π⁻¹ x.point⟩

/-- `f` is the bias of an observer who reads two codes with a coordinate each, and to whom the order of the coordinates
outside the marked set `A` means nothing. -/
structure Observers.Distinguisher (O : Observers) (T : ℝ) (A : Finset I) (f : Pointed p I → Pointed p I → ℝ) : Prop where
  bias : O.Bias (fun x : Pointed p I × Pointed p I => f x.1 x.2) T
  left : ∀ (π : Equiv.Perm I) (x y : Pointed p I), (∀ i ∈ A, π i = i) → x.point ∉ A → f (x.permute π) y = f x y
  right : ∀ (π : Equiv.Perm I) (x y : Pointed p I), (∀ i ∈ A, π i = i) → y.point ∉ A → f x (y.permute π) = f x y

/-- The difference of biases between the right coordinate `o` and the wrong one `o'`, on the code `U`. -/
def gap (f : Pointed p I → Pointed p I → ℝ) (o o' : I) (U : Code p I) : ℝ := f ⟨U, o⟩ ⟨U, o⟩ - f ⟨U, o⟩ ⟨U, o'⟩

/-- A function of a code reads these pairs of coordinates only through their sums. -/
def ReadsSums {q : ℕ} (pair : Fin q × Bool ↪ I) (φ : Code p I → ℝ) : Prop :=
  ∀ U V, keptBy pair U = keptBy pair V → φ U = φ V

/-- Wherever `Δ` is cut off, what is left has a root mean square of at most `y`, unless it owes its size to a share of the
outcomes below `q`. -/
def SmallOrRare {α : Type} (μ : Law α) (Δ : α → ℝ) (q y : ℝ) : Prop :=
  ∀ X ≥ 0, q * X ^ 2 ≤ (μ.ex fun a => min |Δ a| X ^ 2) → (μ.ex fun a => min |Δ a| X ^ 2) ≤ y ^ 2

/-- Every part of `Δ` that lives on a share `q₀` of the outcomes has a mean of at most `ε`, once it is cut off at a height that
only a share `q` exceeds. -/
def MostlySmall {α : Type} (μ : Law α) (Δ : α → ℝ) (q₀ q ε : ℝ) : Prop :=
  ∀ part : α → ℝ, (∀ a, 0 ≤ part a) → (∀ a, part a ≤ |Δ a|) → (μ.pr fun a => 0 < part a) ≤ q₀ →
    ∃ X ≥ 0, (μ.pr fun a => X < part a) ≤ q ∧ (μ.ex fun a => min (part a) X) ≤ ε

namespace Observers
variable (O : Observers) (T : ℝ) (p)

/-- On uniform self-orthogonal codes of length `N` and dimension `h`, the gap of every distinguisher with at most `j` marked
coordinates is small or rare. -/
def Weak (N h j : ℕ) (q y : ℝ) : Prop :=
  ∀ (I : Type) [Coordinates I] (A : Finset I) (f : Pointed p I → Pointed p I → ℝ) (o o' : I),
    Fintype.card I = N → A.card ≤ j → O.Distinguisher T A f → o ∉ A → o' ∉ A → o ≠ o' →
      SmallOrRare (randomCode p I h) (gap f o o') q y

/-- A distinguisher with at most `j` marked coordinates, who reads `q` marked pairs through their sums and whose gap is at most
`2 ρ`, has advantage at most `τ ρ + ε`. -/
def Unmatchable (N h j q : ℕ) (τ ε : ℝ) : Prop :=
  0 ≤ τ ∧ 0 ≤ ε ∧
  ∀ (I : Type) [Coordinates I] (A : Finset I) (f : Pointed p I → Pointed p I → ℝ) (o o' : I) (pair : Fin q × Bool ↪ I) (ρ : ℝ),
    Fintype.card I = N → A.card ≤ j → O.Distinguisher T A f → o ∉ A → o' ∉ A → o ≠ o' →
    (∀ k, pair k ∈ A) → ReadsSums pair (gap f o o') → (∀ U, |gap f o o' U| ≤ 2 * ρ) →
      |(randomCode p I h).ex (gap f o o')| ≤ τ * ρ + ε

end Observers
end EKEX
