import EKEX.Masks.Distinguishers
import EKEX.Geometry.Averaging

/-! # What an inverter needs of a distinguisher

An inverter guesses the images of the marked coordinates. It can then apply any isometry of these coordinates to both codes,
and so average the squared gap over all such isometries. It succeeds if this average is large on nearly every code. -/

noncomputable section
namespace EKEX
open Geometry
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I]

/-- A reason why the mean of `Δ²` over the isometries of `A` is below `y²` on at most a share `β` of the codes: it has a symmetric
lower bound `scale * g` to which Chebyshev's inequality applies, with the deviation `z`. -/
structure Steady (H : ℕ) (A : Finset I) (o o' : I) (Δ : Code p I → ℝ) (β y : ℝ) (g : Code p I → ℝ) (scale z : ℝ) : Prop where
  bounded : ∀ Y, 0 ≤ g Y ∧ g Y ≤ 1
  invariant : Invariant (space p A).dual g
  symmetric : ∀ π : Equiv.Perm I, (∀ i ∈ A, π i = i) → π o = o → π o' = o' → ∀ Y, g (Y.restrict π) = g Y
  scale_pos : 0 < scale
  below : ∀ Y, scale * g Y ≤ averageOn A (fun Y => Δ Y ^ 2) Y
  deviation : 1 / 2 ^ 45 ≤ z
  mean : y ^ 2 ≤ scale * ((randomCode p I H).ex g - z)
  variance : (randomCode p I H).variance g ≤ β * z ^ 2

variable (p) in
/-- No distinguisher with `u` marked coordinates, on codes of length `n` and dimension `H`, has a steady gap. This is the form in
which the masks use the assumption. -/
def Observers.Refutes (O : Observers) (T : ℝ) (n H u : ℕ) (β y : ℝ) : Prop :=
  ∀ (I : Type) [Coordinates I] (A : Finset I) (f : Pointed p I → Pointed p I → ℝ) (o o' : I),
    Fintype.card I = n → A.card = u → O.Distinguisher T A f → o ∉ A → o' ∉ A → o ≠ o' →
      ∀ g scale z, ¬Steady H A o o' (gap f o o') β y g scale z

end EKEX
