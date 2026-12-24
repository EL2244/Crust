import Bisection.Rule.Sums

/-! # The three sums, for lower bounds in place of `D` and `P`

The values of the field are cut off at `176 δ = 5.5`. -/

noncomputable section

open Finset MeasureTheory

namespace Bisection

/-- A function of two grid points, such as a lower bound for `D` or for `P`. -/
abbrev Grid : Type := ℤ → ℤ → ℝ

/-- The grid points that the sums run over. -/
def box : Finset ℤ := Icc (-176) 176

/-- The sum for (7.6): from `P` for the two branches behind a vertex with the label `l` to `D` for its own branch. -/
def vertexSum (l : Label) (p q : Grid) : Grid := fun x y =>
  ∑ x' ∈ box, ∑ x'' ∈ box, noise x (x' + x'') * chance l (x' + x'' + y) * p x' (x'' + y) * q x'' (x' + y)

/-- The sum for (7.4): from `D` to `P`. -/
def arcSum (d : Grid) : Grid := fun x z => ∑ y ∈ box, noise y z * d x y

/-- The sum for (7.5): from `D` for the two branches of an edge to a probability. -/
def edgeSum (d e : Grid) : ℝ := κ ^ 2 * ∑ x ∈ box, ∑ y ∈ box, d x y * e y x

theorem noise_nonneg (x z : ℤ) : 0 ≤ noise x z := mul_nonneg (by norm_num [κ, δ]) (φ_nonneg τ_pos.le _)

theorem chance_nonneg (l : Label) (s : ℤ) : 0 ≤ chance l s := measureReal_nonneg

variable {A B : Set Branch} {p q p' q' d e : Grid}

theorem vertexSum_nonneg (l : Label) (p₀ : ∀ x z, 0 ≤ p x z) (q₀ : ∀ x z, 0 ≤ q x z) (x y : ℤ) :
    0 ≤ vertexSum l p q x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (noise_nonneg ..) (chance_nonneg ..)) (p₀ ..)) (q₀ ..)

theorem vertexSum_mono (l : Label) (p₀ : ∀ x z, 0 ≤ p x z) (q₀ : ∀ x z, 0 ≤ q x z) (hp : ∀ x z, p x z ≤ p' x z)
    (hq : ∀ x z, q x z ≤ q' x z) (x y : ℤ) : vertexSum l p q x y ≤ vertexSum l p' q' x y := by
  refine sum_le_sum fun x' _ => sum_le_sum fun x'' _ => ?_
  rw [mul_assoc (_ * chance ..), mul_assoc (_ * chance ..)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hp ..) (hq ..) (q₀ ..) ((p₀ ..).trans (hp ..)))
    (mul_nonneg (noise_nonneg ..) (chance_nonneg ..))

theorem arcSum_add (d e : Grid) (x z : ℤ) : arcSum (fun x y => d x y + e x y) x z = arcSum d x z + arcSum e x z := by
  simp only [arcSum, mul_add, sum_add_distrib]

theorem arcSum_mono (h : ∀ x y, d x y ≤ e x y) (x z : ℤ) : arcSum d x z ≤ arcSum e x z :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h ..) (noise_nonneg ..)

/-! ## Lemma 7.5: the sums take lower bounds to lower bounds -/

theorem vertexSum_le (hA : MeasurableSet A) (hB : MeasurableSet B) (l : Label) (p₀ : ∀ x z, 0 ≤ p x z)
    (q₀ : ∀ x z, 0 ≤ q x z) (hp : ∀ x z, p x z ≤ (gridP x z).real A) (hq : ∀ x z, q x z ≤ (gridP x z).real B)
    (x y : ℤ) : vertexSum l p q x y ≤ (gridD x y).real (Branch.node l A B) := by
  have bound := sum_le_gridD hA hB l x y (box ×ˢ box)
  rw [sum_product] at bound
  exact (vertexSum_mono l p₀ q₀ hp hq x y).trans bound

theorem arcSum_le (hA : MeasurableSet A) (hd : ∀ x y, d x y ≤ (gridD x y).real A) (x z : ℤ) :
    arcSum d x z ≤ (gridP x z).real A :=
  (arcSum_mono hd x z).trans (sum_le_gridP hA x z box)

theorem edgeSum_le (hA : MeasurableSet A) (hB : MeasurableSet B) (e₀ : ∀ x y, 0 ≤ e x y)
    (hd : ∀ x y, d x y ≤ (gridD x y).real A) (he : ∀ x y, e x y ≤ (gridD x y).real B) (u : Vertex) (i : Fin 3) :
    edgeSum d e ≤
      (gaussians Site).real {Z | branch (idealLabels Z) u i ∈ A ∧ branch (idealLabels Z) (u.step i) i ∈ B} := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)) (sum_le_edge hA hB u i (box ×ˢ box))
  rw [sum_product]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul (hd ..) (he ..) (e₀ ..) measureReal_nonneg

end Bisection
