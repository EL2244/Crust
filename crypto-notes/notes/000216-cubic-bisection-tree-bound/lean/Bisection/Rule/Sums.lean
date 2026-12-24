import Bisection.Rule.Densities
import Bisection.Rule.Mixtures

/-! # From integrals to sums (Lemma 7.5)

The labels are discontinuous functions of the field. But the noise on the arcs and at the vertices makes every integrand
of Section 7.2, as a function of any one variable, a mixture of Gaussian densities of variance `1 / r`, where
`r = (1 + 2 β²) / τ² + 1 / σ² < 974`. So each integral in one variable is at least `κ δ` times its sum over the grid.

The total mass of `P` and the three inequalities at the end are all that the computation needs to know about the
Gaussian field. -/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Bisection

/-- `δ D` at a point of the grid. -/
def gridD (x y : ℤ) : Measure Branch := ENNReal.ofReal δ • branchD (δ * x) (δ * y)

/-- `δ P` at a point of the grid. -/
def gridP (x z : ℤ) : Measure Branch := ENNReal.ofReal δ • branchP (δ * x) (δ * z)

variable {A B : Set Branch}

/-! ## Every factor is a mixture -/

theorem isMixture_labelProbability (l : Label) : IsMixture (1 / σ ^ 2) fun s => .ofReal (labelProbability l s) := by
  have hl := MeasurableSet.singleton l
  simp only [ofReal_labelProbability]
  rw [show 1 / σ ^ 2 = 1 ^ 2 / σ ^ 2 + 0 by ring]
  exact isMixture_gaussianMean 1 σ_pos fun w => .const _

theorem isMixture_branchD_left (hA : MeasurableSet A) (y : ℝ) : IsMixture (1 / τ ^ 2) (branchD · y A) := by
  simp only [branchD_apply hA]
  rw [show 1 / τ ^ 2 = 1 ^ 2 * (1 / τ ^ 2) + 0 by ring]
  exact .integral _ (fun ω => ((isMixture_φₑ τ).comp 1).mul (.const _)) (by fun_prop)

theorem isMixture_branchD_right (hA : MeasurableSet A) (x : ℝ) :
    IsMixture (1 / σ ^ 2 + 2 * β ^ 2 / τ ^ 2) (branchD x · A) := by
  simp only [branchD_eq_split hA]
  rw [show 1 / σ ^ 2 + 2 * β ^ 2 / τ ^ 2 = 0 + (1 ^ 2 / σ ^ 2 + (β ^ 2 / τ ^ 2 + (β ^ 2 / τ ^ 2 + 0))) by ring]
  refine .integral _ (fun ω' => .integral _ (fun ω'' => (IsMixture.const _).mul ?_) (by fun_prop)) (by fun_prop)
  exact isMixture_gaussianMean 1 σ_pos fun w => isMixture_gaussianMean β τ_pos fun y' =>
    isMixture_gaussianMean β τ_pos fun y'' => .const _

theorem isMixture_branchP_left (hA : MeasurableSet A) (z : ℝ) : IsMixture (1 / τ ^ 2) (branchP · z A) := by
  simp only [branchP_eq_gaussianMean hA, gaussianMean]
  exact .integral _ (fun w => isMixture_branchD_left hA _) (measurable_branchD hA)

theorem isMixture_branchP_right (hA : MeasurableSet A) (x : ℝ) : IsMixture (β ^ 2 / τ ^ 2) (branchP x · A) := by
  simp only [branchP_eq_gaussianMean hA]
  rw [← add_zero (β ^ 2 / τ ^ 2)]
  exact isMixture_gaussianMean β τ_pos (fun y => .const _) (measurable_branchD hA)

/-! ## The sums over the grid -/

theorem gridD_real (x y : ℤ) (A : Set Branch) : (gridD x y).real A = δ * (branchD (δ * x) (δ * y) A).toReal :=
  ENNReal.toReal_ofReal_mul δ _ (by norm_num [δ])

theorem gridP_real (x z : ℤ) (A : Set Branch) : (gridP x z).real A = δ * (branchP (δ * x) (δ * z) A).toReal :=
  ENNReal.toReal_ofReal_mul δ _ (by norm_num [δ])

instance (x y : ℤ) : IsFiniteMeasure (gridD x y) := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

instance (x z : ℤ) : IsFiniteMeasure (gridP x z) := ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem gridP_univ (x z : ℤ) : (gridP x z).real Set.univ = density x := by
  rw [gridP_real, branchP_univ, toReal_φₑ zero_le_one, density]

/-- A bound on a sum in `[0, ∞]`, read as a bound on real numbers. -/
private theorem toReal_sum_le {ι : Type} {s : Finset ι} {c : ℝ} {f : ι → ℝ≥0∞} {I : ℝ≥0∞}
    (bound : .ofReal c * ∑ i ∈ s, f i ≤ I) (finite : I ≠ ∞) : c * ∑ i ∈ s, (f i).toReal ≤ I.toReal := by
  rw [← ENNReal.ofReal_le_iff_le_toReal finite, ENNReal.ofReal_mul' (sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact (mul_le_mul' le_rfl (sum_le_sum fun _ _ => ENNReal.ofReal_toReal_le)).trans bound

/-- **Lemma 7.5 for the integral (7.4),** which leads from `D` to `P`. It has `κ²` where the paper has `κ`. -/
theorem sum_le_gridP (hA : MeasurableSet A) (x z : ℤ) (s : Finset ℤ) :
    ∑ y ∈ s, noise y z * (gridD x y).real A ≤ (gridP x z).real A := by
  have mixture : IsMixture _ fun y => φₑ τ (y - β * (δ * z)) * branchD (δ * x) y A :=
    ((isMixture_φₑ τ).comp 1).mul (isMixture_branchD_right hA _)
  have bound := toReal_sum_le ((mixture.sum_le (by norm_num [β_sq, τ, σ]) s).trans_eq (branchP_apply hA _ _).symm)
    (measure_ne_top _ _)
  rw [gridP_real]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left bound (a := κ * δ) (by norm_num [κ, δ])).trans
    (mul_le_mul_of_nonneg_right (by norm_num [κ, δ]) ENNReal.toReal_nonneg))
  simp only [mul_sum, noise, gridD_real, ENNReal.toReal_mul, toReal_φₑ τ_pos.le]
  exact sum_congr rfl fun y _ => by ring

/-- **Lemma 7.5 for the integral (7.6),** which leads from `P` for two branches to `D` for the branch above them. -/
theorem sum_le_gridD (hA : MeasurableSet A) (hB : MeasurableSet B) (l : Label) (x y : ℤ) (s : Finset (ℤ × ℤ)) :
    ∑ q ∈ s, noise x (q.1 + q.2) * chance l (q.1 + q.2 + y) * (gridP q.1 (q.2 + y)).real A *
      (gridP q.2 (q.1 + y)).real B ≤ (gridD x y).real (Branch.node l A B) := by
  have bound := IsMixture.sum_le₂ (F := fun x' x'' => φₑ τ (δ * x - β * (x' + x'')) *
      .ofReal (labelProbability l (x' + x'' + δ * y)) * branchP x' (x'' + δ * y) A * branchP x'' (x' + δ * y) B)
    (fun x'' => ((((isMixture_φₑ τ).comp (-β)).mul ((isMixture_labelProbability l).comp 1)).mul
      (isMixture_branchP_left hA _)).mul ((isMixture_branchP_right hB x'').comp 1))
    (fun x' => ((((isMixture_φₑ τ).comp (-β)).mul ((isMixture_labelProbability l).comp 1)).mul
      ((isMixture_branchP_right hA x').comp 1)).mul (isMixture_branchP_left hB _))
    (by norm_num [β_sq, τ, σ]) (by norm_num [β_sq, τ, σ]) s
  rw [← vertex_formula hA hB] at bound
  rw [gridD_real]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (toReal_sum_le bound (measure_ne_top _ _)) (by norm_num [δ]))
  have label (s : ℝ) : (ENNReal.ofReal (labelProbability l s)).toReal = labelProbability l s :=
    ENNReal.toReal_ofReal measureReal_nonneg
  simp only [mul_sum, noise, chance, gridP_real, ENNReal.toReal_mul, toReal_φₑ τ_pos.le, label, Int.cast_add, mul_add δ]
  exact sum_congr rfl fun q _ => by ring

/-- **Lemma 7.5 for the integral (7.5),** which leads from `D` to the probability of an event around an edge. -/
theorem sum_le_edge (hA : MeasurableSet A) (hB : MeasurableSet B) (u : Vertex) (i : Fin 3) (s : Finset (ℤ × ℤ)) :
    κ ^ 2 * ∑ q ∈ s, (gridD q.1 q.2).real A * (gridD q.2 q.1).real B ≤
      (gaussians Site).real {Z | branch (idealLabels Z) u i ∈ A ∧ branch (idealLabels Z) (u.step i) i ∈ B} := by
  have bound := IsMixture.sum_le₂ (F := fun x y => branchD x y A * branchD y x B)
    (fun y => (isMixture_branchD_left hA y).mul (isMixture_branchD_right hB y))
    (fun x => (isMixture_branchD_right hA x).mul (isMixture_branchD_left hB x))
    (by norm_num [β_sq, τ, σ]) (by norm_num [β_sq, τ, σ]) s
  rw [← edge_formula hA hB u i] at bound
  refine le_trans (le_of_eq ?_) (toReal_sum_le bound (measure_ne_top _ _))
  simp only [mul_sum, gridD_real, ENNReal.toReal_mul]
  exact sum_congr rfl fun q _ => by ring

end Bisection
