import Bisection.Background.Balls
import Bisection.Background.Gaussians
import Bisection.Wave.Sheppard

/-! # The field of Section 2

The field has the variance `1 + 3R/2`, and the covariances `√2 R` and `(5R - 3)/4` at the distances 1 and 2. Sheppard's
formula then tells how often its signs differ at two adjacent vertices, or on two adjacent edges. -/

noncomputable section

open Finset MeasureTheory Real

namespace Bisection

variable {R : ℕ} {u v : Vertex}

/-! ## The field is local -/

/-- The weight of a Gaussian at distance `d`. -/
def waveWeight (R d : ℕ) : ℝ := if d ≤ R then (√2)⁻¹ ^ d else 0

theorem wave_eq_sum (Z : Site → ℝ) {s : Finset Vertex} (contains : v.ball R ⊆ s) :
    wave R Z v = ∑ u ∈ s, waveWeight R (tree.dist v u) * Z (.vertex u) := by
  simp only [waveWeight, ite_mul, zero_mul]
  exact finsum_eq_sum_of_support_subset _ fun u ne => contains (Vertex.mem_ball.2 (ite_ne_right_iff.1 ne).1)

@[fun_prop] theorem measurable_wave (R : ℕ) (v : Vertex) : Measurable fun Z => wave R Z v := by
  simp only [wave_eq_sum _ (Subset.refl (v.ball R))]
  fun_prop

theorem wave_map (γ : tree ≃g tree) (Z : Site → ℝ) : wave R (Z ∘ Site.map γ) v = wave R Z (γ v) :=
  Eq.trans (by simp [wave]) (finsum_comp γ γ.bijective)

theorem wave_neg (Z : Site → ℝ) : wave R (-Z) v = -wave R Z v := by
  simp [wave_eq_sum _ (Subset.refl (v.ball R))]

theorem dependsOn_wave (R : ℕ) (v : Vertex) : DependsOn (wave R · v) {s | tree.dist v s.owner ≤ R} := by
  intro Z Z' same
  simp only [wave_eq_sum _ (Subset.refl (v.ball R))]
  exact sum_congr rfl fun u near => by rw [same (.vertex u) (Vertex.mem_ball.1 near)]

/-! ## Covariances

At the root and its neighbors, the field is a linear form in the finitely many Gaussians within distance `R + 1`. -/

/-- The Gaussians at the vertices near the root. -/
def nearRoot (R : ℕ) (Z : Site → ℝ) : root.ball (R + 1) → ℝ := fun w => Z (.vertex w)

/-- Their weights in the field at `v`. The covariances of the field are the inner products of these vectors. -/
def waveForm (R : ℕ) (v : Vertex) : root.ball (R + 1) → ℝ := fun w => waveWeight R (tree.dist v w)

theorem waveForm_dotProduct_nearRoot (Z : Site → ℝ) (near : tree.dist root v ≤ 1) :
    waveForm R v ⬝ᵥ nearRoot R Z = wave R Z v := by
  rw [wave_eq_sum Z (s := root.ball (R + 1)) fun w => by simp only [Vertex.mem_ball]; grind [root.dist_triangle v w]]
  exact sum_coe_sort _ fun w => waveWeight R (tree.dist v w) * Z (.vertex w)

/-- The weights offset the doubling of the levels, so every level within reach contributes the same. -/
theorem sum_levels (R a b : ℕ) :
    ∑ k ∈ range (R + 1), 2 ^ k * (waveWeight R (k + a) * waveWeight R (k + b)) =
      (R + 1 - max a b : ℕ) * (√2)⁻¹ ^ (a + b) := by
  have offset : 2 * ((√2)⁻¹ * (√2)⁻¹) = 1 := by rw [← mul_inv, mul_self_sqrt zero_le_two]; norm_num
  have level (k : ℕ) : 2 ^ k * (waveWeight R (k + a) * waveWeight R (k + b)) =
      if k + a ≤ R ∧ k + b ≤ R then (√2)⁻¹ ^ (a + b) else 0 := by
    have : 2 ^ k * ((√2)⁻¹ ^ (k + a) * (√2)⁻¹ ^ (k + b)) = (2 * ((√2)⁻¹ * (√2)⁻¹)) ^ k * (√2)⁻¹ ^ (a + b) := by
      simp only [pow_add, mul_pow]; ac_rfl
    rw [waveWeight, waveWeight, ite_zero_mul_ite_zero, mul_ite, this, offset, one_pow, one_mul, mul_zero]
  have reach : {k ∈ range (R + 1) | k + a ≤ R ∧ k + b ≤ R} = range (R + 1 - max a b) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [sum_congr rfl fun k _ => level k, ← sum_filter, reach, sum_const, card_range, nsmul_eq_mul]

/-- A covariance is the sum of the contributions of the root and of the three branches. -/
theorem waveForm_dotProduct (hu : tree.dist root u ≤ 1) (hv : tree.dist root v ≤ 1) :
    waveForm R u ⬝ᵥ waveForm R v = waveWeight R (tree.dist u root) * waveWeight R (tree.dist v root) +
      ∑ j, (R + 1 - max (tree.dist u (root.step j)) (tree.dist v (root.step j)) : ℕ) *
        (√2)⁻¹ ^ (tree.dist u (root.step j) + tree.dist v (root.step j)) := by
  refine (sum_coe_sort _ fun w => waveWeight R (tree.dist u w) * waveWeight R (tree.dist v w)).trans ?_
  rw [Vertex.sum_ball, sum_comm, add_right_inj]
  refine sum_congr rfl fun j _ => .trans (sum_congr rfl fun k _ => ?_) (sum_levels R _ _)
  rw [sum_congr rfl fun w h => by rw [Vertex.dist_of_mem_level hu h, Vertex.dist_of_mem_level hv h], sum_const,
    Vertex.card_level, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem inv_sqrt_two_pow (n : ℕ) : (√2)⁻¹ ^ n = √2 ^ (n % 2) / 2 ^ ((n + 1) / 2) := by
  rw [inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
    show n % 2 + n = 2 * ((n + 1) / 2) by omega, pow_mul, sq_sqrt zero_le_two]

/-- The variance of the field. -/
theorem wave_variance (near : tree.dist root v ≤ 1) : waveForm R v ⬝ᵥ waveForm R v = 1 + 3 / 2 * R := by
  simp only [waveForm_dotProduct near near, Fin.sum_univ_three, waveWeight, inv_sqrt_two_pow]
  obtain rfl | ⟨i, rfl⟩ := Vertex.eq_or_step_of_dist_le_one near
  · norm_num; ring
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals cases R <;> simp [div_mul_div_comm] <;> ring

/-- The covariance at distance 1. -/
theorem wave_covariance_one (i : Fin 3) : waveForm R root ⬝ᵥ waveForm R (root.step i) = √2 * R := by
  rw [waveForm_dotProduct (by simp) (by simp)]
  simp only [Fin.sum_univ_three, waveWeight, inv_sqrt_two_pow]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals cases R <;> simp <;> ring

/-- The covariance at distance 2. -/
theorem wave_covariance_two (pos : 1 ≤ R) : waveForm R (root.step 0) ⬝ᵥ waveForm R (root.step 1) = (5 * R - 3) / 4 := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' pos
  rw [waveForm_dotProduct (by simp) (by simp)]
  simp only [Fin.sum_univ_three, waveWeight, inv_sqrt_two_pow]
  simp
  linear_combination mul_self_sqrt zero_le_two / 4

/-! ## Signs -/

/-- The Gaussians near the root form a standard Gaussian vector. -/
theorem gaussians_nearRoot {A : Set (root.ball (R + 1) → ℝ)} (measurable : MeasurableSet A) :
    gaussians Site {Z | nearRoot R Z ∈ A} = stdGaussian _ A := by
  rw [← gaussians_eq_stdGaussian (ι := root.ball (R + 1)),
    ← gaussians_map_comp (e := fun w : root.ball (R + 1) => Site.vertex w) fun _ _ h => Subtype.ext (Site.vertex.inj h)]
  exact (Measure.map_apply (measurable_comp_right _) measurable).symm

theorem ae_dotProduct_nearRoot_ne_zero {a : root.ball (R + 1) → ℝ} (pos : 0 < a ⬝ᵥ a) :
    ∀ᵐ Z ∂gaussians Site, a ⬝ᵥ nearRoot R Z ≠ 0 :=
  (gaussians_nearRoot (A := {x | ¬¬a ⬝ᵥ x = 0}) (by measurable_set)).trans (ae_dotProduct_ne_zero pos)

theorem disagreement_eq (a b : root.ball (R + 1) → ℝ) :
    disagreement a b = (gaussians Site).real {Z | ¬(0 ≤ a ⬝ᵥ nearRoot R Z ↔ 0 ≤ b ⬝ᵥ nearRoot R Z)} :=
  congrArg ENNReal.toReal (gaussians_nearRoot (measurableSet_signsDiffer a b)).symm

/-- The field is almost never zero. -/
theorem ae_wave_ne_zero (R : ℕ) : ∀ᵐ Z ∂gaussians Site, wave R Z root ≠ 0 := by
  simpa [waveForm_dotProduct_nearRoot] using
    ae_dotProduct_nearRoot_ne_zero (a := waveForm R root) (by rw [wave_variance (by simp)]; positivity)

/-- The probability that the field has different signs at two neighbors. -/
theorem wave_signs_differ (R : ℕ) :
    (gaussians Site).real {Z | ¬(0 ≤ wave R Z root ↔ 0 ≤ wave R Z root')} = arccos (√2 * R / (1 + 3 / 2 * R)) / π := by
  rw [← wave_covariance_one 0, ← sheppard (by positivity) (wave_variance (by simp)) (wave_variance (by simp))]
  simp [disagreement_eq, waveForm_dotProduct_nearRoot, root'_eq]

/-- The variance of the sum of the fields at the two ends of an edge. -/
theorem edge_variance (R : ℕ) (i : Fin 3) :
    (waveForm R (root.step i) + waveForm R root) ⬝ᵥ (waveForm R (root.step i) + waveForm R root) =
      2 + (3 + 2 * √2) * R := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, wave_variance (by simp), wave_variance (by simp),
    dotProduct_comm, wave_covariance_one]
  ring

/-- The sum on an edge is almost never zero. -/
theorem ae_edge_ne_zero (R : ℕ) (i : Fin 3) : ∀ᵐ Z ∂gaussians Site, wave R Z (root.step i) + wave R Z root ≠ 0 := by
  simpa [waveForm_dotProduct_nearRoot] using
    ae_dotProduct_nearRoot_ne_zero (lt_of_lt_of_eq (by positivity) (edge_variance R i).symm)

/-- The probability that these sums have different signs on two adjacent edges. -/
theorem edge_signs_differ (pos : 1 ≤ R) :
    (gaussians Site).real
        {Z | ¬(0 ≤ wave R Z (root.step 0) + wave R Z root ↔ 0 ≤ wave R Z (root.step 1) + wave R Z root)} =
      arccos ((1 / 4 + (11 / 4 + 2 * √2) * R) / (2 + (3 + 2 * √2) * R)) / π := by
  have covariance : (waveForm R (root.step 0) + waveForm R root) ⬝ᵥ (waveForm R (root.step 1) + waveForm R root) =
      1 / 4 + (11 / 4 + 2 * √2) * R := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, wave_covariance_two pos, wave_variance (by simp),
      dotProduct_comm, wave_covariance_one, wave_covariance_one]
    ring
  rw [← covariance, ← sheppard (by positivity) (edge_variance R 0) (edge_variance R 1)]
  simp [disagreement_eq, waveForm_dotProduct_nearRoot]

end Bisection
