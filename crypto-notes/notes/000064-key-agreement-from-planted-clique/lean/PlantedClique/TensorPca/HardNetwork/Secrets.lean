import PlantedClique.Gaussians.Spheres
import PlantedClique.TensorPca.Networks
import PlantedClique.TensorPca.RandomMeans
import Shared.LinearAlgebra.GrowthTactic

/-!
# The secret and its spike

A uniform unit vector is nearly always *flat*: it has no large coordinate. Then the entries of its spike are small
enough to be the means of signs, even at the threshold. The later files fix a flat secret and work with finite
probability only. Their bounds are then averaged over the secret by the rules for `FlatMeanLE`.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {m : ℕ} {γ τ : ℝ} {v : Fin m → ℝ}

/-- The tensor `τ v ⊗ v ⊗ v`. -/
def spike (τ : ℝ) (v : Fin m → ℝ) (c : Triple m) : ℝ := τ * ∏ d, v (c d)

@[fun_prop] theorem measurable_spike {α : Type} [MeasurableSpace α] (τ : ℝ) {v : α → Fin m → ℝ} (hv : Measurable v)
    (c : Triple m) : Measurable fun a => spike τ (v a) c := by
  unfold spike; fun_prop

theorem threshold_le (m : ℕ) [NeZero m] : threshold m ≤ m :=
  Real.rpow_le_self_of_one_le (Nat.one_le_cast.2 (NeZero.pos m)) (by norm_num)

theorem threshold_pow (m k : ℕ) : threshold m ^ k = (m : ℝ) ^ (3 * k / 4 : ℝ) := by
  rw [threshold, ← Real.rpow_mul_natCast m.cast_nonneg, div_mul_eq_mul_div]

theorem abs_mul_threshold_le [NeZero m] (pos : 0 < γ) (weak : γ ≤ 1) : |γ * threshold m| ≤ threshold m :=
  (abs_of_pos (mul_pos pos (threshold_pos m))).trans_le (mul_le_of_le_one_left (threshold_pos m).le weak)

/-! ## Flat secrets -/

/-- A unit vector whose coordinates are not much larger than `1 / √m`. -/
def Flat (v : Fin m → ℝ) : Prop := l2Norm v = 1 ∧ ∀ i, |v i| ≤ (m : ℝ) ^ (-0.45 : ℝ)

/-- Up to the threshold, the spike of a flat secret has small entries. -/
theorem Flat.abs_spike_le [NeZero m] (flat : Flat v) (weak : |τ| ≤ threshold m) (c : Triple m) :
    |spike τ v c| ≤ (m : ℝ) ^ (-0.6 : ℝ) := by
  have pos := threshold_pos m
  grw [spike, abs_mul, abs_prod, weak, flat.2]
  simp only [threshold, Fin.prod_univ_three, ← Real.rpow_add (Nat.cast_pos.2 (NeZero.pos m))]
  norm_num

theorem Flat.abs_spike_le_one [NeZero m] (flat : Flat v) (weak : |τ| ≤ threshold m) (c : Triple m) :
    |spike τ v c| ≤ 1 :=
  (flat.abs_spike_le weak c).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 (NeZero.pos m)) (by norm_num))

/-- Markov's inequality for a high moment of one coordinate. -/
theorem pr_coordinate_gt_le (i : Fin m) (q : ℕ) {t : ℝ} (pos : 0 < t) :
    ((sphere (Fin m)).pr fun v => t < |v i|) ≤ (2 * q / m / t ^ 2) ^ q := by
  have moment : (sphere (Fin m)).MeanLE (fun v => v i ^ (2 * q)) ((2 * q / m) ^ q) := by
    simpa using meanLE_sphere_dotProduct_pow (a := Pi.single i 1) (by simp) q
  rw [div_pow, ← pow_mul]
  exact moment.markov (by positivity) fun v big => by grw [big.le, (even_two_mul q).pow_abs]

/-- A uniform unit vector is flat, except with negligible probability. -/
theorem pr_not_flat_le (C : ℕ) : ∀ᶠ m : ℕ in atTop, (sphere (Fin m)).pr (¬Flat ·) ≤ 1 / (m : ℝ) ^ C := by
  -- Each step in `q` gains a factor of about `m ^ 0.1` in the bound for one coordinate, so eleven steps gain `m`.
  have small (q : ℕ) : ∀ᶠ m : ℕ in atTop, (2 * q / m / ((m : ℝ) ^ (-0.45 : ℝ)) ^ 2) ^ 11 ≤ 1 / (m : ℝ) := by growth
  filter_upwards [small (11 * (C + 1)), eventually_gt_atTop 0] with m small large
  have : NeZero m := ⟨large.ne'⟩
  have tail (i : Fin m) : ((sphere (Fin m)).pr fun v => (m : ℝ) ^ (-0.45 : ℝ) < |v i|) ≤ (1 / m) ^ (C + 1) := by
    grw [pr_coordinate_gt_le i (11 * (C + 1)) (by positivity), pow_mul, small]
  calc _ ≤ (sphere (Fin m)).pr fun v => ¬l2Norm v = 1 ∨ ∃ i, (m : ℝ) ^ (-0.45 : ℝ) < |v i| :=
        Random.pr_mono _ fun v peaked => by simpa only [Flat, not_and_or, not_forall, not_le] using peaked
    _ ≤ ∑ _i : Fin m, (1 / (m : ℝ)) ^ (C + 1) := by
        grw [Random.pr_or_le, Random.pr_not_eq_zero ae_sphere, zero_add, Random.pr_exists_le, tail]
    _ = _ := by simp [pow_succ, field]

/-! ## Averaging over the secret -/

/-- The flat secrets contribute at most `ε` to the mean of `f`. This is an upper integral, so `f` need not be known to
be measurable. -/
def FlatMeanLE (ε : ℝ) (f : (Fin m → ℝ) → ℝ) : Prop := ∃ g, (sphere (Fin m)).MeanLE g ε ∧ ∀ v, Flat v → f v ≤ g v

namespace FlatMeanLE

variable {f f' : (Fin m → ℝ) → ℝ} {a b ε ε' : ℝ}

/-- A mean over signs is a measurable function of the secret, so its own mean is a bound. -/
theorem of_signs {I : Type} [Fintype I] {μ : (Fin m → ℝ) → I → ℝ} (measurable : Measurable μ) {φ : (I → Bool) → ℝ}
    (nonneg : ∀ y, 0 ≤ φ y) :
    FlatMeanLE ((sphere (Fin m)).ex fun v => (signs (μ v)).ex φ) fun v => (signs (μ v)).ex φ := by
  classical
  have mean := measurable_ex_signs measurable φ
  refine ⟨_, .of_nonneg ?_ (fun _ => Law.ex_nonneg _ _ nonneg) le_rfl mean, fun _ _ => le_rfl⟩
  exact .of_bounded mean fun _ => Law.abs_ex_le_const _ (norm_le_pi_norm φ)

theorem mono (h : FlatMeanLE ε f) (le : ∀ v, Flat v → f' v ≤ f v) (more : ε ≤ ε') : FlatMeanLE ε' f' :=
  let ⟨g, mean, above⟩ := h
  ⟨g, mean.mono more, fun v flat => (le v flat).trans (above v flat)⟩

theorem affine (h : FlatMeanLE ε f) (ha : 0 ≤ a) (hb : 0 ≤ b) : FlatMeanLE (a * (ε + b)) fun v => a * (f v + b) :=
  let ⟨g, mean, above⟩ := h
  ⟨_, (mean.add (.const hb)).const_mul ha, fun v flat => by grw [← above v flat]⟩

theorem add_const (h : FlatMeanLE ε f) (hb : 0 ≤ b) : FlatMeanLE (ε + b) fun v => f v + b := by
  simpa only [one_mul] using h.affine zero_le_one hb

/-- The other secrets contribute little to the mean of a bounded function. -/
theorem ex_le (h : FlatMeanLE ε f) (measurable : Measurable f) (bounded : ∀ v, |f v| ≤ 1) :
    (sphere (Fin m)).ex f ≤ ε + (sphere (Fin m)).pr (¬Flat ·) := by
  classical
  obtain ⟨g, mean, above⟩ := h
  have total := mean.abs.add (.indicator (E := (¬Flat ·)) le_rfl (by unfold Flat; fun_prop))
  refine (integral_mono (.of_bounded measurable bounded) total.integrable fun v => ?_).trans
    (le_of_abs_le total.abs_ex_le)
  have := above v
  have := bounded v
  grind

end FlatMeanLE

end PlantedClique.Pca.HardNetwork
