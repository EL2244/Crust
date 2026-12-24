import Toolkit.HintsAndSecrets.BitSecret.LeftoverHash
import Toolkit.HintsAndSecrets.BitSecret.OneInnerProduct
/-!
# Step 3: the inner product is nearly uniform

An entry of `S' s` is the inner product of a small row `w` with a binary vector. As an integer it is within about `√(η n)` of
`∑ wⱼ / 2`, whatever the secret is, so it reveals about `log √(η n)` bits and not `log q`. To make this precise, take for the
weights in the leftover hash lemma a logistic distribution with that center, for each row.
-/
namespace Toolkit.BitSecret
noncomputable section
open Classical Law Matrix Real
open Fintype (card)
variable {n k : Type} [Fintype n] [Fintype k]

/-! ## The logistic distribution -/

/-- The probability of the interval of length `1` around `y`, under the logistic distribution with
center `0` and scale `t`. -/
def logistic (t y : ℝ) : ℝ := sigmoid ((y + 1 / 2) / t) - sigmoid ((y - 1 / 2) / t)

theorem logistic_eq (t y : ℝ) : logistic t y = sinh (1 / (2 * t)) / (cosh (y / t) + cosh (1 / (2 * t))) := by
  simp only [logistic, sigmoid_def, add_div y, sub_div y, div_div, sinh_eq, cosh_eq, Real.exp_neg, exp_add, exp_sub]
  have := exp_pos (y / t)
  have := exp_pos (1 / (2 * t))
  generalize exp (y / t) = a, exp (1 / (2 * t)) = b at *
  field_simp
  ring

/-- The logistic distribution with any center, rounded to the nearest integer. -/
theorem logistic_weights {t : ℝ} (pos : 0 < t) (center : ℝ) : Weights fun x : ℤ => logistic t (x - center) where
  pos x := by
    have half : 0 < 1 / (2 * t) := by positivity
    rw [logistic_eq]
    exact div_pos (half.trans_le (self_le_sinh_iff.2 half.le)) (add_pos (cosh_pos _) (cosh_pos _))
  sum_le T := by
    -- The intervals around the points of `T` are disjoint.
    have below : ∀ N : ℤ, (∀ x ∈ T, x < N) → ∑ x ∈ T, logistic t (x - center) ≤ sigmoid ((N - center - 1 / 2) / t) := by
      induction T using Finset.induction_on_max with
      | empty => exact fun N _ => sigmoid_nonneg _
      | insert a T largest ih =>
        intro N less
        have : (a : ℝ) + 1 ≤ N := by exact_mod_cast less a (Finset.mem_insert_self a T)
        have ends : a - center + 1 / 2 ≤ N - center - 1 / 2 := by linarith
        rw [Finset.sum_insert fun mem => (largest a mem).false, logistic]
        linarith [ih a largest, sigmoid_le (div_le_div_of_nonneg_right ends pos.le)]
    refine (below ((T.sup Int.natAbs : ℕ) + 1) fun x mem => ?_).trans (sigmoid_le_one _)
    have := Finset.le_sup (f := Int.natAbs) mem
    omega

/-! ## One row -/

theorem ex_exp_binomial (η : ℕ) (τ : ℝ) : ((Bin η).ex fun x => exp (τ * x)) = cosh (τ / 2) ^ (2 * η) := by
  induction η with
  | zero => simp [ex_Bin_zero]
  | succ η ih =>
    rw [ex_Bin_succ, mul_add_one, pow_add, ← ih, ← ex_mul_const]
    refine ex_congr _ fun x => ?_
    have halves : exp τ = exp (τ / 2) * exp (τ / 2) := by rw [← exp_add, add_halves]
    have := exp_pos (τ / 2)
    push_cast
    rw [mul_sub, mul_add, mul_one, exp_sub, exp_add, cosh_eq, Real.exp_neg, halves]
    field_simp
    ring

/-- The deviation `T = ⟨w, s⟩ - ∑ wⱼ / 2` of a binomial row `w` is subgaussian, with variance `η n / 8`. -/
theorem ex_exp_deviation (η : ℕ) {s : n → ℤ} (binary : IsBinary s) (τ : ℝ) :
    (((Bin η).iid n).ex fun w => exp (τ * ((w ⬝ᵥ s : ℤ) - ∑ j, (w j : ℝ) / 2))) ≤ exp (η * card n / 8 * τ ^ 2 / 2) := by
  have factors (w : n → ℤ) : exp (τ * ((w ⬝ᵥ s : ℤ) - ∑ j, (w j : ℝ) / 2)) = ∏ j, exp (τ * (s j - 1 / 2) * w j) := by
    rw [← exp_sum, dotProduct, Int.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun j _ => by push_cast; ring)
  have entry (j : n) : cosh (τ * (s j - 1 / 2) / 2) = cosh (τ / 4) := by
    rcases binary j with h | h
    · rw [← cosh_neg, h]; congr 1; push_cast; ring
    · rw [h]; congr 1; push_cast; ring
  rw [ex_congr _ factors, ex_pi_prod _ fun j (x : ℤ) => exp (τ * (s j - 1 / 2) * x)]
  simp only [ex_exp_binomial, entry, Finset.prod_const, Finset.card_univ, ← pow_mul]
  refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _).trans_eq ?_
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- The weights for the row `w`: the paper's `μ_w`. -/
def rowWeight (η : ℕ) (w : n → ℤ) (x : ℤ) : ℝ := logistic √(η * card n / 8) (x - ∑ j, (w j : ℝ) / 2)

theorem exp_half_le : exp (1 / 2) ≤ 16 / 9 := by
  have quarter : exp (1 / 4) ≤ 4 / 3 :=
    (exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le.trans (by norm_num)
  rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, exp_add]
  exact (mul_self_le_mul_self (exp_pos _).le quarter).trans (by norm_num)

/-- One row costs the factor `1 + 2 √(η n)`. -/
theorem row_leaks_little {η : ℕ} (pos : (0 : ℝ) < η * card n) {s : n → ℤ} (binary : IsBinary s) :
    (((Bin η).iid n).ex fun w => (rowWeight η w (w ⬝ᵥ s))⁻¹) ≤ 1 + 2 * √(η * card n) := by
  have moment := ex_exp_deviation η binary
  unfold rowWeight
  generalize (η : ℝ) * card n = v at pos moment
  have t_pos : 0 < √(v / 8) := sqrt_pos.2 (by linarith)
  have t_sq : √(v / 8) ^ 2 = v / 8 := sq_sqrt (by linarith)
  have t_le : 14 / 5 * √(v / 8) ≤ √v := le_sqrt_of_sq_le (by rw [mul_pow, t_sq]; linarith)
  generalize √(v / 8) = t at t_pos t_sq t_le
  have mean_cosh : (((Bin η).iid n).ex fun w => cosh (((w ⬝ᵥ s : ℤ) - ∑ j, (w j : ℝ) / 2) / t)) ≤ exp (1 / 2) := by
    have exponent : v / 8 * t⁻¹ ^ 2 / 2 = 1 / 2 := by rw [← t_sq]; field_simp
    have up := moment t⁻¹
    have down := moment (-t⁻¹)
    simp only [neg_sq, exponent, neg_mul, inv_mul_eq_div] at up down
    simp only [cosh_eq, div_eq_mul_inv (_ + _) (2 : ℝ), ex_mul_const, ex_add]
    linarith
  have half : 0 < 1 / (2 * t) := by positivity
  have sinh_ge := self_le_sinh_iff.2 half.le
  have cosh_le : cosh (1 / (2 * t)) - sinh (1 / (2 * t)) ≤ 1 := by
    rw [cosh_sub_sinh]; exact exp_le_one_iff.2 (by linarith)
  simp only [logistic_eq, inv_div]
  simp only [div_eq_mul_inv _ (sinh _), ex_mul_const, ex_add, ex_const]
  calc _ ≤ (16 / 9 + 1 + sinh (1 / (2 * t))) / sinh (1 / (2 * t)) := by
        rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by linarith [exp_half_le]) (by linarith)
    _ ≤ (16 / 9 + 1) / (1 / (2 * t)) + 1 := by
        rw [add_div _ (sinh _), div_self (by linarith)]
        exact add_le_add (div_le_div_of_nonneg_left (by norm_num) half sinh_ge) le_rfl
    _ ≤ 1 + 2 * √v := by rw [div_div_eq_mul_div]; linarith

/-! ## All rows -/

/-- Given `k` binomial rows, their inner products with `s`, and `z`, the inner product `⟨z, s⟩` is nearly uniform. -/
theorem inner_product_nearly_uniform {R : Type} [CommRing R] [Finite R] {σ : Law (n → R)} {η : ℕ} {γ : ℝ}
    (pos : (0 : ℝ) < η * card n) (binary : ∀ s ∈ σ.support, IsBinary s) (entropy : ∀ s, σ.mass s ≤ γ) :
    NearlyUniform σ (entries k n (inRing R (Bin η))) (√(Nat.card R * (1 + 2 * √(η * card n)) ^ card k * γ) / 2) := by
  intro f test
  -- The matrix `S'` and the vector `S' s` are images of integer ones.
  let rows := ((Bin η).iid n).iid k
  let bits (s : n → R) (j : n) : ℤ := if s j = 1 then 1 else 0
  let f' (S : k → n → ℤ) (v : k → ℤ) := f (of fun i j => S i j) fun i => v i
  have in_integers : (σ.ex fun s => (entries k n (inRing R (Bin η))).ex fun S' => bias (f S' (S' *ᵥ s)) s)
      = rows.ex fun S => σ.ex fun s => bias (f' S fun i => S i ⬝ᵥ bits s) s := by
    have cast : ((inRing R (Bin η)).iid n).iid k = rows.map fun S i j => (S i j : R) := by
      simp only [rows, inRing, iid, pi_map]
    rw [ex_comm rows, entries_eq_rows, cast]
    simp only [ex_map]
    refine ex_congr_support _ fun s possible => ex_congr _ fun S => ?_
    refine congrArg (fun v => bias (f _ v) s) (funext fun i => ?_)
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, bits]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · simp [h]
    · simp [(binary s possible j).resolve_right h]
  -- The rows are independent, so their factors multiply.
  have weights (w : n → ℤ) : Weights (rowWeight η w) := logistic_weights (sqrt_pos.2 (by linarith)) _
  have all_rows (s : n → R) :
      (rows.ex fun S => (∏ i, rowWeight η (S i) (S i ⬝ᵥ bits s))⁻¹) ≤ (1 + 2 * √(η * card n)) ^ card k := by
    simp only [← Finset.prod_inv_distrib]
    rw [ex_pi_prod _ fun _ w => (rowWeight η w (w ⬝ᵥ bits s))⁻¹, Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀ (ex_nonneg _ _ fun w => (inv_pos.2 ((weights w).pos _)).le)
      (row_leaks_little pos fun j => (ite_eq_or_eq _ _ _).symm) _
  have q_nonneg : (0 : ℝ) ≤ Nat.card R / 4 := by positivity
  have square := calc (rows.ex fun S => σ.ex fun s => bias (f' S fun i => S i ⬝ᵥ bits s) s) ^ 2
    _ ≤ rows.ex fun S => σ.ex fun s => Nat.card R / 4 * σ.mass s * (∏ i, rowWeight η (S i) (S i ⬝ᵥ bits s))⁻¹ :=
      (ex_sq_le _ _).trans <| ex_mono _ fun S =>
        leftover_hash_with_view (f := f' S) binary (fun s i => S i ⬝ᵥ bits s) (.prod fun i => weights (S i))
          fun _ => test _ _
    _ ≤ Nat.card R / 4 * γ * (1 + 2 * √(η * card n)) ^ card k := by
      rw [ex_comm]
      refine ex_le_const _ fun s => ?_
      rw [ex_const_mul]
      exact (mul_le_mul_of_nonneg_left (all_rows s) (mul_nonneg q_nonneg (σ.mass_nonneg s))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (entropy s) q_nonneg) (by positivity))
  refine (congrArg abs in_integers).trans_le ((le_div_iff₀ two_pos).2 (le_sqrt_of_sq_le ?_))
  rw [mul_pow, sq_abs]
  linarith

end
end Toolkit.BitSecret
