import CollisionMemory.Short.Sandwich
import CollisionMemory.Short.Arithmetic
import CollisionMemory.Clusters.Tiers
import CollisionMemory.Model.Outputs
import CollisionMemory.Dial.Coefficients

/-!
# The size of a short computation (Lemma 10.8)

Whatever its memory, a computation with `t` queries has size `exp O(t^(3/2) |Im θ|)`. This is the cube-root bound, in the
form that the induction starts from. It also does the work of Lemma 6.14.

As in the paper, we put an exponential weight on the number of particles, and lower the weight a little at each query. The
paper then expands the query in a Dyson series. Instead we squeeze a norm for which the query is exactly unitary between the
norms before and after it (`Short/Sandwich.lean`). No operator on Fock space is needed. The price is the constant 2.81 in
place of 2.01, which the later steps win back.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset ComplexConjugate
variable {X Y Γ E : Type} [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype E]

namespace Short

/-- With `s` queries still to come, each particle has the weight `1 + sε`. The costs of the first `n` queries add up. -/
theorem form_state_le (c : Clusters Γ) (total : ∑ y, c.rate y ≤ 0.1825) (A : Computation X Γ) {θ : ℂ} {x μ ε η t : ℝ}
    (h : Scales θ x μ ε η) (weight_le : t * ε ≤ 2.56 * μ) (drift_le : t * η ≤ 0.0002) (n : ℕ) :
    ∀ (s : ℝ) (κ : ℂ), 0 ≤ s → s + n ≤ t → ‖κ * hit θ - 1‖ ≤ ‖θ‖ ^ 2 + s * (9 * (η * μ)) →
      form (kernel c (weighted θ ((1 + s * ε) / ‖θ‖ ^ 2) κ)) (A.state n) ≤
        Real.exp (n * (2.372 * μ + 38 * ‖θ‖ ^ 2) + 0.365 * (ε ^ 2 / μ) * ((s + n) ^ 3 - s ^ 3) / 3) := by
  have μ_pos := h.μ_pos
  induction n with
  | zero =>
    intro s κ _ _ _
    rw [show A.state 0 = fun _ => A.state 0 highest from rfl, form_const, (A.isState_state 0 highest).normSq_eq]
    · simp
    · simp [kernel, c.prior_highest, exposed_highest, weighted, miss, miss₂]
  | succ n ih =>
    intro s κ nonneg le near
    push_cast at le ⊢
    have next : s + 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨κ', near', step⟩ := h.step (mul_nonneg nonneg h.ε_nonneg)
      (by linarith [mul_le_mul_of_nonneg_right next h.ε_nonneg]) near
      (by linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right next h.η_nonneg).trans drift_le) μ_pos.le])
    rw [← add_one_mul s ε] at step
    obtain ⟨C, C_nonneg, C_le, sandwich⟩ := step.sandwich (X := X) c total
    refine (sandwich.form_state_succ A n).trans <|
      (mul_le_mul_of_nonneg_left (ih (s + 1) κ' (by linarith) (by linarith) (by linarith)) C_nonneg).trans <|
      (mul_le_mul_of_nonneg_right C_le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, mul_pow, mul_div_assoc]
    have room : 0 ≤ ε ^ 2 / μ * (3 * s + 1) := by positivity
    generalize ε ^ 2 / μ = z at room ⊢
    linarith only [room]

/-- The best choice is `μ = 1.772 x √t`. Here `T` is `√t`. -/
theorem scales {θ : ℂ} {T x : ℝ} (pos : 0 < ‖θ‖) (one_le : 1 ≤ T) (small : ‖θ‖ * T ≤ 1e-4)
    (hx : x = |θ.im| + 10 * ‖θ‖ ^ 2 * T) : Scales θ x (1.772 * (x * T)) (4.52 * x / T) (1.13 * ‖θ‖ / T) := by
  have T_pos : 0 < T := by linarith
  have le_x : 10 * ‖θ‖ ^ 2 ≤ x := by linarith [abs_nonneg θ.im, mul_le_mul_of_nonneg_left one_le (sq_nonneg ‖θ‖)]
  have x_pos : 0 < x := by linarith [pow_pos pos 2]
  have x_le : x * T ≤ 1.001 * ‖θ‖ * T := mul_le_mul_of_nonneg_right
    (by linarith [Complex.abs_im_le_norm θ, mul_le_mul_of_nonneg_left small pos.le]) T_pos.le
  refine ⟨pos, ?_, by linarith, ?_, by positivity, ?_, by positivity, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left one_le x_pos.le]
  · linarith [mul_le_mul_of_nonneg_left x_le pos.le, mul_pos (pow_pos pos 2) T_pos]
  · rw [div_mul_eq_mul_div, le_div_iff₀ T_pos]
    linarith [mul_pos (pow_pos x_pos 2) T_pos]
  · rw [div_mul_eq_mul_div, le_div_iff₀ T_pos]
    linarith [mul_pos (mul_pos pos x_pos) T_pos]
  · rw [div_le_iff₀ T_pos]
    linarith [mul_le_mul_of_nonneg_left one_le pos.le]

/-- With no weight, the weighted norm is the size. -/
theorem size_eq (c : Clusters Γ) {θ : ℂ} (ne : θ ≠ 0) (G : (X → Γ) → Ket E) :
    (c.dial X).size G θ = √(form (kernel c (weighted θ (1 / ‖θ‖ ^ 2) (1 / θ ^ 2))) G) := by
  have ne' : conj θ ≠ 0 := by simpa using ne
  have exponent (A' A : Finset X) : pairExponent (conj θ) θ A' A = weighted θ (1 / ‖θ‖ ^ 2) (1 / θ ^ 2) A' A := by
    simp only [pairExponent, meanExponent_eq ne, meanExponent_eq ne', link_eq ne' ne, weighted, map_mul, map_sub, map_one,
      map_div₀, map_pow, conj_miss]
    push_cast
    rw [← Complex.conj_mul']
    ring
  simp only [Dial.size, Dial.overlap, form_eq, c.pair_eq, hat_star, Clusters.pairKernel, kernel, exponent]

theorem size_le (c : Clusters Γ) (total : ∑ y, c.rate y ≤ 0.1825) {t D : ℕ} {G : (X → Γ) → Ket E} (state : QueryState t D G)
    (one_le : 1 ≤ t) {θ : ℂ} (ne : θ ≠ 0) (small : ‖θ‖ * √t ≤ 1e-4) :
    (c.dial X).size G θ ≤ Real.exp (2.81 * t * √t * |θ.im| + 100 * (t * ‖θ‖) ^ 2) := by
  obtain ⟨A, n, V, le, -, isometry, rfl⟩ := state
  have pos := norm_pos_iff.2 ne
  have root_one : 1 ≤ √(t : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast one_le)
  have root := Real.sq_sqrt (Nat.cast_nonneg t)
  replace le : (n : ℝ) ≤ t := by exact_mod_cast le
  generalize √(t : ℝ) = T at *
  rw [← root] at le ⊢
  have T_pos : 0 < T := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = |θ.im| + 10 * ‖θ‖ ^ 2 * T := ⟨_, rfl⟩
  have x_pos : 0 < x := by rw [hx]; positivity
  have h := scales pos root_one small hx
  have bound := form_state_le c total A h (t := T ^ 2)
    (by rw [← mul_div_assoc, div_le_iff₀ T_pos]; linarith [mul_pos x_pos (pow_pos T_pos 2)])
    (by rw [← mul_div_assoc, div_le_iff₀ T_pos]; linarith [mul_le_mul_of_nonneg_right small T_pos.le])
    n 0 (1 / θ ^ 2) le_rfl (by linarith) (by
      rw [show 1 / θ ^ 2 * hit θ - 1 = (hit θ - θ ^ 2) / θ ^ 2 by field_simp, norm_div, norm_pow,
        div_le_iff₀ (by positivity)]
      linarith [norm_hit_sub h.small])
  rw [zero_mul, add_zero, zero_add] at bound
  have same (k : (X → Γ) → (X → Γ) → ℂ) : form k (fun f => V *ᵥ A.state n f) = form k (A.state n) := by
    simp only [form, isometry.braket_mulVec]
  rw [size_eq c ne, same, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine bound.trans (Real.exp_le_exp.2 ?_)
  calc _ ≤ T ^ 2 * (2.372 * (1.772 * (x * T)) + 38 * ‖θ‖ ^ 2) +
        0.365 * ((4.52 * x / T) ^ 2 / (1.772 * (x * T))) * ((T ^ 2) ^ 3 - 0 ^ 3) / 3 := by gcongr
    _ = (2.372 * 1.772 + 0.365 * 4.52 ^ 2 / 1.772 / 3) * (x * T ^ 3) + 38 * (T * ‖θ‖) ^ 2 := by field_simp; ring
    _ ≤ _ := by
      rw [hx]
      push_cast
      linarith only [mul_nonneg (abs_nonneg θ.im) (pow_pos T_pos 3).le, sq_nonneg (T * ‖θ‖),
        mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) root_one) (sq_nonneg (T * ‖θ‖))]

end Short

/-- **The base case.** -/
theorem size_short [Fintype Y] [Nonempty Y] {B t D : ℕ} [NeZero B] {G : (X → Y) → Ket E} (state : QueryState t D G)
    (one_le : 1 ≤ t) {θ : ℂ} (small : ‖θ‖ * √t ≤ 1e-4) :
    (collisionDial X Y B).size G θ ≤ Real.exp (2.81 * t * √t * |θ.im| + 100 * (t * ‖θ‖) ^ 2) := by
  by_cases zero : θ = 0
  · simpa [zero] using ((collisionDial X Y B).size_real state.isState 0).le
  · exact Short.size_le (tiers Y B) sum_rate_le (state.substitute id fun _ r => (rank.symm r).2) one_le zero small

end CollisionMemory
