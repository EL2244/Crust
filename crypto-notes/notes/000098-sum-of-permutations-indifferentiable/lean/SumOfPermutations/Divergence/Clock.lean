import SumOfPermutations.Graph
import Shared.LinearAlgebra.Estimates

/-!
# A finite substitute for an exponential time

The race of Section 12.1 uses an exponential time `τ` only through its first two moments and the identity
`E exp(-u τ) = 1 / (1 + u)`, and of that identity it needs only `≤`. A law with finite support has these properties, so no
integrals are needed.
-/

noncomputable section
namespace SumOfPermutations
open Real (exp log)

structure IsClock (η : ℝ) (clock : Law ℝ) : Prop where
  nonneg : ∀ τ ∈ clock.support, 0 ≤ τ
  mean : (clock.ex fun τ => τ) = 1
  sq_le : (clock.ex fun τ => τ ^ 2) ≤ 2
  le_sq : 2 - η ≤ clock.ex fun τ => τ ^ 2
  laplace : ∀ u, -1 < u → (clock.ex fun τ => Real.exp (-(u * τ))) ≤ 1 / (1 + u)

/-- Every `h` units of time the clock rings with probability `h`. After `k` silent chances it waits one unit, and
rings. -/
def geometricClock (h : ℝ) : ℕ → Law ℝ
  | 0 => .pure 1
  | k + 1 => (coin h).bind fun rings => if rings then .pure h else (geometricClock h k).map (h + ·)

theorem isClock_geometricClock {h : ℝ} (pos : 0 < h) (le : h ≤ 1) (k : ℕ) :
    IsClock (h + (1 - h) ^ k) (geometricClock h k) := by
  have silent : 0 ≤ 1 - h := by linarith
  induction k with
  | zero =>
    refine ⟨by simp [geometricClock], rfl, by norm_num [geometricClock], ?_, fun u hu => ?_⟩
    · simp only [geometricClock, Law.ex_pure]
      linarith
    · simpa [geometricClock] using Real.exp_neg_le_inv_one_add hu
  | succ k ih =>
    have step (f : ℝ → ℝ) :
        (geometricClock h (k + 1)).ex f = h * f h + (1 - h) * (geometricClock h k).ex fun τ => f (h + τ) := by
      simp [geometricClock, ex_coin pos.le le]
    have square : ((geometricClock h (k + 1)).ex fun τ => τ ^ 2) =
        2 * h - h ^ 2 + (1 - h) * (geometricClock h k).ex fun τ => τ ^ 2 := by
      simp only [step, add_sq, Law.ex_add, Law.ex_const, Law.ex_const_mul _ (2 * h) fun τ => τ, ih.mean]
      ring
    refine ⟨fun τ hτ => ?_, ?_, ?_, ?_, fun u hu => ?_⟩
    · obtain ⟨_ | _, -, hτ⟩ := Law.mem_support_bind.1 hτ
      · obtain ⟨rest, hrest, rfl⟩ := Law.mem_support_map.1 hτ
        exact add_nonneg pos.le (ih.nonneg rest hrest)
      · obtain rfl : τ = h := by simpa using hτ
        exact pos.le
    · rw [step, Law.ex_add, Law.ex_const, ih.mean]
      ring
    · linarith [mul_le_mul_of_nonneg_left ih.sq_le silent, sq_nonneg h]
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih.le_sq silent]
    · have hu' : 0 < 1 + u := by linarith
      simp only [step, mul_add, neg_add, Real.exp_add, Law.ex_const_mul]
      calc _ ≤ h * exp (-(u * h)) + (1 - h) * (exp (-(u * h)) * (1 / (1 + u))) := by gcongr; exact ih.laplace u hu
        _ = exp (-(u * h)) * (u * h + 1) / (1 + u) := by field_simp; ring
        _ ≤ exp (-(u * h)) * exp (u * h) / (1 + u) := by gcongr; exact Real.add_one_le_exp _
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem exists_isClock {η : ℝ} (pos : 0 < η) : ∃ clock, IsClock η clock := by
  have small : 0 < min 1 (η / 2) := lt_min one_pos (half_pos pos)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos pos) (sub_lt_self 1 small)
  have h := isClock_geometricClock small (min_le_left _ _) k
  exact ⟨_, h.nonneg, h.mean, h.sq_le, by linarith [h.le_sq, min_le_right 1 (η / 2)], h.laplace⟩

/-- The law of the time of a query. -/
def Graph.clock (Γ : Graph) : Law ℝ := (exists_isClock (one_div_pos.2 Γ.L_pos)).choose

theorem Graph.isClock (Γ : Graph) : IsClock (1 / Γ.L) Γ.clock := (exists_isClock (one_div_pos.2 Γ.L_pos)).choose_spec

theorem IsClock.moment_le {η : ℝ} {clock : Law ℝ} (h : IsClock η clock) (k : ℕ) :
    (clock.ex fun τ => τ ^ k) ≤ 2 ^ k * k.factorial * 2 := by
  have fact : (0 : ℝ) < k.factorial := Nat.cast_pos.2 k.factorial_pos
  calc _ ≤ clock.ex fun τ => 2 ^ k * k.factorial * exp (-(-1 / 2 * τ)) := clock.ex_mono_support fun τ hτ => by
        have := Real.pow_div_factorial_le_exp (x := τ / 2) (by linarith [h.nonneg τ hτ]) k
        rwa [div_pow, div_div, div_le_iff₀' (by positivity), show τ / 2 = -(-1 / 2 * τ) by ring] at this
    _ ≤ _ := by
        rw [Law.ex_const_mul]
        exact mul_le_mul_of_nonneg_left ((h.laplace _ (by norm_num)).trans (by norm_num)) (by positivity)

end SumOfPermutations
