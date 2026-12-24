import CollisionMemory.Parameters
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# The loss is `n ^ o(1)` (equation 6.7)

The bound `W` exceeds `ST²` by a factor `K² (Cℓ) ^ (2h + 4)`. With a large constant number `h` of levels, `K` is a small
power of the size `n` of the problem, and the other factor is a power of a logarithm.
-/

noncomputable section
namespace CollisionMemory
open Filter Real
variable {M N M' N' T S h ℓ : ℕ}

theorem Parameters.shrink (p : Parameters M N T S h ℓ) (M2 : 2 ≤ M') (hM : M' ≤ M) (N2 : 2 ≤ N') (hN : N' ≤ N) :
    Parameters M' N' T S h ℓ :=
  ⟨M2, N2, p.one_le_S, p.S_le_T, p.one_le_h, le_trans (by gcongr) p.log_le⟩

theorem Parameters.million_le_W (p : Parameters M N T S h ℓ) : 1000000 * (T : ℝ) ^ 2 ≤ W T S h ℓ := by
  have S1 : (1 : ℝ) ≤ S := by exact_mod_cast p.one_le_S
  have T1 : (1 : ℝ) ≤ T := S1.trans (Nat.cast_le.2 p.S_le_T)
  have ℓ1 : (1 : ℝ) ≤ ℓ := by
    have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 p.two_le_M) p.two_le_N)
      (p.one_le_S.trans p.S_le_T)).trans p.log_le
    exact Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun zero => by simp [zero] at this)
  have K1 : (1 : ℝ) ≤ ⌈(T / S : ℝ) ^ (1 / h : ℝ)⌉₊ :=
    Nat.one_le_cast.2 (Nat.ceil_pos.2 (rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _))
  have power : (1000 : ℝ) ^ 2 ≤ (3072 * ℓ) ^ (2 * h + 4) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (1000 : ℝ) ≤ 3072 * ℓ) 2).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc 1000000 * (T : ℝ) ^ 2 = 1 * T ^ 2 * 1 ^ 2 * 1000 ^ 2 := by ring
    _ ≤ _ := mul_le_mul (by gcongr) power (by norm_num) (by positivity)

/-- If the number of segments in a level and the logarithmic factor are at most `x`, then the loss is at most `4x³`. -/
theorem W_le_of_le_pow {x : ℝ} (hx : 1 ≤ x) (hS : 1 ≤ S) (hh : 1 ≤ h) (hT : T ≤ x ^ h)
    (hℓ : (3072 * ℓ : ℝ) ^ (2 * h + 4) ≤ x) : W T S h ℓ ≤ S * T ^ 2 * (4 * x ^ 3) := by
  have x0 : 0 ≤ x := by linarith
  have root : (T / S : ℝ) ^ (1 / h : ℝ) ≤ x :=
    calc (T / S : ℝ) ^ (1 / h : ℝ) ≤ (x ^ h) ^ (1 / h : ℝ) :=
          rpow_le_rpow (by positivity) ((div_le_self (by positivity) (by exact_mod_cast hS)).trans hT) (by positivity)
      _ = x := by rw [one_div, pow_rpow_inv_natCast x0 (by omega)]
  have K : (⌈(T / S : ℝ) ^ (1 / h : ℝ)⌉₊ : ℝ) ≤ 2 * x := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (T / S : ℝ) ^ (1 / h : ℝ) by positivity)]
  calc W T S h ℓ ≤ S * T ^ 2 * (2 * x) ^ 2 * x := by unfold W; gcongr
    _ = _ := by ring

/-- **Equation 6.7.** If `N` and `T` are polynomial in `n`, and `lg M` is a small power of `n`, then the levels can be chosen
so that the loss is at most `n ^ ε`. -/
theorem exists_small_loss (c : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ M N T S : ℕ,
    2 ≤ M → 2 ≤ N → 1 ≤ S → S ≤ T → logb 2 M ≤ (n : ℝ) ^ δ → N ≤ n ^ c → T ≤ n ^ c →
      ∃ h ℓ, Parameters M N T S h ℓ ∧ W T S h ℓ ≤ S * T ^ 2 * (n : ℝ) ^ ε := by
  obtain ⟨h, hh⟩ := exists_nat_gt (c / (ε / 4))
  have h1 : 1 ≤ h := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hh)
  obtain ⟨δ, hδ, total⟩ : ∃ δ > (0 : ℝ), δ * (2 * (2 * h + 4) : ℕ) = ε / 4 :=
    ⟨ε / 4 / (2 * (2 * h + 4) : ℕ), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have large (C a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ a := by growth
  have log_small (a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, logb 2 n ≤ (n : ℝ) ^ a := by growth
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [large (3072 * (4 + 2 * c)) δ hδ, large 4 (ε / 4) (by positivity), log_small δ hδ, eventually_ge_atTop 1]
    with n const four log n1 M N T S M2 N2 S1 ST hM hN hT
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n0 : (0 : ℝ) < n := by linarith
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have y1 : 1 ≤ (n : ℝ) ^ δ := one_le_rpow n1' hδ.le
  have power (a : ℝ) (k : ℕ) : ((n : ℝ) ^ a) ^ k = (n : ℝ) ^ (a * k) := (rpow_mul_natCast n0.le a k).symm
  refine ⟨h, ⌈(3 + 2 * c) * (n : ℝ) ^ δ⌉₊, ⟨M2, N2, S1, ST, h1, ?_⟩, ?_⟩
  · have : logb 2 ((2 : ℝ) ^ 2 * M * (n : ℝ) ^ c * (n : ℝ) ^ c) ≤ (3 + 2 * c) * (n : ℝ) ^ δ := by
      rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
        logb_mul (by positivity) (by positivity), logb_two_two_pow, logb_pow]
      push_cast
      linarith [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have := (logb_le_iff_le_rpow one_lt_two (by positivity)).1 (this.trans (Nat.le_ceil _))
    rw [rpow_natCast] at this
    calc 4 * M * N * T ≤ 2 ^ 2 * M * n ^ c * n ^ c := Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hT
      _ ≤ _ := by exact_mod_cast this
  · refine (W_le_of_le_pow (x := (n : ℝ) ^ (ε / 4)) (by linarith) S1 h1 ?_ ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · calc (T : ℝ) ≤ (n : ℝ) ^ (c : ℝ) := by rw [rpow_natCast]; exact_mod_cast hT
        _ ≤ _ := by
          rw [power]
          exact rpow_le_rpow_of_exponent_le n1' ((div_lt_iff₀' (by positivity)).1 hh).le
    · rw [← total, ← power, pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (3 + 2 * c) * (n : ℝ) ^ δ by positivity),
        mul_le_mul_of_nonneg_right const (zero_le_one.trans y1)]
    · calc 4 * ((n : ℝ) ^ (ε / 4)) ^ 3 ≤ (n : ℝ) ^ (ε / 4) * ((n : ℝ) ^ (ε / 4)) ^ 3 := by gcongr
        _ = (n : ℝ) ^ ε := by rw [← pow_succ', power]; congr 1; push_cast; ring

/-- From a bound in terms of `W` to a trade-off. It suffices to show `n ^ a ≤ W · polylog n`, with `min S T` in place of `S` and
with parameters that allow any polynomial number of positions and values. -/
theorem tradeoff_of_bound (a c : ℕ) (hc : a < c) (C : ℝ) (k : ℕ) {solvable : (n : ℕ) → [NeZero n] → ℕ → ℕ → Prop}
    (bound : ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (T S h ℓ : ℕ), T ^ 2 ≤ n ^ a → Parameters (n ^ c) (n ^ c) T (min S T) h ℓ →
      solvable n T S → (n : ℝ) ^ a ≤ C * logb 2 n ^ k * W T (min S T) h ℓ) : Tradeoff a solvable := by
  intro ε hε
  obtain ⟨δ, hδ, loss⟩ := exists_small_loss c (half_pos hε)
  have large (C a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, C * logb 2 n ^ k ≤ (n : ℝ) ^ a := by growth
  have log_small (C a : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, C * logb 2 n ≤ (n : ℝ) ^ a := by growth
  filter_upwards [bound, loss, large C _ (half_pos hε), log_small c δ hδ, eventually_ge_atTop 2]
    with n bound loss const log n2
  intro _ T T1 S S1 solves
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have n0 : (0 : ℝ) < n := by linarith
  rw [rpow_sub n0, div_le_iff₀ (by positivity), rpow_natCast]
  rcases le_total (n ^ a) (T ^ 2) with slow | fast
  · calc (n : ℝ) ^ a ≤ (T : ℝ) ^ 2 * S := by exact_mod_cast slow.trans (Nat.le_mul_of_pos_right _ S1)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_rpow n1 hε.le)
  have two : 2 ≤ n ^ c := n2.trans (Nat.le_self_pow (by omega) n)
  obtain ⟨h, ℓ, p, small⟩ := loss (n ^ c) (n ^ c) T (min S T) two two (le_min S1 T1) (min_le_right _ _)
    (by rwa [Nat.cast_pow, logb_pow]) le_rfl
    ((Nat.le_self_pow (by omega) T).trans (fast.trans (Nat.pow_le_pow_right (by omega) hc.le)))
  have space : ((min S T : ℕ) : ℝ) ≤ S := Nat.cast_le.2 (min_le_left _ _)
  calc (n : ℝ) ^ a ≤ C * logb 2 n ^ k * W T (min S T) h ℓ := bound T S h ℓ fast p solves
    _ ≤ (n : ℝ) ^ (ε / 2) * (S * T ^ 2 * (n : ℝ) ^ (ε / 2)) :=
      mul_le_mul const (small.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right space (by positivity))
        (by positivity))) (W_nonneg _ _ _ _) (by positivity)
    _ = T ^ 2 * S * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = _ := by rw [← rpow_add n0, add_halves]

end CollisionMemory
