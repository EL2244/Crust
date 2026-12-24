import CollisionMemory.Levels
import CollisionMemory.Short
import CollisionMemory.Reaction.Slope
import CollisionMemory.Model.Outputs

/-!
# The first level, with sharp constants (Section 10.4)

The size of a short computation grows with the imaginary part of `θ` alone. So at the first level a flat ellipse does better
than a disk. This file also turns a bound on the slope into a bound on the probability of finding a collision.
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Dial
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {d t S K : ℕ} {A E Δ lam h : ℝ}

/-- A segment of the first level. The logarithms of its size and of its surroundings add up to at most `c₁ |Im θ| + c₂ |θ|²`. On an
ellipse of height `h`, this is largest at the top (equation 10.5). -/
theorem Dial.CoeffBound.add_short_segment {c₁ c₂ : ℝ} (past : (collisionDial X Y 1000).CoeffBound d S A E) (S_pos : 1 ≤ S)
    (S_le : S ≤ t) (hΔ : (d + t : ℕ) * Λ (d + t) S ≤ Δ) (h_pos : 0 < h) (small : h * √t ≤ 6e-5) (tiny : Tiny X Y 1000 h lam)
    (hc₁ : 2.81 * t * √t ≤ c₁) (hc₂ : 100 * t ^ 2 + 0.2736 * Δ ^ 2 ≤ c₂) (steep : 32 * c₂ * h ≤ 9 * c₁) :
    (collisionDial X Y 1000).CoeffBound (d + t) S (A + 1.084 / h * (0.36 * S + 20 + (c₁ * h + c₂ * h ^ 2)))
      (E + 1.084 / h * (2 * lam + 4)) := by
  have t_pos := S_pos.trans S_le
  have h_le : h ≤ 6e-5 := (le_mul_of_one_le_right h_pos.le (Real.one_le_sqrt.2 (Nat.one_le_cast.2 t_pos))).trans small
  have c₁_nonneg : 0 ≤ c₁ := le_trans (by positivity) hc₁
  have c₂_nonneg : 0 ≤ c₂ := le_trans (by positivity) hc₂
  have lam_nonneg := tiny.nonneg (by linarith)
  have rate : slopeRate (4 / 3 * h) 2 ≤ 1.084 / h := by
    rw [slopeRate, div_le_div_iff₀ (mul_pos (by positivity) (Real.log_pos one_lt_two)) h_pos]
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le h_pos.le]
  refine (past.add_segment (b := 4 / 3 * h) (m := c₁ * h + c₂ * h ^ 2) le_rfl S_pos (by omega) hΔ (by positivity) (by linarith)
    (.inl rfl) tiny (by linarith) (by positivity) fun θ hθ => ?_).mono le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right rate (by positivity)))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right rate (by positivity)))
  obtain ⟨s, s_nonneg, s_le, height, radius⟩ := of_mem_ellipse hθ two_pos
  rw [show 4 / 3 * h * ((2 - 2⁻¹) / 2) = h by ring, abs_of_pos h_pos] at height
  have inside : ‖θ‖ ≤ 5 / 3 * h :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [radius]; linarith [sq_nonneg (h * s)])
  refine ⟨2.81 * t * √t * |θ.im| + 100 * (t * ‖θ‖) ^ 2, fun F _ G state => size_short state t_pos
    (by linarith [mul_le_mul_of_nonneg_right inside (Real.sqrt_nonneg t)]), ?_⟩
  calc _ ≤ c₁ * |θ.im| + c₂ * ‖θ‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hc₁ (abs_nonneg θ.im), mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ‖θ‖)]
    _ ≤ _ := by
        rw [height, radius]
        linarith [mul_le_mul_of_nonneg_right steep (mul_nonneg h_pos.le (sub_nonneg.2 s_le)),
          mul_nonneg c₂_nonneg (sq_nonneg (h * (1 - s)))]

/-- The first level: `K` segments of `t` queries, all with the same ellipse. -/
theorem first_level (S_pos : 1 ≤ S) (S_le : S ≤ t) (h_pos : 0 < h) (small : h * √t ≤ 6e-5) (tiny : Tiny X Y 1000 h lam)
    (steep : 32 * (100 * t ^ 2 + 0.2736 * (K * t * Λ (K * t) S) ^ 2) * h ≤ 9 * (2.81 * t * √t)) :
    (collisionDial X Y 1000).CoeffBound (K * t) S
      (1.084 * K / h *
        (0.36 * S + 20 + 2.81 * t * √t * h + 100 * (t * h) ^ 2 + 0.0912 * ((K + 1) * t * Λ (K * t) S * h) ^ 2))
      (1 + 1.084 * K / h * (2 * lam + 4)) := by
  refine (CoeffBound.iterate (t := t) (K := K) (a := 1.084 / h * (0.36 * S + 20 + 2.81 * t * √t * h + 100 * (t * h) ^ 2))
    (c := 1.084 / h * (0.2736 * (t * Λ (K * t) S * h) ^ 2)) (e := 1.084 / h * (2 * lam + 4)) (by positivity)
    fun v hv A E past => ?_).mono le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))
  refine (past.add_short_segment S_pos S_le (reach_le S_pos S_le le_rfl hv) h_pos small tiny le_rfl le_rfl ?_).mono le_rfl
    (le_of_eq (by ring)) le_rfl
  have last : ((v : ℝ) + 1) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hv) 2
  linarith [mul_le_mul_of_nonneg_right last (mul_nonneg (sq_nonneg (t * Λ (K * t) S)) h_pos.le)]

/-- A bound on the slope bounds the probability of finding a collision (Lemma 10.5). -/
theorem Dial.CoeffBound.collisionProb_le {T S' : ℕ} (bound : (collisionDial X Y 1000).CoeffBound d S A E)
    {algorithm : Algorithm X Y (X × X)} (within : algorithm.Within T S') (hT : T ≤ d) (hS : S' ≤ S) :
    collisionProb algorithm ≤ (3 + 2.56 * (A + 1)) ^ 2 / Fintype.card Y := by
  refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const_support algorithm fun P hP => ?_)
  obtain ⟨F, _, G, out, state, prob⟩ := P.exists_queryState
  have slope := (bound.le (state.mono ((within.1 P hP).trans hT) ((within.2 P hP).trans (Nat.pow_le_pow_right two_pos hS)))).1
  simp only [prob]
  exact collision_le_slope (B := 1000) le_rfl state.isState out (by linarith [bound.nonneg]) (by linarith)

end CollisionMemory
