import SumOfPermutations.AddingUp.Process
import Shared.LinearAlgebra.Numerical

/-!
# Transcripts are rarely bad (Lemma 10.2 and Section 12.4)

A transcript is bad if it shows some color `μ` times, or if its times add up to more than `L / 64`. For the first we count
the sets of `μ` inputs of one color, and for the second we take an exponential moment.
-/

noncomputable section
namespace SumOfPermutations
open Finset
open Real (exp log)
variable {Γ : Graph} {K : Type} {P : Params Γ} {j : ℕ}

namespace Timed

/-- The number of sets of `i` inputs that have been seen with the same color. -/
def collisions (i : ℕ) (s : Timed Γ) : ℝ := ∑ z, ((s.view.count z).choose i : ℝ)

theorem collisions_nonneg (i : ℕ) (s : Timed Γ) : 0 ≤ s.collisions i := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem Reached.ex_collisions_le {s : Timed Γ} (hs : s.Reached j) (hj : j < P.q) (c : Query Γ) (i : ℕ) :
    (s.next c).ex (collisions (i + 1)) ≤ s.collisions (i + 1) + 1.01 / Γ.N * s.collisions i := by
  simp only [Timed.next, Law.ex_bind, Law.ex_map, collisions, after, Law.ex_const]
  rw [Law.ex_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => le_trans (le_of_eq ?_) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((hs.early hj).view.pr_new_color_le c z) (Nat.cast_nonneg _)))
  rw [Law.pr_eq, ← Law.ex_mul_const, ← s.view.posterior.ex_const ((s.view.count z).choose (i + 1)), ← Law.ex_add]
  refine Law.ex_congr_support _ fun π hπ => ?_
  rw [hs.valid.count_after (hs.valid.mem_support.1 hπ)]
  split_ifs
  · rw [Nat.choose_succ_succ', Nat.cast_add, one_mul, add_comm]
  · simp

end Timed

/-- The transcript of every key is good. -/
def Position.Good (C : Position Γ K) (P : Params Γ) : Prop := ∀ k, (C.state k).Good P

variable [DecidableEq K]

theorem Position.good_of_step {C C' : Position Γ K} (hC : ∀ k, (C.state k).Reached j) (h : C' ∈ C.step.support)
    (good : C'.Good P) : C.Good P := by
  obtain ⟨D, S⟩ := C
  obtain ⟨b, rfl⟩ | ⟨k, c, next, rfl⟩ := D.cases
  · obtain rfl : C' = ⟨.ret b, S⟩ := by simpa [step] using h
    exact good
  simp only [step_ask, move, Law.mem_support_bind, Law.mem_support_map] at h
  obtain ⟨π, hπ, τ, hτ, rfl⟩ := h
  intro k'
  obtain rfl | ne := eq_or_ne k' k
  · exact (hC k').good_of_next (c := c) (Law.mem_support_bind.2 ⟨π, hπ, Law.mem_support_map.2 ⟨τ, hτ, by simp⟩⟩) (good k')
  · simpa [ne] using good k'

namespace Distinguisher
variable [Fintype K] (D : Distinguisher Γ K)

theorem ex_collisions_le (hj : j ≤ P.q) (i : ℕ) :
    (D.stage j).ex (·.total (Timed.collisions (i + 1))) ≤ Γ.d * j.choose (i + 1) * (1.01 / Γ.N) ^ (i + 1) := by
  have hp : 0 ≤ 1.01 / Γ.N := div_nonneg (by norm_num) (Γ.d_pos.le.trans Γ.d_le_N)
  induction j generalizing i with
  | zero => simp [D.ex_total_zero (φ := Timed.collisions (i + 1)) (sum_eq_zero fun _ _ => Nat.cast_zero)]
  | succ j ih =>
    have step (B : Position Γ K → ℝ) (nonneg : ∀ C, 0 ≤ B C) (h : ∀ C k, (C.state k).collisions i ≤ B C) :
        (D.stage (j + 1)).ex (·.total (Timed.collisions (i + 1))) ≤
          (D.stage j).ex (·.total (Timed.collisions (i + 1))) + 1.01 / Γ.N * (D.stage j).ex B := by
      rw [← Law.ex_const_mul, ← Law.ex_add]
      exact (D.stage j).ex_mono_support fun C hC => C.ex_step_total_le (mul_nonneg hp (nonneg C)) fun k c =>
        ((reached (P := P) hC (by omega) k).ex_collisions_le hj c i).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h C k) hp))
    have ih := ih (by omega)
    obtain _ | i := i
    · refine ((step (fun _ => Γ.d) (fun _ => Γ.d_pos.le) fun _ _ => by simp [Timed.collisions, Graph.d]).trans
        (add_le_add (ih 0) le_rfl)).trans_eq ?_
      simp only [zero_add, Nat.choose_one_right, Law.ex_const, Nat.cast_succ]
      ring
    · refine ((step _ (·.total_nonneg (Timed.collisions_nonneg _)) (·.le_total (Timed.collisions_nonneg _))).trans
        (add_le_add (ih (i + 1)) (mul_le_mul_of_nonneg_left (ih i) hp))).trans_eq ?_
      rw [Nat.choose_succ_succ' j, Nat.cast_add]
      ring

/-- **Lemma 10.2.** -/
theorem pr_collision_le (P : Params Γ) : (D.stage P.q).pr (fun C => ∃ k, ¬(C.state k).view.CollisionFree P.μ) ≤
    Γ.N / P.μ.factorial * (1.01 * P.q / Γ.N) ^ P.μ := by
  have hN := Γ.d_pos.trans_le Γ.d_le_N
  have mean := D.ex_collisions_le (le_refl P.q) (P.μ - 1)
  rw [Nat.sub_add_cancel (one_le_two.trans P.μ_ge)] at mean
  refine ((Law.pr_le_ex _ (·.total_nonneg (Timed.collisions_nonneg _)) ?_).trans mean).trans ?_
  · rintro C ⟨k, h⟩
    obtain ⟨z, many⟩ := not_forall.1 h
    exact (Nat.one_le_cast.2 (Nat.choose_pos (not_lt.1 many))).trans ((single_le_sum
      (f := fun z => (((C.state k).view.count z).choose P.μ : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ z)).trans
      (C.le_total (Timed.collisions_nonneg P.μ) k))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul Γ.d_le_N (Nat.choose_le_pow_div P.μ P.q) (Nat.cast_nonneg _) hN.le)
      (by positivity)).trans_eq (by simp only [div_pow, mul_pow]; ring)

/-- The times rarely add up to more than `L / 64`. -/
theorem pr_late_le (P : Params Γ) : (D.stage P.q).pr (fun C => ∃ k, Γ.L / 64 < (C.state k).time) ≤ 1 / Γ.L := by
  have hL := Γ.L_pos
  let φ (s : Timed Γ) : ℝ := exp (|s.time| / 2) - 1
  have nonneg (s : Timed Γ) : 0 ≤ φ s := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have moment := D.ex_total_le_pow (le_refl P.q) zero_le_one one_le_two nonneg (by simp [φ, Timed.empty]) fun i _ s _ c => by
    refine le_sub_iff_add_le.1 (s.view.posterior.ex_le_const fun π => (Γ.clock.ex_mono_support
      (ψ := fun τ => exp (-(-(1 / 2) * τ)) * exp (|s.time| / 2) - 1) fun τ hτ => ?_).trans ?_)
    · rw [← Real.exp_add]
      exact sub_le_sub_right (Real.exp_le_exp.2 (show |s.time + τ| / 2 ≤ _ by
        linarith [abs_add_le s.time τ, abs_of_nonneg (Γ.isClock.nonneg τ hτ)])) 1
    · rw [Law.ex_sub, Law.ex_mul_const, Law.ex_const, sub_add_cancel]
      gcongr
      exact (Γ.isClock.laplace _ (by norm_num)).trans_eq (by norm_num)
  rw [← (D.stage P.q).ex_const 1, ← Law.ex_add, Law.ex_const, mul_one] at moment
  refine le_trans (Law.pr_mono _ ?_) (((D.stage P.q).pr_ge_le (φ := (·.total φ + 1))
    (fun C => add_nonneg (C.total_nonneg nonneg) zero_le_one) (Real.exp_pos (Γ.L / 128))).trans ?_)
  · rintro C ⟨k, late⟩
    exact (Real.exp_le_exp.2 (by linarith [le_abs_self (C.state k).time])).trans (sub_le_iff_le_add.1 (C.le_total nonneg k))
  refine (div_le_div_of_nonneg_right moment (Real.exp_pos _).le).trans ((div_le_div_iff₀ (Real.exp_pos _) hL).2 ?_)
  have bits : log Γ.L ≤ Γ.n := (Real.log_le_logb_two (by linarith [Γ.L_ge P.n_ge])).trans
    (Real.logb_two_le_logb_two hL (Γ.L_le_d.trans Γ.d_le_N))
  rw [one_mul, ← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) hL.ne', Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le P.q.cast_nonneg, P.q_le, Γ.n_le P.n_ge]

/-- The probability of stopping. -/
theorem pr_bad_le (P : Params Γ) :
    (D.stage P.q).pr (¬·.Good P) ≤ Γ.N / P.μ.factorial * (1.01 * P.q / Γ.N) ^ P.μ + 1 / Γ.L := by
  refine (Law.pr_le_add _ fun C bad => ?_).trans (add_le_add (D.pr_collision_le P) (D.pr_late_le P))
  obtain ⟨k, bad⟩ := not_forall.1 bad
  exact (not_and_or.1 bad).imp (⟨k, ·⟩) (⟨k, not_le.1 ·⟩)

end Distinguisher
end SumOfPermutations
