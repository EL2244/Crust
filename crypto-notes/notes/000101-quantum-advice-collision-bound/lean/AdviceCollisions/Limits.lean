import AdviceCollisions.Success
import Shared.LinearAlgebra.Logb

/-! # The limits of the theorem (Section 4) -/

noncomputable section
namespace AdviceCollisions

local notation "lg" => Real.logb 2

/-- Within `N` steps, a walk that repeats one block enters a cycle, whose length divides `N!`. -/
theorem iterate_add_factorial {V : Type} [Fintype V] (step : V → V) (v : V) :
    step^[Fintype.card V + (Fintype.card V).factorial] v = step^[Fintype.card V] v := by
  obtain ⟨i, j, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => step^[i] v) (by simp)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm eq.symm (ne.symm.lt_of_le (not_lt.1 lt))
  have cycle : step.IsPeriodicPt (j.val - i.val) (step^[i] v) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact eq.symm
  have later := cycle.apply_iterate (Fintype.card V - i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel i.is_le] at later
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.isPeriodicPt_factorial_card_of_mem_periodicPts (Function.mk_mem_periodicPts (by omega) later)

theorem long_messages_collide : LongMessagesCollide := by
  intro N M _ H salt m
  have := NeZero.pos N
  have := N.factorial_pos
  refine ⟨fun eq => ?_, by simp; omega, by simp; omega, ?_⟩
  · have lengths := congrArg List.length eq
    simp only [List.length_replicate] at lengths
    omega
  · simpa only [MD_replicate, ZMod.card] using (iterate_add_factorial (fun v => H (v, m)) salt).symm

/-- To improve on the earlier bound and on the trivial one, Theorem 4.2 needs `N > (2 ^ 14 lg N) ^ 168`. -/
theorem lt_lg_of_bound_lt {N S T h : ℕ} (hN : 16 ≤ N) (hS : 1 ≤ S) (hT : 1 ≤ T) (hh : 1 ≤ h)
    (better : bound N S T h < min 1 (S * T ^ 3 / N : ℝ)) : 168 * lg (2 ^ 14 * lg N) < lg N := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have S_ge : (1 : ℝ) ≤ S := Nat.one_le_cast.2 hS
  have T_ge : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT
  have h_pos : (0 : ℝ) < h := Nat.cast_pos.2 hh
  have lg_ge : (1 : ℕ) ≤ lg N := (Real.le_logb_iff_pow_le one_lt_two N_pos).2 (by exact_mod_cast (by omega : 2 ^ 1 ≤ N))
  have base_ge : 1 ≤ 2 ^ 14 * lg N := by push_cast at lg_ge; linarith
  have m_ge := le_min S_ge T_ge
  have m_pos := zero_lt_one.trans_le m_ge
  have product : (S * T ^ 3 : ℝ) ≤ (min S T : ℝ) * (S * T ^ 2 + T ^ 3) := by
    rcases min_choice (S : ℝ) T with eq | eq <;> rw [eq] <;> linarith [sq_nonneg (S * T : ℝ), sq_nonneg (T ^ 2 : ℝ)]
  have cube : (min S T : ℝ) ^ 3 ≤ S * T ^ 2 + T ^ 3 :=
    le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ m_pos.le (min_le_right _ _) 3)
  rw [lt_min_iff, bound, ← mul_div_assoc, div_lt_one N_pos, div_lt_div_iff_of_pos_right N_pos] at better
  generalize (min S T : ℝ) = m at *
  generalize 2 ^ 14 * lg N = base at *
  have base_pos := zero_lt_one.trans_le base_ge
  -- The loss has to be less than `min S T`, and less than `N / (min S T) ^ 3`.
  have loss_pos : 0 < m ^ (2 / h : ℝ) * base ^ (2 * h + 16) := by positivity
  have gains := Real.logb_lt_logb (b := 2) one_lt_two loss_pos (lt_of_mul_lt_mul_right (better.2.trans_le product) (by positivity))
  have nontrivial := Real.logb_lt_logb (b := 2) one_lt_two (by positivity)
    ((mul_le_mul_of_nonneg_left cube loss_pos.le).trans_lt better.1)
  rw [Real.logb_mul loss_pos.ne' (by positivity), Real.logb_pow] at nontrivial
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos m_pos] at gains nontrivial
  obtain ⟨x, x_nonneg, hx⟩ : ∃ x, 0 ≤ x ∧ lg m = h * x :=
    ⟨lg m / h, div_nonneg (Real.logb_nonneg one_lt_two m_ge) h_pos.le, by field_simp⟩
  have y_nonneg := Real.logb_nonneg (b := 2) one_lt_two base_ge
  rw [hx, ← mul_assoc, div_mul_cancel₀ _ h_pos.ne'] at gains nontrivial
  push_cast at gains nontrivial
  have levels : (0 : ℝ) < h - 2 := pos_of_mul_pos_left (by linarith [mul_nonneg h_pos.le y_nonneg]) x_nonneg
  -- The best choices are `h = 6` and `h = 7`.
  have best : (0 : ℝ) ≤ (h - 6) * (h - 7) := by
    rcases Nat.lt_or_ge 6 h with large | small
    · have : (7 : ℝ) ≤ h := by exact_mod_cast large
      exact mul_nonneg (by linarith) (by linarith)
    · have : (h : ℝ) ≤ 6 := by exact_mod_cast small
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  refine lt_of_mul_lt_mul_left ?_ levels.le
  linarith [mul_lt_mul_of_pos_left nontrivial levels, mul_lt_mul_of_pos_left gains h_pos, mul_nonneg best y_nonneg]

theorem nothing_new_at_real_sizes : NothingNewAtRealSizes := by
  intro N S T h hN real hh
  have lg_pos : 0 < lg N := Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < N))
  by_cases zero : S = 0 ∨ T = 0
  · refine min_le_of_right_le (le_trans (by rcases zero with rfl | rfl <;> simp) (show 0 ≤ _ by unfold bound; positivity))
  refine not_lt.1 fun better => ?_
  have large := lt_lg_of_bound_lt hN (by omega) (by omega) hh better
  have at_least (k : ℕ) (le : 2 ^ k ≤ 2 ^ 14 * lg N) := (Real.le_logb_iff_pow_le one_lt_two (by positivity)).2 le
  have one : (1 : ℕ) ≤ lg N :=
    (Real.le_logb_iff_pow_le one_lt_two (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast (by omega : 2 ^ 1 ≤ N))
  have first := at_least 14 (by push_cast at one; linarith)
  have second := at_least 25 (by push_cast at first; linarith)
  push_cast at second
  linarith

end AdviceCollisions
