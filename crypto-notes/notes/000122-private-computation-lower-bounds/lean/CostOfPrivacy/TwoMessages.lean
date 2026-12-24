import CostOfPrivacy.Statements
import CostOfPrivacy.TwoMessages.FewMessages
import CostOfPrivacy.TwoMessages.Patches

/-!
# Two simultaneous messages need 4n bits (Section 10)

Let `N = 2ⁿ` and `t = 2¹² n / γ³`. In a protocol that beats the bound, either one party has at most `N / t` messages,
or a `t / N` fraction of the rows and columns of the referee's table makes a window that is rich in patches and much
smaller than the truth table. Each case compresses the function.
-/

namespace CostOfPrivacy

open Filter Finset
open Real (logb)

namespace TwoMessages

variable {n : ℕ} {π : PSM 2 n} {f : Fn 2 n} {γ δ ε t : ℝ}

theorem card_msg_pos (π : PSM 2 n) (i : Fin 2) : (0 : ℝ) < Nat.card (π.Msg i) :=
  have : Nonempty (π.Msg i) := π.rand.nonempty.map (π.enc i 0)
  Nat.cast_pos.2 Nat.card_pos

/-- The size of the referee's table in a protocol that beats the bound. -/
theorem table_lt (pos : 0 < γ) (hn : 1 ≤ n) (cheap : π.communication < 4 * n - 2 * logb 2 n - 9 * logb 2 (1 / γ) - 35) :
    (Nat.card (π.Msg 0) * Nat.card (π.Msg 1) : ℝ) < γ ^ 9 * (2 ^ n) ^ 4 / (2 ^ 35 * n ^ 2) := by
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [← Real.logb_lt_logb_iff one_lt_two (mul_pos (card_msg_pos π 0) (card_msg_pos π 1)) (by positivity),
    Real.logb_mul (card_msg_pos π 0).ne' (card_msg_pos π 1).ne', Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)]
  simp only [PSM.communication, PSM.length, Fin.sum_univ_two, Real.logb_one_div] at cheap
  simp only [Real.logb_pow, Real.logb_two_two]
  push_cast
  linarith

/-- If both parties have more than `N / t` messages, some rich window has about `(t / N)²` of the referee's cells. -/
theorem exists_small_rich_window (correct : π.Correct f δ) (privacy : π.Private f ε) (hγ : γ = 1 - 2 * δ - ε)
    (pos : 0 < γ) (ht : 0 < t) (le : t ≤ 2 ^ n) (many : ∀ i, 2 ^ n / t < Nat.card (π.Msg i)) :
    ∃ W : Window π, (∀ i, 0 < #(W i)) ∧
      #(W 0) * #(W 1) ≤ (2 * t / 2 ^ n) ^ 2 * (Nat.card (π.Msg 0) * Nat.card (π.Msg 1)) ∧ W.IsRich f γ t := by
  have N_pos : (0 : ℝ) < 2 ^ n := by positivity
  let share (i) : ℝ := Nat.card (π.Msg i) * t / 2 ^ n
  have one_lt (i) : 1 < share i := (one_lt_div N_pos).2 ((div_lt_iff₀ ht).1 (many i))
  have round (i) : ⌈share i⌉₊ ≤ 2 * share i := Nat.ceil_le_two_mul (by linarith [one_lt i])
  obtain ⟨W, size, rich⟩ := exists_rich_window correct privacy hγ pos ht (fun i => ⌈share i⌉₊)
    (fun i => Nat.ceil_le.2 ((div_le_iff₀ N_pos).2 (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))))
    (fun i => by
      rw [← mul_div_assoc, le_div_iff₀ (card_msg_pos π i)]
      linarith [(div_le_iff₀ N_pos).1 (Nat.le_ceil (share i))])
  refine ⟨W, fun i => size i ▸ Nat.ceil_pos.2 (one_pos.trans (one_lt i)), ?_, rich⟩
  rw [size, size]
  refine (mul_le_mul (round 0) (round 1) (Nat.cast_nonneg _) (by linarith [one_lt 0])).trans_eq ?_
  simp only [share]
  field_simp

/-- What "for large `n`" has to provide. -/
theorem eventually_room (pos : 0 < γ) (le : γ ≤ 1) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 2 ^ 12 * n / γ ^ 3 ≤ 2 ^ n ∧
    1 + n * 2 ^ n + n ≤ γ ^ 2 / 36 * (2 ^ n) ^ 2 ∧ 1 + 5 * n ≤ γ ^ 3 * (2 ^ n) ^ 2 / 1000 := by
  have linear (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * n ≤ (2 : ℝ) ^ n := by growth
  filter_upwards [linear (2 ^ 13 / γ ^ 3), eventually_ge_atTop 1] with n large hn
  have n_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have N_ge : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  generalize (2 : ℝ) ^ n = N at large N_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at large
  have square := mul_le_mul_of_nonneg_right large (zero_le_one.trans N_ge)
  have cube := mul_le_mul_of_nonneg_left le (sq_nonneg (γ * N))
  have n_le := mul_le_mul_of_nonneg_left N_ge (zero_le_one.trans n_ge)
  exact ⟨hn, (div_le_iff₀ (by positivity)).2 (by linarith), by linarith, by linarith⟩

end TwoMessages

open TwoMessages in
/-- **Theorem 10.2.** -/
theorem two_message_bound : TwoMessageBound := by
  intro δ ε δ_nonneg ε_nonneg errors
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 - 2 * δ - ε := ⟨_, rfl⟩
  have pos : 0 < γ := by linarith
  have le : γ ≤ 1 := by linarith
  have hδ : δ ≤ 1 / (2 + γ) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [← hγ]
  refine .of_le (bound := fun n => 2 ^ (-n : ℝ) + 2 ^ (-n : ℝ)) (by growth) ((eventually_room pos le).mono ?_)
  rintro n ⟨hn, t_le, room₁, room₂⟩
  have windows := rich_window_rare pos le hn room₂
  have n_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t, t = 2 ^ 12 * n / γ ^ 3 := ⟨_, rfl⟩
  rw [← ht] at windows t_le
  have t_pos : 0 < t := by rw [ht]; positivity
  have N_pos : (0 : ℝ) < 2 ^ n := by positivity
  have few : (⌊2 ^ n / t⌋₊ : ℝ) ≤ γ ^ 2 / 36 * 2 ^ n :=
    calc _ ≤ 2 ^ n / t := Nat.floor_le (by positivity)
      _ = γ ^ 2 / 36 * 2 ^ n * (36 * γ / (2 ^ 12 * n)) := by rw [ht]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have lines := few_messages_rare (n := n) (s := ⌊2 ^ n / t⌋₊) pos le hδ
    (by exact_mod_cast few.trans (mul_le_of_le_one_left N_pos.le (by linarith [pow_le_one₀ (n := 2) pos.le le])))
    (by linarith [mul_le_mul_of_nonneg_right few N_pos.le])
  refine (fraction_le_add fun f h => ?_).trans (add_le_add lines windows)
  simp only [not_forall, not_le] at h
  obtain ⟨π, correct, privacy, cheap⟩ := h
  by_cases small : ∃ i, Nat.card (π.Msg i) ≤ ⌊2 ^ n / t⌋₊
  · exact .inl ⟨π, correct, small⟩
  obtain ⟨W, nonempty, area, rich⟩ := exists_small_rich_window correct privacy hγ pos t_pos t_le
    fun i => not_le.1 fun h => small ⟨i, Nat.le_floor h⟩
  refine .inr ⟨π, W, nonempty, area.trans ?_, rich⟩
  refine (mul_le_mul_of_nonneg_left (table_lt pos hn cheap).le (sq_nonneg _)).trans_eq ?_
  rw [ht]; field_simp; ring

end CostOfPrivacy
