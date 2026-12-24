import LearningDnf.Equations
import LearningDnf.SearchForJunta.KeyAndEquations
import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses

/-! # The hint problem is hard if juntas are (Sections 11.1 and 11.2)

A solver for the hint problem searches for the K positions of one junta, and uses another junta as its tool. The tool must
be tiny, so it has far fewer variables, and it makes up for that with many more positions K₀. A longer key costs only a
power of log K₀, while the hardness grows like K₀^δ.

The paper turns the search into counting cliques. Its extra vertices are the products of our equations, so we need no
cliques. -/

noncomputable section
namespace LearningDnf
open Pke Filter SearchForJunta

/-- **Proposition 11.6.** No circuits of polynomial size solve the hint problem. -/
theorem hints_of_juntas {δ : ℝ} (pos : 0 < δ) (h : HardJuntas δ) (q : ℕ) : ∀ᶠ u in atTop, Generic.HintIsHard u (q * u) := by
  suffices ∀ᶠ u in atTop, Generic.HintIsHard u ((q + 1) * u) from this.mono fun u hard solved => hard <|
    ThreeXors.Bridge.hintSolved (Kdm.hintSolved_mono (LongLabels.hintSolved_back' solved) (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ q.le_succ)))
  obtain ⟨C, C_pos, hint⟩ := hint_of_counting
  have grows := lowExp_floor_rpow pos.le
  -- The junta that is searched for has K positions.
  obtain ⟨K, hard, K_pos, exponent⟩ := (h.and_eventually ((eventually_gt_atTop 0).and
    ((UpExp.const (C * (q + 1) * (2 * C) + 4)).eventually_le grows pos))).exists
  -- The tool has K₀ positions and 2^(u/A) variables, where A is polylogarithmic in K₀.
  obtain ⟨K₀, l, A, tool, K₀_pos, hl, hA, exponent₀⟩ : ∃ K₀ l A : ℕ,
      (∀ᶠ m : ℕ in atTop, Nonempty (HardLabels (IsJunta K₀ (2 ^ m)) (⌊(K₀ : ℝ) ^ δ⌋₊ * m))) ∧ 0 < K₀ ∧
      2 * K₀ + (K + (K + 1) * (2 * K) + 2 * (C * (q + 1))) ≤ 2 ^ l ∧ 40 * (C * K) * l ^ 2 < A ∧
      C * (q + 1) * (2 * A) ≤ ⌊(K₀ : ℝ) ^ δ⌋₊ := by
    generalize K + (K + 1) * (2 * K) + 2 * (C * (q + 1)) = c
    have slow : UpExp (fun K₀ => C * (q + 1) * (2 * (40 * (C * K) * Nat.clog 2 (2 * K₀ + c) ^ 2 + 1))) 0 := by growth
    obtain ⟨K₀, tool, K₀_pos, le⟩ := (h.and_eventually ((eventually_gt_atTop 0).and (slow.eventually_le grows pos))).exists
    exact ⟨K₀, _, _, tool, K₀_pos, Nat.le_pow_clog one_lt_two _, Nat.lt_succ_self _, le⟩
  have b_low : LowExp (fun u => u / C) 1 := LowExp.id.div_const one_pos C_pos
  have b₀_low : LowExp (fun u => u / A) 1 := LowExp.id.div_const one_pos (by omega)
  filter_upwards [(b_low.tendsto one_pos).eventually (hard.and (eventually_ge_atTop (K + 2 ^ K + 2 + (K + 1) * (2 * K)))),
    (b₀_low.tendsto one_pos).eventually (tool.and (eventually_ge_atTop (K₀ + 2 ^ K₀ + 1))),
    (UpExp.id.const_mul (4 ^ l)).eventually_le_two_pow b₀_low one_pos, eventually_gt_atTop 0] with u hard tool short u_pos
  obtain ⟨⟨d⟩, large⟩ := hard
  obtain ⟨⟨d₀⟩, large₀⟩ := tool
  have rows : 0 < 2 ^ K ∧ 0 < 2 ^ K₀ := ⟨K.two_pow_pos, K₀.two_pow_pos⟩
  have b_pos : 0 < u / C := by omega
  have level := Nat.mul_le_mul_left (C * (q + 1)) (lt_two_mul_mul_div b_pos).le
  have level₀ := Nat.mul_le_mul_left (C * (q + 1)) (lt_two_mul_mul_div (show 0 < u / A by omega)).le
  have key : 2 * K₀ * (u / A) ≤ 4 ^ l * u :=
    Nat.mul_le_mul (le_trans (by omega) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) l)) (Nat.div_le_self ..)
  have generator := short_key (ℓ := C * ((q + 1) * u)) d₀ K₀_pos large₀
    (by linarith only [level₀, Nat.mul_le_mul_right (u / A) exponent₀]) (le_of_eq_of_le (by ring) key) short
  have counting := counting_juntas_is_hard (S := C * ((q + 1) * u)) d K_pos (by omega) (by omega)
    (by linarith only [level, Nat.mul_le_mul_right (u / C) exponent, b_pos])
  exact hint generator counting K_pos (by omega) (by omega) u_pos (Nat.le_mul_of_pos_left _ q.succ_pos)
    (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right u (show 2 * (C * (q + 1)) ≤ 2 ^ l by omega)))
    (short.trans (Nat.pow_le_pow_right two_pos (by omega)))
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right (u / A) hA.le).trans (Nat.mul_div_le u A)))

end LearningDnf
