import WorstCaseEquivalence.Definitions
import WorstCaseEquivalence.Background.PolyTime
import Shared.LinearAlgebra.Logb

/-! The threshold `κ₀`, without logarithms. -/

namespace WorstCaseEquivalence
open Complexity

theorem le_κ₀_iff {n q κ : ℕ} (hq : 1 < q) : κ ≤ κ₀ n q ↔ q ^ κ ≤ n ^ (34 * n) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have pos : 0 < Real.logb 2 q := Real.logb_pos one_lt_two hq'
  have one : (1 : ℝ) ≤ (n : ℝ) ^ (34 * n) := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    · exact one_le_pow₀ (by exact_mod_cast h)
  have log : 34 * n * Real.logb 2 n = Real.logb 2 ((n : ℝ) ^ (34 * n)) := by rw [Real.logb_pow]; push_cast; ring
  rw [κ₀, log, Nat.le_floor_iff (div_nonneg (Real.logb_nonneg one_lt_two one) pos.le), le_div_iff₀ pos, ← Real.logb_pow,
    Real.logb_le_logb one_lt_two (by positivity) (by linarith)]
  exact_mod_cast Iff.rfl

theorem pdec_le_κ₀ {α : Type} {e : α → Tree} {n q κ : α → ℕ} [∀ a, Fact (q a).Prime] (hn : PTime e n) (hq : BTime e q)
    (hκ : PTime e κ) : PDec e fun a => κ a ≤ κ₀ (n a) (q a) :=
  PDec.congr (p := fun a => q a ^ κ a ≤ n a ^ (34 * n a)) (by polytime) fun a => le_κ₀_iff (Fact.out : (q a).Prime).one_lt

end WorstCaseEquivalence
