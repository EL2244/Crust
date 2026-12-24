import SumOfPermutations.Simulator
import SumOfPermutations.Procedures.Budgets

/-! # The credits bound the simulator's work in the worst case (Lemma 9.5) -/

namespace SumOfPermutations
open Sim
variable (Γ : Graph) (K : Type)

/-- If a tick costs `x` and a query `y`, then a trial costs `9 x + y`, counting the credit that it earns for calls. -/
theorem simulator_livesOn {x y n : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : (13 * x + y) * Nat.log 2 (Fintype.card Γ.X) ≤ n) :
    (simulator Γ K).LivesOn x y n (2 * (9 * x + y)) := by
  have oneTrial (T : List (Entry Γ)) (k : K) (a : Ask Γ) (r : ℕ × Option (Entry Γ)) :
      (trial T k a r.1).Within x y (fun r => x * r.1) (x * r.1 + (8 * x + y)) := by
    have draw : (candidate k a).Within x y (fun _ => 0) y := by
      cases a
      exacts [fun _ _ => (sub_self y).ge, fun _ _ _ => (sub_self y).ge]
    have call (m : Monomial (Unknown Γ)) :
        (Proc.sample (m.expand (rule T)) : Proc (K × Γ.X) Γ.Y _).Within x y (fun _ => 0) (0 + 0) := fun _ => (add_zero 0).ge
    refine draw.bind fun e left le m => (Proc.within_loop call (r.1 + 8) m le_rfl).bind fun out left' le' => ?_
    push_cast at le'
    exact Proc.within_pure.2 (by linarith)
  refine ⟨fun m => (9 * x + y) * m.trials + x * m.calls, fun m => by positivity, ?_, fun m q => ?_⟩
  · simp only [simulator]
    push_cast
    linarith
  · simp only [simulator, answer]
    split
    · exact Proc.within_pure.2 (by linarith)
    · refine (Proc.within_loop (oneTrial _ q.1 q.2) _ _ le_rfl).bind fun out left le => ?_
      push_cast at le
      split <;> exact Proc.within_pure.2 (by linarith)

theorem simulator_isFast {n : ℝ} (hn : Nat.log 2 (Fintype.card Γ.X) ≤ n) : (simulator Γ K).IsFast n 18 := by
  have queries := simulator_livesOn Γ K (n := n) le_rfl zero_le_one (by linarith)
  have ticks := simulator_livesOn Γ K (n := 18 * n) zero_le_one le_rfl
    (by linarith [(Nat.log 2 (Fintype.card Γ.X)).cast_nonneg (α := ℝ)])
  norm_num at queries ticks
  exact ⟨queries, ticks⟩

end SumOfPermutations
