import CircuitMinimization.Basic.Learner
import CircuitMinimization.Labels.Minimax
import Foundations.Prob.ClosePi

/-! # One distribution on which every predictor fails

Learning is a game. One player picks a circuit and a distribution of points, and the other a predictor. To make the game finite we
let the first player use only distributions on one fixed set of coins. -/

noncomputable section
namespace CircuitMinimization
open Pke Finset

variable {n : ℕ}

/-- Nearby distributions give nearly the same error. -/
theorem error_le_of_close {Q Ξ Ξ' : Type} [Fintype Q] [Finite Ξ] [Nonempty Ξ] [Finite Ξ'] [Nonempty Ξ'] {D : Ξ → V n} {D' : Ξ' → V n}
    {ε : ℝ} (close : Close ε (law D) (law D')) (A : (Q → V n × F2) × V n → F2) (f : V n → F2) :
    error A f D ≤ error A f D' + (Fintype.card Q + 1) * ε := by
  classical
  have examples : Close (∑ _ : Q, ε) (law fun p : (Q → Ξ) × Ξ => (fun r => D (p.1 r), D p.2))
      (law fun p : (Q → Ξ') × Ξ => (fun r => D' (p.1 r), D p.2)) := by
    rw [law_prod', law_prod']
    refine Close.bind _ fun ξ => ?_
    have := (Close.pi (A := fun _ : Q => V n) fun _ => close).map fun x => (x, D ξ)
    rwa [law_map, law_map] at this
  have new : Close ε (law fun p : (Q → Ξ') × Ξ => (fun r => D' (p.1 r), D p.2))
      (law fun p : (Q → Ξ') × Ξ' => (fun r => D' (p.1 r), D' p.2)) := by
    rw [law_prod, law_prod]
    refine Close.bind _ fun ξ => ?_
    have := close.map fun x => (fun r => D' (ξ r), x)
    rwa [law_map, law_map] at this
  have := (abs_le.1 (examples.trans new fun x => A (fun r => (x.1 r, f (x.1 r)), x.2) ≠ f x.2)).2
  rw [pr_law, pr_law, sum_const, card_univ, nsmul_eq_mul] at this
  have : error A f D - error A f D' ≤ Fintype.card Q * ε + ε := this
  linarith

/-- If no learner works for all circuits and distributions, then some random circuit and distribution defeat all predictors. -/
theorem hard_distribution {s T : ℕ} (hard : ¬HasLearner n s T) :
    ∃ (Ω Ξ : Coins) (f : Ω → V n → F2) (D : Ω → Ξ → V n), (∀ ω, HasCirc (f ω) s) ∧
      ∀ A : (Fin T → V n × F2) × V n → F2, HasCirc A T → 1 / 5 ≤ (unif Ω).ex fun ω => error A (f ω) (D ω) := by
  classical
  have T_pos : (0 : ℝ) < T + 1 := by positivity
  obtain ⟨Ξ, round⟩ := exists_coins_near (V n) (ε := (T + 1 : ℝ)⁻¹ * (1 / 40)) (by positivity)
  by_contra none
  let Predictor := {A : (Fin T → V n × F2) × V n → F2 // HasCirc A T}
  let Challenge := {f : V n → F2 // HasCirc f s} × (Ξ → V n)
  have : Nonempty Predictor := ⟨⟨fun _ => 0, (IsProj.const 0).hasCirc⟩⟩
  have : Nonempty Challenge := ⟨⟨fun _ => 0, (IsProj.const 0).hasCirc⟩, 0⟩
  obtain ⟨R, A, good⟩ := minimax (loss := fun (A : Predictor) (k : Challenge) => error A.1 k.1.1 k.2) (v := 1 / 5) (ε := 1 / 80)
    (fun _ _ => Law.pr_nonneg _ _) (fun _ _ => Law.pr_le_one _ _) (by norm_num) fun Ω k => by
      by_contra unanswered
      exact none ⟨Ω, Ξ, fun ω => (k ω).1.1, fun ω => (k ω).2, fun ω => (k ω).1.2,
        fun A small => (not_le.1 fun le => unanswered ⟨⟨A, small⟩, le⟩).le⟩
  refine hard ⟨R, fun r => (A r).1, fun r => (A r).2, fun f small Ξ' D => ?_⟩
  obtain ⟨D', near⟩ := round (fun x => (law D).pr (· = x)) (fun _ => Law.pr_nonneg _ _) (Law.sum_pr _)
  have close : Close ((T + 1 : ℝ)⁻¹ * (1 / 40)) (law D) (law D') := fun E => by
    rw [Law.pr_eq, Law.ex_eq_sum, pr_law D', Law.pr_eq (unif Ξ)]
    exact near (fun x => if E x then 1 else 0) (fun x => by split <;> norm_num) fun x => by split <;> norm_num
  have rounded := (unif R).ex_mono fun r => error_le_of_close close (A r).1 f
  rw [Law.ex_add, Law.ex_const, Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ T_pos.ne'] at rounded
  have : ((unif R).ex fun r => error (A r).1 f D') ≤ 1 / 5 + 2 * (1 / 80) := good (⟨f, small⟩, D')
  linarith

end CircuitMinimization
