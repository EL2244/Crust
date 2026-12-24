import Foundations.Prob.Indist

/-! # Averages of probabilities -/

noncomputable section
namespace ManyRounds.Loop
open Pke Finset Function Classical

variable {Ω A B : Type} {ε : ℝ}

theorem pr_prod_swap [Finite A] [Nonempty A] [Finite B] [Nonempty B] (E : A × B → Prop) :
    (unif (A × B)).pr E = (unif B).ex fun b => (unif A).pr fun a => E (a, b) :=
  (pr_unif_prod E).trans (Law.ex_comm _ _ _)

/-- An inequality that holds on all good outcomes holds on average, up to the probability of the others. -/
theorem ex_le_of_good (μ : Law Ω) {good : Ω → Prop} (rare : μ.pr (fun ω => ¬good ω) ≤ ε) {φ ψ : Ω → ℝ}
    (le_one : ∀ ω, φ ω ≤ 1) (nonneg : ∀ ω, 0 ≤ ψ ω) (h : ∀ ω, good ω → φ ω ≤ ψ ω) : μ.ex φ ≤ μ.ex ψ + ε := by
  refine le_trans ?_ (add_le_add le_rfl rare)
  rw [Law.pr_eq, ← Law.ex_add]
  refine μ.ex_mono fun ω => ?_
  by_cases g : good ω
  · rw [ite_eq_right (not_not.2 g), add_zero]
    exact h ω g
  · rw [ite_eq_left g]
    linarith [le_one ω, nonneg ω]

theorem abs_ex_pr_sub_le_of_good (μ : Law Ω) (ν : Law A) {good : Ω → Prop} (rare : μ.pr (fun ω => ¬good ω) ≤ ε)
    (E E' : Ω → A → Prop) (h : ∀ ω, good ω → E ω = E' ω) :
    |(μ.ex fun ω => ν.pr (E ω)) - μ.ex fun ω => ν.pr (E' ω)| ≤ ε := by
  have one (E E' : Ω → A → Prop) (h : ∀ ω, good ω → E ω = E' ω) :=
    ex_le_of_good μ rare (fun ω => ν.pr_le_one (E ω)) (fun ω => ν.pr_nonneg (E' ω)) fun ω g => by rw [h ω g]
  exact abs_sub_le_iff.2 ⟨by linarith [one E E' h], by linarith [one E' E fun ω g => (h ω g).symm]⟩

/-- A test that has coins of its own still can't tell close distributions apart. -/
theorem abs_ex_pr_sub_le_of_close [Finite A] {μ μ' : Law Ω} (close : Close ε μ μ') (ν : Law A) (E : Ω → A → Prop) :
    |(μ.ex fun ω => ν.pr (E ω)) - μ'.ex fun ω => ν.pr (E ω)| ≤ ε := by
  have swap (μ : Law Ω) : (μ.ex fun ω => ν.pr (E ω)) = ν.ex fun a => μ.pr fun ω => E ω a := (Law.ex_comm ν μ _).symm
  rw [swap, swap]
  exact ν.abs_ex_sub_le_const fun a => close _

theorem exists_ex_le [Finite Ω] (μ : Law Ω) (φ : Ω → ℝ) : ∃ ω, μ.ex φ ≤ φ ω := by
  obtain ⟨ω, h⟩ := μ.exists_le_ex fun ω => -φ ω
  rw [Law.ex_neg] at h
  exact ⟨ω, by linarith⟩

end ManyRounds.Loop
