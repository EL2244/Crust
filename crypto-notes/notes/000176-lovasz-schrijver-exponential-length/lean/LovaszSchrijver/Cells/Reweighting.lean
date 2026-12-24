import LovaszSchrijver.Cells.Scaling
import LovaszSchrijver.Cells.RelativeError

/-!
# Reweighting (Section 2.5)

Matrix scaling balances a family of functions, a balanced function is flat on most cells, and a flat function is a
conical junta up to a relative error.
-/

noncomputable section

namespace LSLowerBound
variable {ι Ω Y : Type} [Finite Ω] [Nonempty Ω] [Finite Y] [Nonempty Y]
variable {cell : Ω → (ι → Bool) → Law Y} {k : ℕ} {ε : ℝ}

/-- **Reweighting** (Lemmas 4.6 and 4.7). One weight `π`, which is 1 almost everywhere, makes each function `f a` flat,
and makes its average a conical junta up to a small relative error, on almost every cell. Each function has its own
precision `M a`. -/
theorem IsCellSystem.reweighting (h : IsCellSystem cell k ε) {A : Type} [Fintype A] (f : A → Y → ℝ) (M : A → ℝ)
    (hf : ∀ a y, 0 ≤ f a y) (hM : ∀ a, 100 ≤ M a) (hε : ∀ a, ε ≤ 1 / M a ^ 100) :
    ∃ (π : Y → ℝ) (J : A → Ω → (ι → Bool) → ℝ), (∀ y, 0 ≤ π y) ∧ (∀ y, π y ≤ 1) ∧
      (unif Y).pr (π · ≠ 1) ≤ ∑ a, 1 / M a ∧
      (∀ a ω, ConicalJunta k (J a ω)) ∧ (∀ a ω σ, J a ω σ ≤ (cell ω σ).ex fun y => f a y * π y) ∧
      ∀ a σ, ((unif Ω).pr fun ω => ¬(Flat (M a) (cell ω σ) (fun y => f a y * π y) ∧
        ((cell ω σ).ex fun y => f a y * π y) ≤ (1 + 4 / M a) * J a ω σ)) ≤ 2 / M a := by
  obtain ⟨π, π0, π1, few, balanced⟩ :=
    exists_balancing_weight (law (cell · fun _ => false)) f M hf fun a => by linarith [hM a]
  have nonneg (a : A) (y : Y) : 0 ≤ f a y * π y := mul_nonneg (hf a y) (π0 y)
  choose J junta below error using fun a => h.expands.relative_error (hM a) (hε a) (nonneg a)
  refine ⟨π, J, π0, π1, few, junta, below, fun a σ => ?_⟩
  have flat := (h.few_spikes _).flat (by linarith [hM a]) (nonneg a) (balanced a)
  rw [h.same_law _ σ, pr_law] at flat
  exact (Law.pr_le_add _ fun ω bad => by tauto).trans ((add_le_add flat (error a σ)).trans_eq (by ring))

end LSLowerBound
