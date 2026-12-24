import CliqueToHypergraph.Forgery.Ideal
import CliqueToHypergraph.Prediction.NisanWigderson

/-!
# Either the solver is fooled, or it predicts the score (Lemmas 5.3 and 5.4)

The solver succeeds on the ideal table. If it does worse on the forgery, then it is a test that tells the two apart, and
the argument of Nisan and Wigderson turns it into a predictor.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- Let `win` be the chance that some small circuit succeeds on a table, and let it be at least `p` on every table with
fair signs outside the clique and uncorrelated signs of bias at least `μ₀` inside. Then there is a predictor such that,
for every score that responds to the clique, the circuit succeeds on the forgery or the predictor predicts the score. -/
theorem fooled_or_predicts : ∃ K : ℕ, ∀ (A C E : Type) [Fintype A] [Fintype C] [Fintype E] (t n Q Z : ℕ),
    100 ≤ Q → Fintype.card E ≤ Q → Q ≤ Z → t * Fintype.card A ≤ Z →
    ∀ verts : E → Finset C, Function.Injective verts → (∀ J, (verts J).Nonempty) →
    ∀ (α μ₀ p : ℝ) (YA : Finset A) (YB : Fin t → Finset (Fin n)) (YC : Finset C), ForgeryBounds α YA YB →
      0 < μ₀ → 10000 * (t / √n + Real.exp (-1 / α)) ≤ μ₀ ^ 2 →
    ∀ win : (E → Bool) → ℝ, Tossable Z win → (∀ x, 0 ≤ win x) →
      (∀ μ means, μ₀ ≤ μ → PairwiseBiased (verts · ⊆ YC) μ means → p ≤ (means.bind signs).ex win) →
    ∃ Φ : ((Fin t × A → Bool) → ℝ) → (Fin t × A → Bool) → ℝ, Predictor (Z ^ K) Φ ∧
      ∀ φ : (Fin t × A → Bool) → ℝ, (∀ y, |φ y| ≤ 1) → 2 * μ₀ ≤ response (α ^ 3) (·.2 ∈ YA) φ →
        p - 0.011 ≤ (forged α verts φ YA YB YC).ex win ∨ 1 / (Q : ℝ) ^ 6 ≤ corr (Φ φ) φ := by
  obtain ⟨K, nisanWigderson⟩ := predictor_of_test
  refine ⟨K, fun A C E _ _ _ t n Q Z hQ entries hQZ inputs verts distinct nonempty α μ₀ p YA YB YC bounds pos noticeable
    win small win0 robust => ?_⟩
  obtain ⟨Φ, predictor, predicts⟩ := nisanWigderson (Fin t × A) E _ Q Z hQ entries hQZ (by simpa using inputs)
    (crossEdges YC YB) (Forgery.rows α verts YA YB) (verts · ⊆ YC)
    (fun cb u M hM J => by obtain ⟨ξ, -, rfl⟩ := Law.mem_support_map.1 hM; exact Forgery.abs_tunedMean_le bounds _ u ξ)
    (fun J outside => Forgery.reflectable bounds distinct outside (by exact_mod_cast le_trans (by norm_num) hQ))
    win small
  refine ⟨Φ, predictor, fun φ hφ responds => or_iff_not_imp_left.2 fun fails => predicts φ hφ ?_⟩
  have ideal := Forgery.le_ex_ideal bounds distinct nonempty pos noticeable hφ responds win0
    (fun x => (abs_le.1 (small.bounded x)).2) robust
  rw [Forgery.forged_eq_scoredTable, not_le] at fails
  linarith

end CliqueToHypergraph
