import CliqueToHypergraph.Circuits.Tactic

/-!
# Predictors and learning

Both notions separate what it costs to *build* a circuit from what it costs to *run* it. Building may call a costly
score. Running may not, so its cost is the same however costly the score is.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

/-- A predictor is a small random circuit together with a short list of queries. It is given, for
each query `y`, a sign of mean `r y`, and only then an input `x`. Its mean output is `Φ r x`. -/
def Predictor {D X : Type} [Bits X] (s : ℕ) (Φ : (D → ℝ) → X → ℝ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (C : Law ((Q → D) × ((Q → Bool) × X → ℝ))),
    Fintype.card Q ≤ s ∧ (∀ c ∈ C.support, Tossable s c.2) ∧ ∀ r : D → ℝ, (∀ y, |r y| ≤ 1) → ∀ x,
      Φ r x = C.ex fun c => (signs fun q => r (c.1 q)).ex fun answers => c.2 (answers, x)

/-- With `build` gates we can store some bits about `m`, after which the function `ψ m` costs only `run`. -/
def TwoPhase {M X : Type} [Bits M] [Bits X] (build run : ℕ) (ψ : M → X → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (store : M → ι → Bool) (eval : (ι → Bool) → X → ℝ),
    HasCirc store build ∧ EasyReal run (Function.uncurry eval) ∧ ∀ m, ψ m = eval (store m)

/-- There is a learning step for the functions that are `predicted`. Let a function `r m` of any cost `S` depend on some
random data `m`, and let it be predicted with probability `1 / Γ`. Then at a cost of `S ^ K` we can build a function
`ψ m`, of the fixed cost `run`, that accounts for a definite part of the mean square of `r m`. -/
def Learnable {A : Type} [Fintype A] (Γ run K : ℕ) (predicted : ((A → Bool) → ℝ) → Prop) : Prop :=
  ∀ (M : Type) [Bits M] (μ : Law M) (r : M → (A → Bool) → ℝ) (S : ℕ), run ≤ S →
    EasyReal S (Function.uncurry r) → (∀ m y, |r m y| ≤ 1) → (1 / Γ ≤ μ.pr fun m => predicted (r m)) →
      ∃ ψ : M → (A → Bool) → ℝ, TwoPhase (S ^ K) run ψ ∧
        (μ.ex fun m => normSq fun y => r m y - ψ m y) ≤ (μ.ex fun m => normSq (r m)) - 1 / (4 * Γ ^ 2)

theorem Learnable.mono {A : Type} [Fintype A] {Γ run run' K : ℕ} {predicted : ((A → Bool) → ℝ) → Prop}
    (h : Learnable Γ run K predicted) (le : run ≤ run') : Learnable Γ run' K predicted := by
  intro M _ μ r S hS easy bounded often
  obtain ⟨ψ, ⟨ι, _, store, eval, small, cheap, e⟩, gain⟩ := h M μ r S (le.trans hS) easy bounded often
  exact ⟨ψ, ⟨ι, inferInstance, store, eval, small, cheap.mono le, e⟩, gain⟩

end CliqueToHypergraph
