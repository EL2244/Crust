import CircuitMinimization.Basic
import CircuitMinimization.Basic.Averages

/-! # Learners, in the working vocabulary

Here a distribution of points is a function of uniform coins. Translation.lean shows that such a learner also works for every other
distribution. -/

noncomputable section
namespace CircuitMinimization
open Pke

/-- The probability that A mispredicts f at a new point after seeing examples indexed by Q. All points are drawn from D. -/
def error {n : ℕ} {Q Ξ : Type} [Finite Q] [Finite Ξ] [Nonempty Ξ] (A : (Q → V n × F2) × V n → F2) (f : V n → F2)
    (D : Ξ → V n) : ℝ :=
  (unif ((Q → Ξ) × Ξ)).pr fun ξ => A (fun r => (D (ξ.1 r), f (D (ξ.1 r))), D ξ.2) ≠ f (D ξ.2)

/-- The random circuit A of size T learns all circuits of size s under all distributions. -/
def Learns {n : ℕ} {Q : Type} [Finite Q] {R : Coins} (A : R → (Q → V n × F2) × V n → F2) (s T : ℕ) : Prop :=
  (∀ r, HasCirc (A r) T) ∧ ∀ f, HasCirc f s → ∀ (Ξ : Coins) (D : Ξ → V n), (unif R).ex (fun r => error (A r) f D) ≤ 1 / 4

/-- Circuits with n inputs and s gates have a learner of size T that reads T examples. -/
def HasLearner (n s T : ℕ) : Prop := ∃ (R : Coins) (A : R → (Fin T → V n × F2) × V n → F2), Learns A s T

/-- A learner may ignore some of its examples. -/
theorem Learns.ignore {n s T : ℕ} {Q Q' : Type} [Finite Q] [Finite Q'] {R : Coins} {A : R → (Q → V n × F2) × V n → F2}
    (h : Learns A s T) {read : Q → Q'} (distinct : Function.Injective read) :
    Learns (fun r (p : (Q' → V n × F2) × V n) => A r (fun i => p.1 (read i), p.2)) s T := by
  refine ⟨fun r => (h.1 r).comp_proj (by fun_prop), fun f small Ξ D => le_of_eq_of_le ?_ (h.2 f small Ξ D)⟩
  have uniform : (law fun ξ : (Q' → Ξ) × Ξ => (fun i => ξ.1 (read i), ξ.2)) = unif ((Q → Ξ) × Ξ) :=
    law_pair_unif (Y := fun _ (ξ : Ξ) => ξ) (law_restrict distinct) fun _ => law_id
  exact congrArg _ (funext fun r =>
    pr_of_law_eq uniform fun ξ => A r (fun i => (D (ξ.1 i), f (D (ξ.1 i))), D ξ.2) ≠ f (D ξ.2))

theorem Learns.hasLearner {n s T : ℕ} {Q : Type} [Fintype Q] {R : Coins} {A : R → (Q → V n × F2) × V n → F2}
    (h : Learns A s T) (few : Fintype.card Q ≤ T) : HasLearner n s T := by
  obtain ⟨read⟩ : Nonempty (Q ↪ Fin T) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  exact ⟨R, _, h.ignore read.injective⟩

theorem HasLearner.mono {n s s' T T' : ℕ} (h : HasLearner n s T) (smaller : s' ≤ s) (larger : T ≤ T') : HasLearner n s' T' := by
  obtain ⟨R, A, size, learns⟩ := h
  exact Learns.hasLearner (A := A) ⟨fun r => (size r).mono larger, fun f small => learns f (small.mono smaller)⟩
    (by rwa [Fintype.card_fin])

end CircuitMinimization
