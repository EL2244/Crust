import SemiHonest.Short.Phase.Steps
import SemiHonest.Background.Cheap

/-!
# Eve and the oracle

Eve asks at most one query in each step, and never asks a point twice. So a phase is cheap, and it does not matter whether a
random oracle is drawn beforehand or one answer at a time.
-/

noncomputable section
namespace SemiHonest.Short.Phase
open Classical Finset

variable {Z I S : Type} [Fintype Z] [Fintype I] [Fintype S] (ph : Phase Z I S)

/-- **Lemma 9.5(a).** -/
theorem cheap : Cheap ph.params.steps ph.against := by
  unfold against run
  induction ph.params.steps with
  | zero => exact .const (.pure ph.initial)
  | succ n ih =>
    refine Cheap.bind (G := fun τ H => ph.perform τ (fun z => .pure (H z)) (ph.move τ)) ih fun τ => ?_
    cases ph.move τ with
    | stop => exact .const (.pure τ)
    | release z => exact Cheap.ask (n := 0) z fun c => .const (.pure ((τ.ban z).record z c))
    | query z => exact Cheap.ask (n := 0) z fun c => .const (.pure (τ.record z c))
    | defer z => exact .const ((ph.sampleGroup τ z).map (τ.defer z))

/-- Let `given σ` be the law of the oracle given Eve's table `σ`, and suppose that under it the answer at a new point `z` has the
law `answer z`. Then Eve can be run first, and the oracle drawn afterwards. -/
theorem ex_against_eq_ex_run (given : Table Z Bool → Law (Z → Bool)) (answer : Z → Law Bool)
    (next : ∀ σ z, σ z = none → ph.start.table z = none → ∀ φ : Bool → (Z → Bool) → ℝ,
      ((given σ).ex fun H => φ (H z) H) = (answer z).ex fun c => (given (σ.set z c)).ex (φ c))
    (φ : Notes Z → (Z → Bool) → ℝ) :
    ((given ph.start.table).ex fun H => (ph.against H).ex (φ · H)) = (ph.run answer).ex fun τ => (given τ.table).ex (φ τ) := by
  unfold against run
  induction ph.params.steps generalizing φ with
  | zero => rfl
  | succ n ih =>
    simp only [after, Law.ex_bind]
    refine (ih fun τ H => (ph.perform τ (fun z => .pure (H z)) (ph.move τ)).ex (φ · H)).trans
      (Law.ex_congr_support _ fun τ reached => ?_)
    have new := (ph.later τ reached).table
    have h := ph.applies_move τ
    generalize ph.move τ = m at h
    cases m with
    | stop => rfl
    | release z => exact next τ.table z h.2.1 (new z h.2.1) fun c => φ ((τ.ban z).record z c)
    | query z => exact next τ.table z h.2.1.1.1 (new z h.2.1.1.1) fun c => φ (τ.record z c)
    | defer z => exact Law.ex_comm (given τ.table) (ph.sampleGroup τ z) fun H K => φ (τ.defer z K) H

/-- **Lemma 9.8.** Against a uniform oracle Eve sees uniform answers, and leaves the rest of the oracle uniform. -/
theorem ex_against (φ : Notes Z → (Z → Bool) → ℝ) :
    (ph.start.table.law.ex fun H => (ph.against H).ex (φ · H)) = ph.lazily.ex fun τ => τ.table.law.ex (φ τ) :=
  ph.ex_against_eq_ex_run Table.law _ (fun _ _ new _ => Table.ex_law_set new) φ

/-- If part of the oracle is fixed by a table `D`, then Eve sees the answers of `D`, and elsewhere uniform ones. -/
theorem ex_against_table (D : Table Z Bool) (φ : Notes Z → ℝ) :
    (D.law.ex fun H => (ph.against H).ex φ) = (ph.run D.answer).ex φ := by
  let known (σ : Table Z Bool) : Table Z Bool := fun z => if D z = none ∧ ph.start.table z = none then σ z else D z
  have start : known ph.start.table = D := by funext z; simp only [known]; grind
  have := ph.ex_against_eq_ex_run (fun σ => (known σ).law) D.answer (fun σ z new old φ => ?_) fun τ _ => φ τ
  · simpa only [start, Law.ex_const] using this
  cases h : D z with
  | none =>
    have (c : Bool) : known (σ.set z c) = (known σ).set z c := by funext z'; simp only [known, Table.set]; grind
    simp only [this, Table.answer, h, Option.elim]
    exact Table.ex_law_set (by simp [known, h, new]) φ
  | some d =>
    have (c : Bool) : known (σ.set z c) = known σ := by funext z'; simp only [known, Table.set]; grind
    simp only [this, Table.answer, h, Option.elim, Law.ex_pure]
    exact Law.ex_congr_support _ fun H hH => by rw [Table.mem_support_law.1 hH z d (by simp [known, h])]

end SemiHonest.Short.Phase
