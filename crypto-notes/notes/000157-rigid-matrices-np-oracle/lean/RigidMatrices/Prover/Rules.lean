import RigidMatrices.Prover.OrAborts
import RigidMatrices.Checking

/-!
# Reasoning about the prover

"Or the prover aborts" behaves like truth: it is closed under consequence, under universal quantifiers over ranges of
polynomial size, and under induction up to a polynomial bound.
-/

noncomputable section

namespace RigidMatrices.OrAborts

variable {F : Type} [Data F] {Hard : ℕ → ∀ n, Square n F → Prop} {Γ : Type} [Context Γ] {P Q : Γ → Prop} {n : Γ → ℕ}
  {D ι : Γ → Type} [∀ γ, Data (D γ)] [∀ γ, Data (ι γ)]

theorem mono (h : OrAborts Hard P) (follows : ∀ γ, P γ → Q γ) : OrAborts Hard Q := h.combine h fun γ p _ => follows γ p

protected theorem and (hP : OrAborts Hard P) (hQ : OrAborts Hard Q) : OrAborts Hard fun γ => P γ ∧ Q γ :=
  hP.combine hQ fun _ => And.intro

/-- What is true needs no computation. -/
theorem of_forall (h : ∀ γ, Q γ) : OrAborts Hard Q :=
  (examine (n := fun _ => 0) (fun _ u => u.elim0) .const .const (Reads.of_forall (α := Fin 0) fun u => u.elim0)).mono
    fun γ _ => h γ

/-- The prover runs through a range of polynomial size. -/
protected theorem «forall» {Q : ∀ γ, ι γ → Prop} (h : OrAborts Hard fun x : Σ γ, ι γ => Q x.1 x.2)
    (range : ∃ n, Enumerated .poly n ι ∧ PolySize n := by apply Exists.intro; constructor; checkable; checkable) :
    OrAborts Hard fun γ => ∀ i, Q γ i := by
  obtain ⟨n, ⟨hn, nth, onto, hnth⟩, small⟩ := range
  refine (loop (Q := fun γ i => Q γ (nth γ i)) hn small
    (h.comp (fun x : Σ γ, Fin (n γ) => ⟨x.1, nth x.1 x.2⟩) (by checkable) fun _ => rfl)).mono fun γ all i => ?_
  obtain ⟨j, rfl⟩ := (onto γ).2 i
  exact all j

/-- Finitely many computations, one after the other. -/
theorem forall_finite {α : Type} [Finite α] {Q : Γ → α → Prop} (h : ∀ i, OrAborts Hard fun γ => Q γ i) :
    OrAborts Hard fun γ => ∀ i, Q γ i := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ s : Finset α, OrAborts Hard fun γ => ∀ i ∈ s, Q γ i from (this .univ).mono (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact of_forall (by simp)
  | insert i s _ ih => exact (h i).combine ih fun _ first rest => by simpa using ⟨first, rest⟩

/-- Induction up to a polynomial bound. Each step finds its own witness for the invariant, so the prover simply runs all
the steps. -/
protected theorem induction {Q : Γ → ℕ → Prop}
    (step : OrAborts Hard fun x : Σ γ, Fin (n γ) => Q x.1 x.2 → Q x.1 (x.2 + 1))
    (hn : PolyAccessible n := by checkable) (small : PolySize n := by checkable) :
    OrAborts Hard fun γ => Q γ 0 → Q γ (n γ) :=
  (loop (Q := fun γ i => Q γ i → Q γ (i + 1)) hn small step).mono fun γ steps start =>
    Fin.induction (motive := fun i : Fin (n γ + 1) => Q γ i) start steps (Fin.last _)

end RigidMatrices.OrAborts
