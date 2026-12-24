import RigidMatrices.System

/-!
# Straight-line programs

A short recursion is expressed with one new unknown for each of its steps.
-/

noncomputable section

namespace RigidMatrices.IsTerm

variable {Γ : Type} [Context Γ] {S V : Γ → Type} [∀ γ, Data (S γ)] {L : ∀ γ, Language (S γ) (V γ)} {n : Γ → ℕ}
  {t : ∀ γ, (ℕ → V γ) → V γ}

/-- The unknowns of a term can be replaced by others. -/
theorem substitute (h : IsTerm L t) (f : Γ → ℕ → ℕ) (hf : Addresses f) : IsTerm L fun γ y => t γ fun k => y (f γ k) :=
  (Expressible.rename h (fun γ k => if k = 1 then 1 else previous (f γ (k / 2))) (by checkable)).congr fun γ y => by
    simp [show ∀ k, previous k ≠ 1 ∧ previous k / 2 = k by unfold previous; omega]

/-- If `Z 0` is a term, and each `Z (i + 1)` is a term in `Z i`, then `Z n` is a term. -/
theorem recursion (Z : ∀ γ, (ℕ → V γ) → ℕ → V γ) (step : ∀ γ, ℕ → (ℕ → V γ) → V γ → V γ) (hn : Accessible n)
    (short : Ignorable L n) (next : ∀ γ y i, step γ i y (Z γ y i) = Z γ y (i + 1)) (start : IsTerm L fun γ y => Z γ y 0)
    (steps : IsTerm (fun x : Σ γ, Fin (n γ) => L x.1) fun x y => step x.1 x.2 (fun k => y (previous k)) (y 1)) :
    IsTerm L fun γ y => Z γ y (n γ) := by
  have steps := (steps.substitute (fun x k => if k = 1 then fresh x.2.val else previous k) (by checkable)).congr
    (t' := fun x y => step x.1 x.2 (fun k => y (previous (previous k))) (y (fresh x.2.val)))
    (by simp [show ∀ k, previous k ≠ 1 by unfold previous; omega])
  refine Expressible.congr (P := fun γ y => ∃ z : ℕ → V γ, z 0 = Z γ (fun k => y (previous k)) 0 ∧ y 1 = z (n γ) ∧
    ∀ i < n γ, z (i + 1) = step γ i (fun k => y (previous k)) (z i)) ?_ fun γ y => ⟨?_, ?_⟩
  · refine .exists_array (ι := fun _ => ℕ) (.and ?_ (.and ?_ ?_))
    · exact .eq (.unknown (by checkable)) start.weaken.weaken
    · exact .same (a := fun _ => previous 1) (b := fun γ => fresh (n γ)) .const (by checkable)
    · exact .few_lt hn short (.eq (.unknown (by checkable)) steps)
  · exact fun e => ⟨_, rfl, e, fun i _ => (next ..).symm⟩
  · rintro ⟨z, first, last, others⟩
    have same : ∀ i ≤ n γ, z i = Z γ (fun k => y (previous k)) i := fun i le => by
      induction i with
      | zero => exact first
      | succ i ih => rw [others i le, ih (by omega), next]
    exact last.trans (same _ le_rfl)

/-- A short sum is a term. -/
theorem sum_range [∀ γ, AddCommMonoid (V γ)] {t : ∀ γ, (ℕ → V γ) → ℕ → V γ} (hn : Accessible n) (short : Ignorable L n)
    (zero : IsTerm L fun _ _ => 0)
    (add : IsTerm (fun x : Σ γ, Fin (n γ) => L x.1) fun x y => y 1 + t x.1 (fun k => y (previous k)) x.2) :
    IsTerm L fun γ y => ∑ i ∈ Finset.range (n γ), t γ y i :=
  recursion (fun γ y n => ∑ i ∈ Finset.range n, t γ y i) (fun γ i y z => z + t γ y i) hn short
    (fun _ _ _ => (Finset.sum_range_succ ..).symm) (zero.congr (by simp)) add

end RigidMatrices.IsTerm
