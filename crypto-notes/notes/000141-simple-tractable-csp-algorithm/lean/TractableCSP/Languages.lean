import TractableCSP.Algorithm
import TractableCSP.Polymorphisms
import TractableCSP.Multisorted

/-!
# From an accepted instance to a multisorted one (Section 5.1)

Every variable gets the Taylor algebra A = e(D) as its domain, and the image of the survivors under e is a stable family.
-/

noncomputable section
namespace TractableCSP
open Finset

variable {ℓ d k r : ℕ} {D V A : Type} [DecidableEq V] [Alg ℓ A] {Γ : ConstraintLanguage D}

/-- The instance I, with the domain A at every variable. -/
def TaylorRetract.multisorted (R : TaylorRetract Γ A) (arity : ∀ i, Γ.arity i ≤ r) (I : Instance Γ V) :
    Multisorted r fun _ : V => A where
  Con := {c // c ∈ I}
  scope c := univ.image c.1.2
  rel c := {x | (fun j => R.val (x (c.1.2 j))) ∈ Γ.rel c.1.1}
  scope_le c := card_image_le.trans (by simpa using arity c.1.1)
  depends c x y agree := by simp [agree _ (mem_image_of_mem _ (mem_univ _))]
  closed c x := R.closed c.1.1 fun i j => x i (c.1.2 j)

/-- If stable families of level k over A lead to solutions, then the algorithm accepts only instances that have one. -/
theorem TaylorRetract.hasSolution [Fintype D] [Nonempty D] [Fintype V] (R : TaylorRetract Γ A) (two_le : 2 ≤ d)
    (arity : ∀ i, Γ.arity i ≤ r) (solvable : ∀ (J : Multisorted r fun _ : V => A) Z, StableFor d k J Z → J.Solvable)
    {I : Instance Γ V} (accepts : Accepts k d I) : HasSolution I := by
  obtain ⟨Z, stable, solves⟩ := accepts.exists_stable two_le
  have family : StableFor d k (R.multisorted arity I) (Z.map fun _ => R.retract) :=
    ⟨stable.map _, fun c => Set.image_subset_iff.2 fun z mem =>
      R.preserves _ _ (solves _ z mem c.1 c.2 fun j => mem_image_of_mem _ (mem_univ j))⟩
  obtain ⟨x, solution⟩ := solvable _ _ family
  exact ⟨fun v => R.val (x v), fun c mem => solution ⟨c, mem⟩⟩

end TractableCSP
