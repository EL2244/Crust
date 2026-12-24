import TractableCSP.Hardness.Core

/-!
# Reading polymorphisms as projections (Theorem 12.1, Step 2)

In a core without a Taylor polymorphism, we can choose a position of each of finitely many polymorphisms, so that the
projections onto these positions satisfy all the identities in two variables that the polymorphisms do.
-/

namespace TractableCSP
open Function
variable {D X J : Type} {Γ : ConstraintLanguage D}

/-- A polymorphism whose positions form the type X. -/
def Preserves (Γ : ConstraintLanguage D) (f : (X → D) → D) : Prop :=
  ∀ i (t : X → Fin (Γ.arity i) → D), (∀ m, t m ∈ Γ.rel i) → (fun j => f fun m => t m j) ∈ Γ.rel i

/-- The identity f(x_σ(1), x_σ(2), …) = g(x_τ(1), x_τ(2), …), in the two variables x_false and x_true. -/
def Identity (f : (X → D) → D) (σ : X → Bool) (g : (X → D) → D) (τ : X → Bool) : Prop :=
  ∀ x : Bool → D, f (fun m => x (σ m)) = g fun m => x (τ m)

/-- A polymorphism that is not a Taylor operation has a position with the same variable on both sides of every identity. -/
theorem exists_position [Finite X] [Nontrivial X] (hard : ¬ Tractable Γ) {f : (X → D) → D} (preserves : Preserves Γ f) :
    ∃ ξ, ∀ σ τ, Identity f σ f τ → σ ξ = τ ξ := by
  by_contra! identities
  let number := Finite.equivFin X
  refine hard ⟨Nat.card X, fun x => f fun m => x (number m), fun i t mem => preserves i _ fun _ => mem _,
    Finite.one_lt_card, fun i => ?_⟩
  obtain ⟨σ, τ, identity, left, right⟩ :
      ∃ σ τ, Identity f σ f τ ∧ σ (number.symm i) = true ∧ τ (number.symm i) = false := by
    obtain ⟨σ, τ, identity, differ⟩ := identities (number.symm i)
    cases side : σ (number.symm i)
    · exact ⟨τ, σ, fun x => (identity x).symm, by simpa [side] using differ, side⟩
    · exact ⟨σ, τ, identity, side, by simpa [side] using differ⟩
  exact ⟨fun j => σ (number.symm j), fun j => τ (number.symm j), left, right,
    fun x y => by simpa using identity fun b => if b then x else y⟩

/-- Idempotent polymorphisms can be composed along a tree that has one of them at each depth. A position of the
composition is a choice of one position of each, and each is recovered from it by identifying variables. -/
theorem exists_composition [Nonempty X] {f : J → (X → D) → D} (preserves : ∀ j, Preserves Γ (f j))
    (idempotent : ∀ j a, f j (fun _ => a) = a) (used : Finset J) :
    ∃ W : ((J → X) → D) → D, Preserves Γ W ∧ (∀ a, W (fun _ => a) = a) ∧ ∀ j ∈ used, ∀ x, W (fun ξ => x (ξ j)) = f j x := by
  classical
  induction used using Finset.induction_on with
  | empty => exact ⟨fun x => x (Classical.arbitrary _), fun _ _ mem => mem _, fun _ => rfl, by simp⟩
  | insert root below new ih =>
    obtain ⟨W, hW, const, recovers⟩ := ih
    refine ⟨fun x => f root fun m => W fun ξ => x (update ξ root m),
      fun i t mem => preserves root i _ fun _ => hW i _ fun _ => mem _, by simp [const, idempotent], fun j mem x => ?_⟩
    obtain rfl | mem := Finset.mem_insert.1 mem
    · simp [const]
    · simp [update_of_ne (ne_of_mem_of_not_mem mem new), recovers j mem, idempotent]

variable [Finite X] [Nontrivial X] [Finite J] {f : J → (X → D) → D}

theorem choose_positions_of_idempotent (hard : ¬ Tractable Γ) (preserves : ∀ j, Preserves Γ (f j))
    (idempotent : ∀ j a, f j (fun _ => a) = a) : ∃ ξ : J → X, ∀ i j σ τ, Identity (f i) σ (f j) τ → σ (ξ i) = τ (ξ j) := by
  obtain _ | _ := isEmpty_or_nonempty J
  · exact ⟨isEmptyElim, isEmptyElim⟩
  have := Fintype.ofFinite J
  -- Every identity between the polymorphisms is an identity of their composition, which is not a Taylor operation.
  obtain ⟨W, hW, -, recovers⟩ := exists_composition preserves idempotent Finset.univ
  obtain ⟨ξ, respects⟩ := exists_position hard hW
  refine ⟨ξ, fun i j σ τ identity => respects (fun ξ => σ (ξ i)) (fun ξ => τ (ξ j)) fun x => ?_⟩
  rw [recovers i (Finset.mem_univ i) fun m => x (σ m), recovers j (Finset.mem_univ j) fun m => x (τ m), identity]

/-- **Choosing positions,** as in (12.1). -/
theorem choose_positions [Finite D] (core : IsCore Γ) (hard : ¬ Tractable Γ) (preserves : ∀ j, Preserves Γ (f j)) :
    ∃ ξ : J → X, ∀ i j σ τ, Identity (f i) σ (f j) τ → σ (ξ i) = τ (ξ j) := by
  -- The map δ(x) = f(x, …, x) is a permutation whose inverse is a power of it, and δ⁻¹ ∘ f is idempotent.
  let δ (j : J) (a : D) := f j fun _ => a
  have unary (j : J) : IsUnaryPolymorphism Γ (δ j) := fun i t mem => preserves j i (fun _ => t) fun _ => mem
  obtain ⟨ξ, respects⟩ := choose_positions_of_idempotent hard (f := fun j x => (δ j)^[(Nat.card D).factorial - 1] (f j x))
    (fun j i t mem => (unary j).iterate _ i _ (preserves j i t mem))
    fun j a => (iterate_factorial_eq (δ j) a).symm.trans (iterate_factorial_of_injective le_rfl (core _ (unary j)) a)
  refine ⟨ξ, fun i j σ τ identity => respects i j σ τ fun x => ?_⟩
  -- The two sides of an identity have the same map δ.
  have same : δ i = δ j := funext fun a => identity fun _ => a
  simp only [same, identity x]

end TractableCSP
