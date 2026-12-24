import TractableCSP.TaylorAlgebras.Absorption

/-!
# Simple quotients

A smallest quotient with at least two elements is simple, and it has absorbing subalgebras only if the algebra has them.
-/

namespace TractableCSP
open Function
variable {ℓ : ℕ} {A B S X : Type} [Alg ℓ A] [Alg ℓ B] [Alg ℓ S]

/-- The only congruences are equality and the full relation. -/
def IsSimple (S : Type) [Alg ℓ S] : Prop :=
  ∀ θ : S → S → Prop, IsCongruence θ → (¬ ∀ a b, θ a b) → ∀ a b, θ a b → a = b

/-- A homomorphism from a simple algebra is constant or injective. -/
theorem IsSimple.injective (simple : IsSimple S) {h : S → B} (hom : IsHom h) (varies : ¬ ∀ a b, h a = h b) : Injective h :=
  simple (fun a b => h a = h b) ⟨⟨fun _ => rfl, Eq.symm, Eq.trans⟩, fun x y same => by simp only [hom _, same]⟩ varies

theorem HasQuotient.trans : HasQuotient A B → HasQuotient B S → HasQuotient A S :=
  fun ⟨π, hom, onto⟩ ⟨π', hom', onto'⟩ => ⟨π' ∘ π, fun x => by simp only [comp, hom _, hom' _], onto'.comp onto⟩

theorem HasQuotient.card_le [Finite A] : HasQuotient A S → Nat.card S ≤ Nat.card A :=
  fun ⟨π, _, onto⟩ => Nat.card_le_card_of_surjective π onto

/-- An absorbing subalgebra of a quotient has an absorbing preimage. -/
theorem HasQuotient.hasAbsorbing {t : Term ℓ X} (quotient : HasQuotient A S) : HasAbsorbing S t → HasAbsorbing A t := by
  obtain ⟨π, hom, onto⟩ := quotient
  intro ⟨C, absorbing, nonempty, proper⟩
  refine ⟨π ⁻¹' C, ⟨fun x mem => ?_, fun x atMostOne => ?_⟩, onto.exists.1 nonempty, fun all => ?_⟩
  · rw [Set.mem_preimage, funMap_w, hom]
    exact absorbing.closed _ mem
  · rw [Set.mem_preimage, hom.realize]
    exact absorbing.absorbs _ atMostOne
  · exact proper (Set.eq_univ_of_forall (onto.forall.2 (Set.eq_univ_iff_forall.1 all)))

theorem exists_simple_quotient (A : Type) [Alg ℓ A] [Finite A] [Nontrivial A] :
    ∃ (S : Type) (_ : Alg ℓ S) (_ : Finite S) (_ : Nontrivial S), HasQuotient A S ∧ IsSimple S := by
  induction size : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases simple : IsSimple A
  · exact ⟨A, ‹_›, ‹_›, ‹_›, ⟨id, fun _ => rfl, surjective_id⟩, simple⟩
  -- Otherwise the classes of a congruence form a smaller quotient with at least two elements.
  simp only [IsSimple, not_forall] at simple
  obtain ⟨θ, congruence, ⟨a, a', apart⟩, b, b', together, distinct⟩ := simple
  let classes : Setoid A := ⟨θ, congruence.toEquivalence⟩
  let π := Quotient.mk classes
  let _ : Alg ℓ (Quotient classes) := ⟨fun x => π (w fun i => (x i).out), fun q => by simp [π]⟩
  have onto : Surjective π := Quotient.exists_rep
  have quotient : HasQuotient A (Quotient classes) :=
    ⟨π, fun x => Quotient.sound (congruence.closed _ _ fun i => Quotient.exact (Quotient.out_eq (π (x i))).symm), onto⟩
  have : Nontrivial (Quotient classes) := ⟨π a, π a', fun same => apart (Quotient.exact same)⟩
  have smaller : Nat.card (Quotient classes) < Nat.card A := quotient.card_le.lt_of_ne fun same =>
    distinct (((Nat.bijective_iff_surjective_and_card π).2 ⟨onto, same.symm⟩).1 (Quotient.sound together))
  obtain ⟨S, _, finite, nontrivial, further, simple⟩ := ih _ (size ▸ smaller) (Quotient classes) rfl
  exact ⟨S, _, finite, nontrivial, quotient.trans further, simple⟩

end TractableCSP
