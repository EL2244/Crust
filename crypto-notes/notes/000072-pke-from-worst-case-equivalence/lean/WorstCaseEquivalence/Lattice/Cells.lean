import WorstCaseEquivalence.Lattice.Grid
import WorstCaseEquivalence.Lattice.PeriodGenerators

/-!
# Two subspaces make stripes

This file puts Section 7 and Section 8.1 together. Choose a basis of the component, find generators of the lattice of periods,
and draw planted cells on a grid.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix PermGroups

variable {α : Type} {e : α → Tree} {n q : α → ℕ} [∀ a, Fact (q a).Prime] {G : ∀ a, Subgroup (Perm (Fin (n a)))}
  {Γ : ∀ a, Finset (Perm (Fin (n a)))} {E : ∀ a, Square ℚ (n a)}

private theorem pstripes_stripes {Sub J : α → Type} [∀ a, Coded (Sub a)] [∀ a, Fintype (J a)] [∀ a, Coded (J a)]
    {B : ∀ a, Coordinates (n a)} {q : α → ℕ} (t : ∀ a, Sub a → Sub a → J a → Square ℚ (n a)) (hn : PTime e n) (hq : BTime e q)
    (hB : PTime e B) (ht : PTime (ext e fun a => Sub a × Sub a) fun p => t p.1 p.2.1 p.2.2) :
    PStripes e fun a => (B a).stripes (q a) (t a) := by
  have hQ := Scheme.ptime_modulus hn
  have denominator : BTime e fun a => (B a).denominator :=
    .prodNat (by polytime) (.prodNat (by polytime) (btime_ratMatrix_entry (by polytime) (by polytime) (by polytime)).ratDen)
  obtain ⟨f, hf, eq⟩ : ∃ f : α → ℕ, BTime e f ∧ ∀ a, (B a).fineness (q a) = f a :=
    ⟨fun a => (B a).fineness (q a), by unfold Coordinates.fineness; polytime, fun _ => rfl⟩
  refine ⟨by simp only [Coordinates.stripes, eq]; polytime,
    papprox_plantedCell hn.weaken hB.weaken ?_ (ptime_ratMatrix (by polytime) (by polytime) ?_), ?_⟩
  · exact ht.pull (fun p : Σ a, Sub a × Sub a × (Position (n a) → Binary ℤ) => ⟨p.1, p.2.1, p.2.2.1⟩)
      (ptree_ext.node (PTime.var.fst.pair PTime.var.snd.fst))
  · simp only [Coordinates.onGrid, Coordinates.resolution, of_apply, eq]
    polytime
  · simp only [Coordinates.stripes, law, Law.map_map, eq, slotMatrix, of_apply]
    exact .map (.unif (.arrow (by polytime) (Scheme.puniform_residue hn))) (by polytime)

/-- **Two subspaces make stripes.** Points of the dual lattice can be drawn in polynomial time. If `D` imposes enough
equations on the component, some directions run along all their stripes. -/
theorem exists_stripes (hn : PTime e n) (hq : BTime e q) (hG : PTime e G) (hΓ : PTime e Γ) (hE : PTime e E) :
    ∃ (S : ∀ a, Stripes (n a) (LinearCode (𝔽 (q a)) (Fin (n a)))) (n₀ : ℕ), PStripes e S ∧
      ∀ a D, n₀ ≤ n a → n a ^ 34 < q a → Spans (Γ a) (G a) → IsComponent (G a) (E a) → Constrains (G a) D (E a) →
        (S a).Suit (G a) D := by
  obtain ⟨B, hB, basis⟩ := exists_coordinates hn hΓ hE
  have ratio : BTime e fun a => (E a * E a).trace⁻¹ * (B a).used.card := (btime_trace_mul hn hE hE).invRat.mulRat (by polytime)
  obtain ⟨t, ht, generates⟩ := exists_period_generators
    (e := ext e fun a => LinearCode (𝔽 (q a)) (Fin (n a)) × LinearCode (𝔽 (q a)) (Fin (n a)))
    hn.weaken hq.weaken hG.weaken hΓ.weaken ratio.weaken PTime.var.fst PTime.var.snd
  have drawn := pstripes_stripes (fun a (D₁ D₂ : LinearCode (𝔽 (q a)) (Fin (n a))) (j : Γ a × (Γ a ⊕ Γ a)) => t ⟨a, D₁, D₂⟩ j)
    hn hq hB ht
  refine ⟨_, 2 ^ 30, drawn, fun a D large above spans component many => ?_⟩
  have basis := basis a _ spans component
  refine stripes_suit basis large ((Nat.le_self_pow (by omega) _).trans_lt above) many
    fun D₁ D₂ => generates ⟨a, D₁, D₂⟩ _ spans ?_
  simp only [component.idem, basis.card_used, trace_eq_rank_of_mul_self component.idem, frameRatio]

end WorstCaseEquivalence
