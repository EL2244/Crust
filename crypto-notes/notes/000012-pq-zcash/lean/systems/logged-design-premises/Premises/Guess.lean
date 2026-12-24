import Ledger.Events
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
/-! The counting step. A theft against the keys unrevealed at the end is a theft against N - t + 1 of them,
one of C(N, t - 1) sets fixed beforehand. No chance is read. -/
open Finset Classical
namespace WitnessLedger.Par
variable {W : Type} {P : Par W} {Sd : Type} [Fintype Sd]
/-- A policy of the name has its t, N and rising leaves; key s is seed s's word on the name. -/
structure OnName (key : Sd → P.Yt) (t : ℕ) (φ : P.File) : Prop where
  t : φ.t = t
  N : φ.N = Fintype.card Sd
  /-- Premise: two places that open to seeds' keys open to different seeds -/
  apart : ∀ p < φ.N, ∀ q < φ.N, ∀ s, φ.raw p = none → φ.raw q = none → φ.Y p = key s → φ.Y q = key s → p = q
theorem View.guess {V : View P} {key : Sd → P.Yt} {t} (up : Finset Sd) (on : ∀ φ ∈ V.files, OnName key t φ) (le : t ≤ Fintype.card Sd)
    (h : V.Thf fun y => ∃ s ∈ up, y = key s) :
    ∃ I ∈ powersetCard (Fintype.card Sd - (t - 1)) univ, I ⊆ up ∧ V.Thf fun y => ∃ s ∈ I, y = key s := by
  obtain ⟨φ, m, o, ho, e, x, hx, i, sh, few⟩ := h
  obtain ⟨et, eN, ap⟩ := on φ m
  let D := (range φ.N).filter (V.Moved (fun y => ∃ s ∈ up, y = key s) φ x.f i o)
  have d : #D < φ.t := few D fun p hp => ⟨mem_range.mp (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have c := card_filter_add_card_filter_not (s := range φ.N) (V.Moved (fun y => ∃ s ∈ up, y = key s) φ x.f i o)
  rw [card_range] at c
  obtain ⟨K, sub, cK⟩ := exists_subset_card_eq (s := (range φ.N).filter fun p => ¬ V.Moved (fun y => ∃ s ∈ up, y = key s) φ x.f i o p)
    (n := Fintype.card Sd - (t - 1)) (by change #D + _ = _ at c; omega)
  have k : ∀ p ∈ K, ∃ s, s ∈ up ∧ φ.raw p = none ∧ φ.Y p = key s := fun p hp =>
    let ⟨a, s, b, c⟩ := not_not.mp (not_or.mp (mem_filter.mp (sub hp)).2).1; ⟨s, b, a, c⟩
  have : Nonempty Sd := Fintype.card_pos_iff.mp (by omega)
  choose! f hf using k
  have lt := fun p (hp : p ∈ K) => mem_range.mp (mem_filter.mp (sub hp)).1
  refine ⟨K.image f, mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injOn fun p hp q hq (e : f p = f q) =>
    ap p (lt p hp) q (lt q hq) _ (hf p hp).2.1 (hf q hq).2.1 (hf p hp).2.2 ((hf q hq).2.2.trans (congrArg key e.symm))).trans cK⟩,
    image_subset_iff.mpr fun p hp => (hf p hp).1, φ, m, o, ho, e, x, hx, i, sh, fun S hS => ?_⟩
  have dj : Disjoint S K := disjoint_left.mpr fun p a b => (hS p a).2.elim
    (fun n => n ⟨(hf p b).2.1, _, mem_image_of_mem f b, (hf p b).2.2⟩) fun y => (mem_filter.mp (sub b)).2 (.inr y)
  have := card_le_card (union_subset (fun p a => mem_range.mpr (hS p a).1) fun p b => mem_range.mpr (lt p b))
  rw [card_union_of_disjoint dj, card_range] at this
  omega
theorem guesses {t} (le : t ≤ Fintype.card Sd) : #(powersetCard (Fintype.card Sd - (t - 1)) (univ : Finset Sd)) = (Fintype.card Sd).choose (t - 1) := by
  rw [card_powersetCard, card_univ, Nat.choose_symm (by omega)]
end WitnessLedger.Par
#print axioms WitnessLedger.Par.View.guess
#print axioms WitnessLedger.Par.guesses
