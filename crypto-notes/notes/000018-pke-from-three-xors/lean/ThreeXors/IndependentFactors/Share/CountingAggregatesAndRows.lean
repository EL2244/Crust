import ThreeXors.IndependentFactors.Share.StagesAlongLevels

/-! # Counting aggregates and common factors

The descent has at most one aggregate for each class and eight more for each stage, as in Theorem 20.26(b). The numbers
of common factors in a row are bounded by powers of the number of chunks, as in (20.5). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- A set with distinct words of length `l` over `H` has at most |H|^l elements. -/
theorem Naming.card_le {α H : Type} [Fintype α] [Fintype H] {l : ℕ} (c : Naming α H l) :
    Fintype.card α ≤ Fintype.card H ^ l :=
  (Fintype.card_le_of_injective (β := List.Vector H l) (fun a => ⟨c.f a, c.length a⟩)
    fun _ _ e => c.inj (congrArg Subtype.val e)).trans_eq (card_vector l)

namespace Fall

variable {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X} (F : Fall σ)
  {b l : ℕ} {P : Pairs X} (N : P.Names C.Chunk l) {Cl : Type} [Fintype Cl] (cls : P.O → Cl)

/-- Each stage adds at most eight aggregates: one for its step and seven for the classes of the stage below. -/
theorem card_aggregates_fall : Fintype.card (F.fall b N cls).L ≤ Fintype.card Cl + 8 * b := by
  induction b generalizing P l Cl with
  | zero => exact (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le _)
  | succ b ih =>
    have := ih (F.nextNames b N (F.name b N)) (F.nextClass b P)
    rw [Fintype.card_congr (show (F.fall (b + 1) N cls).L ≃ Cl ⊕ Unit ⊕ _ from .refl _)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at this ⊢
    omega

/-- Every share comes from a stage below `b`. -/
theorem kind_fall_lt (j : (F.fall b N cls).J) : ((F.fall b N cls).kind j).1 < b := by
  induction b generalizing P l Cl with
  | zero => exact j.elim
  | succ b ih =>
    rcases j with _ | j
    exacts [b.lt_succ_self, (ih _ _ j).trans b.lt_succ_self]

/-- Every aggregate other than those of the classes has the mark of a stage below `b`. -/
theorem mark_fall_lt {t : (F.fall b N cls).L} {κ} (h : (F.fall b N cls).mark t = .inr κ) : κ.1 < b := by
  induction b generalizing P l Cl κ with
  | zero => exact t.elim
  | succ b ih =>
    rcases t with _ | _ | t <;> cases h
    · exact b.lt_succ_self
    · change (((F.fall b _ _).mark t).elim (b, ·) id).1 < _
      cases ht : (F.fall b _ _).mark t
      exacts [b.lt_succ_self, (ih _ _ ht).trans b.lt_succ_self]

/-- A bound on the number of keyed common factors. -/
theorem card_row_le (b : ℕ) : Fintype.card (F.Row b) ≤ Fintype.card C.Chunk ^ (7 * F.m + 1) := (F.wordRow b).card_le

/-- A bound on the number of uniform common factors. -/
theorem card_col_le (b : ℕ) : Fintype.card (F.Col b) ≤ Fintype.card C.Chunk ^ (5 * F.m + 1) := (F.wordCol b).card_le

end Fall

end Pke.IndependentFactors
