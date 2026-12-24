import Foundations.Bits.Degree
import LearningDnf.ManyKeys.SplitGenerator

/-! # Computing a pad from uniform labels

A pad is a polynomial of degree T in a secret string ψ. The main part is linear in the indicators of the digests, and each
cylinder intersection is a product of T values. The new key must not contain ψ, because ψ is tied to the public table. It
contains labels K + c ψ instead, where K is uniform and c is a bit of a view of the hidden point. The factors of a product
use T different bits c₁, …, c_T. Evaluating the polynomial at the labels then gives c₁ ⋯ c_T times the pad, plus terms of
lower degree in c.

This takes the place of the paper's share conversion (Lemma 10.4), which needs only about log T bits c. We can afford T. -/

noncomputable section
namespace LearningDnf.ManyKeys
open Pke Finset

/-- A label for each value of each digest, and for each factor of each cylinder intersection. The addresses are pairs of a
slot and some m : M, and the first kind of label does not depend on m. -/
abbrev Labels (T f μ C : ℕ) (Piece Slot M : Type) : Type :=
  (Slot → Blocks T f → Piece → V μ → F2) × (Slot × M → Fin C → Fin T → Blocks T f → F2)

variable {T f μ C L : ℕ} {Piece κ Slot M : Type} [Fintype Piece]

/-- The polynomial that computes the pad at the address (a, y), evaluated at the labels U. Factor j is made to ignore
block j. -/
def padAt (table : Slot × M → Blocks T f → Piece → V μ → F2) (U : Labels T f μ C Piece Slot M) (a : Slot × M)
    (y : Blocks T f) : F2 :=
  ∑ i, ∑ q, U.1 a.1 y i q * table a y i q + ∑ ν, ∏ j, U.2 a ν j (Function.update y j 0)

/-- A product of affine functions is its leading term plus terms of lower degree. -/
theorem degLE_prod_sub_leading {ι : Type} [Finite ι] (K h : ι → F2) (s : Finset ι) :
    DegLE (fun c : ι → F2 => ∏ j ∈ s, (K j + c j * h j) - ∏ j ∈ s, c j * h j) (#s - 1) := by
  classical
  have linear (j : ι) : DegLE (fun c : ι → F2 => c j * h j) 1 := (DegLE.apply j).mul (e := 0) (DegLE.const (h j))
  induction s using Finset.induction_on with
  | empty => exact (DegLE.const 0).congr fun _ => by simp
  | insert a s new ih =>
    rcases s.eq_empty_or_nonempty with rfl | nonempty
    · exact (DegLE.const (K a)).congr fun _ => by simp
    have := nonempty.card_pos
    have all := DegLE.prod s fun j _ => (DegLE.const (K j)).add (linear j)
    rw [card_insert_of_notMem new]
    refine ((((DegLE.const (d := 0) (K a)).mul all).mono (by simp)).add (((linear a).mul ih).mono (by omega))).congr fun c => ?_
    rw [prod_insert new, prod_insert new]
    ring

/-- **The labels compute the pad, in the top degree.** The offset is c ψ, where each slot has its own T bits c. -/
theorem exists_offset [NeZero T] [Fintype Slot] [Fintype M] (G : SplitGenerator T f μ C Piece κ (Slot × M) L) (ω : G.Ω) :
    ∃ offset : (Slot → V T) → Labels T f μ C Piece Slot M, ∀ K a y, ∃ lower : V T → F2, DegLE lower (T - 1) ∧
      ∀ c, padAt (G.table ω) (K + offset c) a y = (∏ j, c a.1 j) * G.pad ω a y + lower (c a.1) := by
  choose h ignores remainder using fun a => (G.remainder ω a).exists_eq
  refine ⟨fun c => (fun s y i q => if q = G.digest y i (G.key ω) then ∏ j, c s j else 0, fun a ν j y => c a.1 j * h a ν j y),
    fun K a y => ⟨_, (DegLE.const (∑ i, ∑ q, K.1 a.1 y i q * G.table ω a y i q)).add (DegLE.sum univ fun ν _ =>
      (degLE_prod_sub_leading (fun j => K.2 a ν j (Function.update y j 0)) (h a ν · y) univ).mono (by simp)), fun c => ?_⟩⟩
  have same (ν j) : h a ν j (Function.update y j 0) = h a ν j y := ignores a ν j fun i ne => Function.update_of_ne ne ..
  have pad : G.pad ω a y = ∑ ν, ∏ j, h a ν j y + ∑ i, G.table ω a y i (G.digest y i (G.key ω)) := by
    rw [← remainder, add_add_cancel_right]
  simp only [padAt, pad, Prod.fst_add, Prod.snd_add, Pi.add_apply, same, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true, sum_sub_distrib, prod_mul_distrib, ← mul_sum]
  ring

end LearningDnf.ManyKeys
