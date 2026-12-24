import ThreeXors.ThinTables.Windows.SetSystems
import Foundations.Math.FixedOrder

/-! # The piece of two chunk strings

Definition 24.1 and Lemma 24.2(c). In a region code, every chunk string z has two disjoint halves S⁻(z) and S⁺(z).
Opposite halves of different strings overlap: S⁻(z) ∩ S⁺(z') contains the set of two literals, their piece, which lies
in the first region where the strings differ. This is why cross terms have large windows. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Finset Pke.Keys

variable {Nd : Type} {C : Codes}

/-- The first region in a fixed order. -/
noncomputable def r₀ (C : Codes) : C.Area :=
  (listing univ).head (List.ne_nil_of_mem (mem_listing.2 (mem_univ (Classical.arbitrary _))))

/-- The literal of the code `c` in the first region, with the sign `s` and the chunk `a`. -/
noncomputable def firstRegionLit (s : Bool) (c : C.Region) (a : C.Chunk) : Lit Nd C := .reg s c (r₀ C) a

open Classical in
/-- The first region in which two chunk strings differ, or `r₀` if they are equal. -/
noncomputable def firstDifference (z z' : C.Area → C.Chunk) : C.Area :=
  ((listing univ).find? fun r => z r ≠ z' r).getD (r₀ C)

/-- The negative literal of the chunk `a` and the positive literal of `a'`, in the region `r` of the code `c`. -/
noncomputable def piece (c : C.Region) (r : C.Area) (a a' : C.Chunk) : Finset (Lit Nd C) :=
  {.reg false c r a, .reg true c r a'}

/-- The piece of two chunk strings (Definition 24.1), formed from their chunks in the first region where they differ. -/
noncomputable def pieceOf (c : C.Region) (z z' : C.Area → C.Chunk) : Finset (Lit Nd C) :=
  piece c (firstDifference z z') (z (firstDifference z z')) (z' (firstDifference z z'))

variable {c c' : C.Region} {r : C.Area} {a a' : C.Chunk} {z z' : C.Area → C.Chunk}

theorem firstDifference_ne (h : z ≠ z') : z (firstDifference z z') ≠ z' (firstDifference z z') := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  unfold firstDifference
  cases e : (listing (univ : Finset C.Area)).find? _ with
  | none => simpa [hr] using List.find?_eq_none.1 e r (by simp)
  | some r => simpa using List.find?_some e

theorem card_piece_le : #(piece c r a a' : Finset (Lit Nd C)) ≤ 2 := card_le_two

theorem noClash_piece (h : a ≠ a') : NoClash (piece c r a a' : Finset (Lit Nd C)) := by
  simp [NoClash, piece, Lit.Clash, h, h.symm]

/-- The piece of two different chunk strings is consistent. -/
theorem noClash_pieceOf (h : z ≠ z') : NoClash (pieceOf c z z' : Finset (Lit Nd C)) :=
  noClash_piece (firstDifference_ne h)

variable {X : Type} [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- A negative literal of a chunk string lies in its half S⁻. -/
theorem real_neg_subset (c : C.Region) (z : C.Area → C.Chunk) (r : C.Area) :
    σ.real (.reg false c r (z r)) ⊆ (σ.coded true c z)ᶜ := by
  rw [System.compl_coded]
  exact System.real_reg_subset_coded _ _ _ _

/-- **Lemma 24.2(c).** The piece of `z` and `z'` lies in S⁺(z') and outside S⁺(z). -/
theorem meet_pieceOf_subset (c : C.Region) (z z' : C.Area → C.Chunk) :
    σ.meet (pieceOf c z z') ⊆ σ.coded true c z' \ σ.coded true c z := by
  rw [pieceOf, piece, System.meet_insert, System.meet_singleton, sdiff_eq_inter_compl, inter_comm]
  exact inter_subset_inter (System.real_reg_subset_coded _ _ _ _) (real_neg_subset σ c z _)

end Pke.BiasedNoise
