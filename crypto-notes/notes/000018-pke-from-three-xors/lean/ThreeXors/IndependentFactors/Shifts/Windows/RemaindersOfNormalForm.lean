import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.NormalFormIdentity
import ThreeXors.IndependentFactors.Shifts.Windows.RemainderLiteralsAndGrids

/-! # The remainders of the normal form

The first part of Lemma 26.62. Gathering the unknown terms of a batch into one product for each bin and type leaves four
remainders. Theorem 23.22(e) describes their windows and multidegrees, and here we check that these are preliminary
triples. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys Noise Finset Classical MvPolynomial

namespace Engine
variable {S : Engine} {u : S.Us} {A : S.Ent → S.P}

/-- The data of the unknown terms of a batch lie in the spaces that the normal form expects. -/
theorem dataOf_mem (hA : ∀ x, A x ∈ S.Sp x) (d : S.Dbt u) : S.dataOf A u d ∈
    S.F.symbols.Mon ((S.norm u).sets.Y d ∪ (S.norm u).sets.B d) (S.muSet d.1.1) {u.1.kind.TM} := by
  rw [← congrArg (·.kind.TM) d.2.2]
  exact (hA (.inl ⟨d.1, d.2.1⟩)).2

/-- The remainder in which every renaming contributes its own remainder is a sum on preliminary triples. -/
theorem restAll_preliminary (hA : ∀ x, A x ∈ S.Sp x) (d) :
    (S.norm u).restAll (S.dataOf A u) d ∈ S.F.symbols.span (S.Preliminary u.1) := by
  let j₀ : S.Pos u := ⟨0, List.length_pos_iff.2 u.2.kind.ne_nil⟩
  have : Nonempty (S.Pos u) := ⟨j₀⟩
  refine Symbols.span_le ?_ (Forest.Norm.restAll_mem (dataOf_mem hA) d)
  rintro _ _ _ ⟨e, θ, _, rfl, t, hθ, rfl, rfl, rfl, small⟩
  -- A window contains the intersection of the carriers of d and of all the e j. By (Enough bins), one carrier near d
  -- lies inside all but that of e j₀. Now Lemma 26.57 applies.
  obtain ⟨y, near, sub⟩ := (S.norm u).good.meet d e j₀
  refine Symbols.Mon_le_span_of ⟨remainderPair_of_headers (e j₀) d ((S.mem_near u).1 near).2 hθ (union_subset_union_left
    (subset_inter (inter_subset_left.trans ((S.norm u).good.near d y near)) (Finset.le_inf fun j _ => ?_)))
    (subset_union_right.trans subset_union_right), .inl (regularDegree_add_small small)⟩
  obtain rfl | ne := eq_or_ne j j₀
  exacts [inter_subset_right, inter_subset_left.trans (sub j ne)]

/-- The remainder that contains the data of the other unknown terms is covered by Lemma 26.57. -/
theorem restData_preliminary (hA : ∀ x, A x ∈ S.Sp x) (d) :
    (S.norm u).restData (S.dataOf A u) d ∈ S.F.symbols.span (S.Preliminary u.1) := by
  refine Symbols.span_le ?_ (Forest.Norm.restData_mem (dataOf_mem hA) d)
  rintro _ _ _ ⟨d', -, y, near, θ, _, rfl, t, hθ, rfl, rfl, rfl, small⟩
  exact Symbols.Mon_le_span_of ⟨remainderPair_of_headers d d' ((S.mem_near u).1 near).2 hθ subset_rfl
    (subset_union_right.trans subset_union_right), .inl (regularDegree_add_small small)⟩

/-- So is the one that contains their roots. -/
theorem restPads_preliminary (d) : (S.norm u).restPads d ∈ S.F.symbols.span (S.Preliminary u.1) := by
  refine Symbols.span_le ?_ ((S.norm u).restPads_mem d)
  rintro _ _ t ⟨d', -, y, near, θ, hθ, rfl, rfl, small⟩
  exact Symbols.Mon_le_span_of ⟨remainderPair_of_headers d d' ((S.mem_near u).1 near).2 hθ subset_rfl
    ((subset_univ _).trans subset_union_right), .inl (regularDegree_of_small small)⟩

/-- The remainder from opening the roots of one bin is covered by Lemma 26.56. -/
theorem restOpen_preliminary (y) : (S.norm u).restOpen y ∈ S.F.symbols.span (S.Preliminary u.1) := by
  refine Symbols.span_le ?_ ((S.norm u).restOpen_mem y)
  rintro _ _ t ⟨θ, hθ, rfl, rfl, small⟩
  refine Symbols.Mon_le_span_of ⟨remainderPair_of_bins y.2 y.2 (hθ.mono own_le_currentLit le_rfl) ?_
    (union_subset_union_left inter_subset_left) (last_univ.mono subset_union_right),
    .inl (regularDegree_of_small small)⟩
  have := S.good.graded.wB_succ u.1.pass
  have := Nat.mul_le_mul_right (3 * S.law.size + 6) (Nat.add_le_add_right (u.2.length_le S.good.graded) 1)
  rw [Fintype.card_fin]
  omega

end Engine

end Pke.IndependentFactors.Shift
