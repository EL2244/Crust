import Mathlib

/-!
# Rado's theorem on independent transversals

This is Lemma 6.3. We prove it for any monotone submodular function, such as the rank of a set of vectors.
-/

noncomputable section

namespace AffineExtractors

open Finset Module Submodule

variable {κ : Type*} [DecidableEq κ]

/-- The two properties of a rank function that Rado's theorem uses. -/
structure IsSubmodular (r : Finset κ → ℕ) : Prop where
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  union_inter : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

/-- The rank of a set together with a given set `J`, after any renaming of the elements, is again submodular. -/
theorem IsSubmodular.given {r : Finset κ → ℕ} (hr : IsSubmodular r) (J : Finset κ) (f : κ → κ) :
    IsSubmodular fun K => r (J ∪ K.image f) := by
  have mono {A B : Finset κ} (h : A ⊆ B) : J ∪ A.image f ⊆ J ∪ B.image f :=
    union_subset_union_right (image_subset_image h)
  refine ⟨fun h => hr.mono (mono h), fun A B => le_trans ?_ (hr.union_inter _ _)⟩
  rw [image_union, union_union_distrib_left]
  exact Nat.add_le_add_left (hr.mono (subset_inter (mono inter_subset_left) (mono inter_subset_right))) _

section Transversals

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : Finset κ → ℕ} {c : ℕ} {S : ι → Finset κ}

/-- Any `e` of the sets `S i` together have rank at least `c + e`. -/
def RadoCondition (r : Finset κ → ℕ) (c : ℕ) (S : ι → Finset κ) : Prop := ∀ I : Finset ι, c + #I ≤ r (I.biUnion S)

omit [Fintype ι] in
/-- Of two elements of one set, one can be removed. Otherwise two families would fail, and then so would their union or
their intersection. -/
theorem RadoCondition.erase (h : RadoCondition r c S) (hr : IsSubmodular r) (i : ι) {a b : κ} (ne : a ≠ b) :
    RadoCondition r c (fun j => {x ∈ S j | (j, x) ≠ (i, a)}) ∨
      RadoCondition r c fun j => {x ∈ S j | (j, x) ≠ (i, b)} := by
  have involves {a : κ} {I : Finset ι} (fails : ¬c + #I ≤ r (I.biUnion fun j => {x ∈ S j | (j, x) ≠ (i, a)})) : i ∈ I :=
    by_contra fun absent => fails <| (h I).trans <| hr.mono fun x => by
      simp only [mem_biUnion, mem_filter]
      grind
  refine or_iff_not_imp_left.2 fun fails J => by_contra fun hJ => ?_
  obtain ⟨I, hI⟩ := not_forall.1 fails
  have := involves hI
  have := involves hJ
  generalize hA : (I.biUnion fun j => {x ∈ S j | (j, x) ≠ (i, a)}) = A at hI
  generalize hB : (J.biUnion fun j => {x ∈ S j | (j, x) ≠ (i, b)}) = B at hJ
  have union : (I ∪ J).biUnion S ⊆ A ∪ B := fun x => by
    simp only [← hA, ← hB, mem_biUnion, mem_union, mem_filter]
    grind
  have inter : ((I ∩ J).erase i).biUnion S ⊆ A ∩ B := fun x => by
    simp only [← hA, ← hB, mem_biUnion, Finset.mem_inter, mem_erase, mem_filter]
    grind
  have := (h _).trans (hr.mono union)
  have := (h _).trans (hr.mono inter)
  have := hr.union_inter A B
  have := card_union_add_card_inter I J
  have := pred_card_le_card_erase (s := I ∩ J) (a := i)
  omega

/-- **Rado's theorem.** One element can be picked from each set so that each raises the rank. -/
theorem RadoCondition.exists_transversal (h : RadoCondition r c S) (hr : IsSubmodular r) (empty : r ∅ ≤ c) :
    ∃ pick : ι → κ, (∀ i, pick i ∈ S i) ∧ c + Fintype.card ι ≤ r (univ.image pick) := by
  induction size : ∑ i, #(S i) using Nat.strong_induction_on generalizing S with | _ _ ih =>
  by_cases single : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a = b
  · have nonempty (i) : ∃ a, a ∈ S i := nonempty_iff_ne_empty.2 fun e => by
      have := h {i}
      rw [singleton_biUnion, e, card_singleton] at this
      omega
    choose pick mem using nonempty
    refine ⟨pick, mem, (h univ).trans (hr.mono fun a ha => ?_)⟩
    obtain ⟨i, hi, ha⟩ := mem_biUnion.1 ha
    exact mem_image.2 ⟨i, hi, single i _ (mem i) a ha⟩
  · push Not at single
    obtain ⟨i, a, ha, b, hb, ne⟩ := single
    obtain ⟨a, ha, smaller⟩ : ∃ a ∈ S i, RadoCondition r c fun j => {x ∈ S j | (j, x) ≠ (i, a)} :=
      (h.erase hr i ne).elim (⟨a, ha, ·⟩) (⟨b, hb, ·⟩)
    obtain ⟨pick, mem, rank⟩ := ih _ (size ▸ sum_lt_sum (fun _ _ => card_filter_le _ _)
      ⟨i, mem_univ i, card_lt_card (filter_ssubset.2 ⟨a, ha, by simp⟩)⟩) smaller rfl
    exact ⟨pick, fun j => (mem_filter.1 (mem j)).1, rank⟩

end Transversals

/-! ## The rank of a set of vectors -/

variable (𝕃 : Type*) {V : Type*} [Field 𝕃] [AddCommGroup V] [Module 𝕃 V] (p : κ → V)

/-- `rk(I)` of Definition 6.4: the dimension of the span of the vectors `p j` with `j ∈ I`. -/
def rk (I : Finset κ) : ℕ := (p '' I).finrank 𝕃

instance (I : Finset κ) : FiniteDimensional 𝕃 (span 𝕃 (p '' I)) := .span_of_finite 𝕃 (I.finite_toSet.image p)

theorem isSubmodular_rk : IsSubmodular (rk 𝕃 p) := by
  have mono {A B : Finset κ} (h : A ⊆ B) : span 𝕃 (p '' A) ≤ span 𝕃 (p '' B) := span_mono (Set.image_mono h)
  refine ⟨fun h => finrank_mono (mono h), fun A B => ?_⟩
  refine (Nat.add_le_add ?_ (finrank_mono (le_inf (mono inter_subset_left) (mono inter_subset_right)))).trans
    (finrank_sup_add_finrank_inf_eq _ _).le
  rw [rk, Set.finrank, coe_union, Set.image_union, span_union]

omit [DecidableEq κ] in
theorem rk_le_card (I : Finset κ) : rk 𝕃 p I ≤ #I := by
  classical
  rw [rk, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

omit [DecidableEq κ] in
theorem linearIndepOn_iff_rk (I : Finset κ) : LinearIndepOn 𝕃 p I ↔ #I = rk 𝕃 p I := by
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, rk, Set.image_eq_range]
  simp

end AffineExtractors
