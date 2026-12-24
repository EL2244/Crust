import RankBarrier.Definitions

/-! # Words, and the spaces of forms in variables that do not commute -/

noncomputable section

namespace RankBarrier

open AddMonoidAlgebra

variable {F : Type} [Field F] {n e e' : ℕ} {f g : NCPolynomial (Fin n) F}

/-- A word, as a polynomial. -/
def word (u : List (Fin n)) : NCPolynomial (Fin n) F := single (.ofList u) 1

theorem word_append (u v : List (Fin n)) : (word (u ++ v) : NCPolynomial (Fin n) F) = word u * word v := by
  rw [word, word, word, single_mul_single, mul_one]
  rfl

/-- The space `S_e` of Section 7, spanned by the words of length `e`. -/
def wordSpace (F : Type) [Field F] (n e : ℕ) : Submodule F (NCPolynomial (Fin n) F) :=
  .span F (word '' {u | u.length = e})

theorem word_mem_wordSpace {u : List (Fin n)} (h : u.length = e) : word u ∈ wordSpace F n e :=
  Submodule.subset_span ⟨u, h, rfl⟩

theorem ncX_mem_wordSpace (i : Fin n) : ncX i ∈ wordSpace F n 1 := Submodule.subset_span ⟨[i], rfl, rfl⟩

theorem wordSpace_le {S : Submodule F (NCPolynomial (Fin n) F)} (h : ∀ u, u.length = e → word u ∈ S) :
    wordSpace F n e ≤ S :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem wordSpace_eq_span_range : wordSpace F n e = .span F (.range fun u : Fin e → Fin n => word (.ofFn u)) := by
  refine congrArg _ (Set.ext fun _ => ⟨?_, ?_⟩)
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨u.get, by simp⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, List.length_ofFn, rfl⟩

instance : FiniteDimensional F (wordSpace F n e) :=
  wordSpace_eq_span_range (F := F) ▸ FiniteDimensional.span_of_finite F (Set.finite_range _)

/-- These spaces are the grading by the length of words. -/
theorem wordSpace_eq_gradeBy : wordSpace F n e = gradeBy F FreeAddMonoid.length e :=
  (supported_eq_span_single F {u : FreeAddMonoid (Fin n) | u.length = e}).symm

theorem mul_mem_wordSpace (hf : f ∈ wordSpace F n e) (hg : g ∈ wordSpace F n e') : f * g ∈ wordSpace F n (e + e') := by
  rw [wordSpace_eq_gradeBy] at hf hg ⊢
  exact (gradeBy.gradedMonoid (R := F) ⟨⟨FreeAddMonoid.length (α := Fin n), rfl⟩, FreeAddMonoid.length_add⟩).mul_mem hf hg

theorem ncForms_eq_wordSpace : ncForms n e F = wordSpace F n e := by
  rw [wordSpace_eq_gradeBy]
  exact Set.ext fun f => forall_congr' fun u => imp_congr_left Finsupp.mem_support_iff.symm

end RankBarrier
