import LinearLength.Background.Hypergraph
import LinearLength.Statements

/-!
# Expansion leaves no short dependence to find (Section 5)

If `j` equations contain more than `3 j / 2` unknowns, then some unknown occurs in only one of them. It can be chosen
last, to give that equation any value.
-/

noncomputable section

namespace LinearLength
open Finset Hypergraph

variable {K : Type} [Field K] {H : Triples} {R : ℝ} {S : Finset H.Edge}

/-- If every unknown occurred twice, the equations would contain at most `3 j / 2` unknowns. -/
theorem exists_lone_unknown (expands : H.Expands 1.55 R) (small : #S ≤ R) (nonempty : S.Nonempty) :
    ∃ e ∈ S, ∃ i, ∀ e' ∈ S, ∀ j, H.unknown e' j = H.unknown e i → e' = e := by
  classical
  by_contra! shared
  have twice : #(H.unknownsOf S) * 2 ≤ 3 * #S := by
    rw [← sum_card_inter_edgesAt]
    refine (card_nsmul_le_sum _ _ 2 fun v hv => ?_).trans (sum_le_sum_of_subset (subset_univ _))
    obtain ⟨e, he, i, rfl⟩ := mem_unknownsOf.1 hv
    obtain ⟨e', he', j, same, ne⟩ := shared e he i
    exact one_lt_card.2 ⟨e', mem_inter.2 ⟨he', mem_edgesAt.2 ⟨j, same⟩⟩,
      e, mem_inter.2 ⟨he, mem_edgesAt.2 ⟨i, rfl⟩⟩, ne⟩
  replace twice : (#(H.unknownsOf S) * 2 : ℝ) ≤ 3 * #S := by exact_mod_cast twice
  linarith [expands S small, Nat.cast_pos (α := ℝ) |>.2 (card_pos.2 nonempty)]

/-- Any `R` equations can be solved, whatever their right-hand sides are. -/
theorem exists_solution (expands : H.Expands 1.55 R) {c : H.Edge → Fin 3 → K} (nonzero : ∀ e i, c e i ≠ 0)
    (y : H.Edge → K) (small : #S ≤ R) : ∃ x : H.Unknown → K, ∀ e ∈ S, ∑ i, c e i * x (H.unknown e i) = y e := by
  classical
  induction S using Finset.strongInduction with | _ S ih
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · exact ⟨0, by simp⟩
  obtain ⟨e, he, i, lone⟩ := exists_lone_unknown expands small nonempty
  obtain ⟨x, solves⟩ := ih (S.erase e) (erase_ssubset he) ((Nat.cast_le.2 card_erase_le).trans small)
  refine ⟨x + Pi.single (H.unknown e i) ((y e - ∑ j, c e j * x (H.unknown e j)) / c e i), fun e' he' => ?_⟩
  by_cases same : e' = e
  · simp [same, mul_add, sum_add_distrib, Pi.single_apply, (H.distinct e).eq_iff, mul_div_cancel₀ _ (nonzero e i)]
  · have other (j : Fin 3) : H.unknown e' j ≠ H.unknown e i := mt (lone e' he' j) same
    simpa [other] using solves e' (mem_erase.2 ⟨same, he'⟩)

/-- **On an expander, any `R` of the equations are linearly independent.** -/
theorem few_equations_are_independent : FewEquationsAreIndependent := by
  classical
  intro K _ H D R expander c S small
  refine Fintype.linearIndependent_iff.2 fun weight dependence e => ?_
  obtain ⟨x, solves⟩ := exists_solution expander.2 (fun e i => (c e i).ne_zero) (Pi.single e.1 1) small
  simpa [fun e' : S => solves e' e'.2, Pi.single_apply] using congrFun dependence x

end LinearLength
