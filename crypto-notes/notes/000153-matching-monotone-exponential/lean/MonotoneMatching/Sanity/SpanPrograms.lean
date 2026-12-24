import MonotoneMatching.Definitions

/-! # One vector for each variable is a restriction -/

namespace MonotoneMatching

/-- The function `x₀ x₁ ∨ x₁ x₂ ∨ x₂ x₃` has no span program with one vector for each variable, over any field. -/
theorem not_exists_spanProgram_path (F : Type) [Field F] : ¬∃ S : SpanProgram F (Fin 4), S.label.Bijective ∧
    ∀ X, S.Accepts X ↔ {0, 1} ⊆ X ∨ {1, 2} ⊆ X ∨ {2, 3} ⊆ X := by
  rintro ⟨S, labels, computes⟩
  let row := (Equiv.ofBijective _ labels).symm
  have pair (i j : Fin 4) : S.Accepts {i, j} ↔ ∃ a b : F, a • S.vector (row i) + b • S.vector (row j) = S.target := by
    have rows : {r | S.label r ∈ ({i, j} : Set (Fin 4))} = {row i, row j} := by
      ext r
      simp [row, Equiv.eq_symm_apply]
    rw [SpanProgram.Accepts, rows, Set.image_pair, Submodule.mem_span_pair]
  obtain ⟨a, b, h01⟩ := (pair 0 1).1 ((computes _).2 (.inl subset_rfl))
  obtain ⟨c, d, h12⟩ := (pair 1 2).1 ((computes _).2 (.inr (.inl subset_rfl)))
  obtain ⟨e, f, h23⟩ := (pair 2 3).1 ((computes _).2 (.inr (.inr subset_rfl)))
  have h02 := mt ((computes _).1 ∘ (pair 0 2).2) (by simp [Set.insert_subset_iff])
  have h03 := mt ((computes _).1 ∘ (pair 0 3).2) (by simp [Set.insert_subset_iff])
  have h13 := mt ((computes _).1 ∘ (pair 1 3).2) (by simp [Set.insert_subset_iff])
  obtain rfl | ne := eq_or_ne b c
  · -- The vector of the variable 2 is a multiple of that of the variable 0.
    have hd : d ≠ 0 := fun zero => h13 ⟨b, 0, by simpa [zero] using h12⟩
    refine h03 ⟨e * a / d, f, funext fun k => ?_⟩
    have := congrFun h01 k; have := congrFun h12 k; have := congrFun h23 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    field_simp
    grind
  · -- The vector of the variable 1 can be eliminated.
    have := sub_ne_zero.2 ne.symm
    refine h02 ⟨c * a / (c - b), -b * d / (c - b), funext fun k => ?_⟩
    have := congrFun h01 k; have := congrFun h12 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    field_simp
    grind

end MonotoneMatching
