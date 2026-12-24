import DenseCNF.Lifting.Closure
import DenseCNF.Matroids.Rado
/-!
# Solving for bits in distinct blocks (Proposition 11.1, second step)

Outside the full blocks, the equations of a closed space can be solved for one marked bit in each block, whatever the
other bits are.
-/
namespace DenseCNF.Blocks
open Finset

section
variable {Block Bit : Type} [DecidableEq Block] [DecidableEq Bit] [Fintype Block] [Fintype Bit] [Nonempty Bit]

/-- If `Z` has at most `|J|` independent forms on any set `J` of blocks, then one bit in each block can be marked so
that every nonzero form of `Z` uses a marked bit. This is the defect form of Rado's theorem. -/
theorem exists_marks_of_safe {Z : Space (Form (Block × Bit))} (safe : ∀ J, dim (blockSpace J ⊓ Z) ≤ #J) :
    ∃ marked : Block → Bit, ∀ f ∈ Z, (∀ i, f (i, marked i) = 0) → f = 0 := by
  let avoiding (A : Finset (Block × Bit)) := formsOn Aᶜ ⊓ Z
  have shrinks {A B} (h : A ⊆ B) : avoiding B ≤ avoiding A := inf_le_inf_right Z (formsOn_mono (compl_subset_compl.2 h))
  have bounded (A) : dim (avoiding A) ≤ Fintype.card Block :=
    (dim_mono (inf_le_inf_right Z (formsOn_mono (subset_univ _)))).trans (safe univ)
  -- The rank of the columns `A` in a basis of `Z`, plus the number of blocks that need no pivot.
  let r (A : Finset (Block × Bit)) := if A = ∅ then 0 else Fintype.card Block - dim (avoiding A)
  have isRank : IsRank r := by
    refine ⟨ite_eq_left rfl, fun A B h => ?_, fun A B => ?_⟩
    · have := dim_mono (shrinks h)
      have : B = ∅ → A = ∅ := fun empty => subset_empty.1 (empty ▸ h)
      simp only [r]; split_ifs <;> first | omega | tauto
    · obtain rfl | hA := eq_or_ne A ∅
      · simp [add_comm]
      obtain rfl | hB := eq_or_ne B ∅
      · simp
      have := dim_mono (_root_.sup_le (shrinks (inter_subset_left (s₂ := B))) (shrinks (inter_subset_right (s₁ := A))))
      have : dim (avoiding A ⊓ avoiding B) ≤ dim (avoiding (A ∪ B)) :=
        dim_mono fun f => by simp only [avoiding, Submodule.mem_inf, mem_formsOn, mem_compl, mem_union]; grind
      have := dim_sup_add_dim_inf (avoiding A) (avoiding B)
      have := bounded (A ∩ B)
      have := bounded (A ∪ B)
      simp only [r, union_eq_empty, hA, hB, false_and, ite_false]; split_ifs <;> omega
  have rado : RadoCondition r fun i : Block => {i} ×ˢ univ := fun S => by
    obtain rfl | nonempty := S.eq_empty_or_nonempty
    · simp
    have : dim (avoiding (S.biUnion fun i => {i} ×ˢ univ)) ≤ #Sᶜ :=
      (dim_mono (inf_le_inf_right Z (formsOn_mono fun ⟨i, j⟩ => by simp))).trans (safe _)
    have := card_add_card_compl S
    have columns := nonempty.biUnion fun i _ => (singleton_nonempty i).product (univ_nonempty (α := Bit))
    simp only [r, ite_eq_right columns.ne_empty]
    omega
  obtain ⟨t, mem, independent⟩ := rado.exists_transversal isRank
  have none : avoiding (univ.image t) = ⊥ := dim_eq_zero.1 <| by
    have full := independent univ
    have := bounded (univ.image t)
    simp only [r, card_univ] at full; split_ifs at full <;> omega
  refine ⟨fun i => (t i).2, fun f hf unmarked => none.le ⟨mem_formsOn.2 fun v hv => ?_, hf⟩⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 (notMem_compl.1 hv)
  exact (congrArg f (Prod.ext (y := (i, (t i).2)) (mem_singleton.1 (mem_product.1 (mem i)).1) rfl)).trans (unmarked i)

/-- Bits can be marked so that a closed space says nothing about the unmarked bits outside its full blocks. -/
theorem exists_marks (X : Space (Form (Block × Bit))) :
    ∃ marked : Block → Bit, Disjoint (cl X) (formsOn {v | v.1 ∉ fullBlocks X ∧ v.2 ≠ marked v.1}) := by
  have safe (J : Finset Block) : dim (blockSpace J ⊓ (blockSpace (fullBlocks X)ᶜ ⊓ cl X)) ≤ #J :=
    calc _ ≤ dim (blockSpace (J \ fullBlocks X) ⊓ cl X) :=
          dim_mono fun f => by simp only [Submodule.mem_inf, mem_blockSpace, mem_compl, mem_sdiff]; grind
      _ ≤ #(J \ fullBlocks X) := by
          obtain empty | nonempty := (J \ fullBlocks X).eq_empty_or_nonempty
          · simp [empty, blockSpace]
          · exact (dim_inf_cl_lt sdiff_disjoint nonempty).le
      _ ≤ #J := card_le_card sdiff_subset
  obtain ⟨marked, h⟩ := exists_marks_of_safe safe
  refine ⟨marked, Submodule.disjoint_def.2 fun f hf free => h f ⟨mem_blockSpace.2 fun v hv => ?_, hf⟩ fun i => ?_⟩
  all_goals exact mem_formsOn.1 free _ (by simp_all)

end

variable {E : Type} [AddCommGroup E] [Module 𝔽₂ E] {U Free : Space E}

/-- Any point `p` can be corrected so that it keeps the old answers `x` on `U`, without touching the free forms. To
guess the result on a space `Q`, one must guess `dim(Q | U)` independent forms at `p`. -/
theorem exists_correction [Finite E] (h : Disjoint U Free) (x : Point E) :
    ∃ correct : Point E → Point E, (∀ p, Agree U x (correct p)) ∧ (∀ p, Agree Free p (correct p)) ∧
      ∀ Q guess, ∃ Q' guess', dim Q' = dimOver Q U ∧ ∀ p, Agree Q guess (correct p) → Agree Q' guess' p := by
  obtain ⟨π, rfl, fixes⟩ : ∃ π : E →ₗ[𝔽₂] E, LinearMap.ker π = U ∧ ∀ f ∈ Free, π f = f :=
    have ⟨C, le, compl⟩ := h.symm.exists_isCompl
    ⟨C.projection U compl, Submodule.ker_projection compl, fun f hf => Submodule.projection_apply_left compl ⟨f, le hf⟩⟩
  refine ⟨fun p => x + (p - x) ∘ₗ π, fun p f hf => by simp [LinearMap.mem_ker.1 hf], fun p f hf => by simp [fixes f hf],
    fun Q guess => ?_⟩
  by_cases possible : ∃ p : Point E, Agree Q guess (x + (p - x) ∘ₗ π)
  · obtain ⟨p₀, h₀⟩ := possible
    refine ⟨Q.map π, p₀, dim_map π Q, ?_⟩
    rintro p hp _ ⟨f, hf, rfl⟩
    simpa using h₀.symm.trans hp hf
  · exact ⟨Q.map π, 0, dim_map π Q, fun p hp => absurd ⟨p, hp⟩ possible⟩

end DenseCNF.Blocks
