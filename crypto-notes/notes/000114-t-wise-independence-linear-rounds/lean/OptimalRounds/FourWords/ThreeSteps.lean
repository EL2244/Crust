import OptimalRounds.FourWords.Cosines
import OptimalRounds.FourWords.Generation
import OptimalRounds.FourWords.OneMoreGroup

/-!
# Three times from pairs to families (Section 3.4, and Steps 1 to 3 of Theorem 9.1)

The non-linear step `D` does not make a good pair with every linear one, so `one_more_group` is used three times. The
first two uses build up to a vector that is fixed by all affine maps of determinant one. For the third we are then free
to choose new generators of that group, whose cosines with `D` are small.

The three errors are `1.5 e`, `1.5 e` and `2 e`.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv

variable {F : Type} [Field F] [CharP F 2]

variable (F) in
/-- The group that the first step reaches. -/
abbrev G : Subgroup (Perm (Block F)) := U F 0 ⊔ (A F ⊔ Z F)

/-- Two commutators isolate the square in `Z`, and so recover the linear step that `Z` came from. -/
theorem root_le_G : root F 2 3 ≤ G F := Tv_le_iff.2 fun c => by
  have inU : root F 0 1 ≤ G F := le_sup_of_le_left (root_le_adding 0 1)
  have inA : root F 1 0 ≤ G F := le_sup_of_le_right (le_sup_of_le_left (root_le_adding 1 0))
  have inZ : _ ∈ G F := Subgroup.mem_sup_right (Subgroup.mem_sup_right ((mem_Z _).2 ⟨c, rfl⟩))
  have square_to_x₄ : shear 0 (fun x => x 3 ^ 2) c ∈ G F := mem_of_commutator (inU (shear_mem 1)) inZ (by compute_words)
  have square_to_x₁ : shear 1 (fun x => x 3 ^ 2) c ∈ G F :=
    mem_of_commutator (inA (shear_mem 1)) square_to_x₄ (by compute_words)
  exact ((G F).mul_mem_cancel_right square_to_x₁).1 inZ

variable [Fintype F] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : OrthRep (Perm (Block F)) E} {f : E}

/-- **Step 1.** The random steps `U₄` make a vector that `A` and `Z` fix almost fixed by `G`. -/
theorem almost_fixed_by_G (small : e F ≤ 1 / 128) (hA : ρ.Fixed (A F) f) (hZ : ρ.Fixed (Z F) f) :
    ‖ρ.avg (U F 0) f - ρ.avg (G F) f‖ ≤ 1.5 * e F * ‖f‖ := by
  rw [← ρ.avg_avg_of_ge (le_sup_left : U F 0 ≤ G F)]
  exact one_more_group (near := [A F, Z F]) (far := []) e_nonneg (by norm_num)
    (pairs := by simp [cos_U_A, cos_U_Z, cos_of_normalizes Z_normalizes_A])
    (harmless := by simp)
    (generate := by simp)
    (fixed := by simp [hA, hZ])
    (room := by norm_num; linarith)

/-- **Step 2.** `G` has three steps of a cycle through the words. The random step `x₃ += c x₁` closes it. -/
theorem almost_fixed_by_SL (small : e F ≤ 1 / 128) (hG : ρ.Fixed (G F) f) :
    ‖ρ.avg (root F 3 1) f - ρ.avg (SL F) f‖ ≤ 1.5 * e F * ‖f‖ := by
  have inA : root F 1 0 ≤ G F := le_sup_of_le_right (le_sup_of_le_left (root_le_adding 1 0))
  have inU : root F 0 2 ≤ G F := le_sup_of_le_left (root_le_adding 0 2)
  rw [← ρ.avg_avg_of_ge (root_le_SL 3 1)]
  exact one_more_group (near := [root F 1 0, root F 2 3]) (far := [root F 0 2]) e_nonneg (by norm_num)
    (pairs := by simp; split_ands <;> exact cos_roots)
    (harmless := List.forall_mem_singleton.2 (commuting_roots (by decide) (by decide)).normalizes)
    (generate := fun H all =>
      SL_le_of_cycle (i := 3) (j := 1) (k := 0) (l := 2)
        (all _ (by simp)) (all _ (by simp)) (all _ (by simp)) (all _ (by simp)))
    (fixed := by simp [hG.mono inA, hG.mono inU, hG.mono root_le_G])
    (room := by norm_num; linarith)

variable (F) in
/-- A key on the word `x₃` alone. -/
abbrev keyWord : Subgroup (Perm (Block F)) := Tv 3 fun _ => 1

/-- The new generators of the affine maps are a cycle of linear steps and a key on one word. They make good pairs with
`D` and with each other. -/
theorem new_generators_pairs :
    [D F, root F 0 3, root F 1 0, root F 2 1, root F 3 2, keyWord F].Pairwise SmallCosine := by
  have D₁₄ : SmallCosine (D F) (root F 1 0) := cos_slide_turn (fun x => x 0 * x 2) fun a c => by compute_words
  have D₂₁ : SmallCosine (D F) (root F 2 1) := cos_slide_turn (fun x => x 1 ^ 2) fun a c => by compute_words
  have key₄₃ : SmallCosine (root F 0 3) (keyWord F) := cos_slide_turn (fun _ => 1) fun a c => by compute_words
  have key₁₄ : Commuting (keyWord F) (root F 1 0) := commuting_Tv fun a c => by compute_words
  have key₂₁ : Commuting (keyWord F) (root F 2 1) := commuting_Tv fun a c => by compute_words
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil,
    and_true]
  exact ⟨⟨cos_D_opposite, D₁₄, D₂₁, cos_same_target, cos_same_target⟩,
    ⟨cos_roots, cos_roots, cos_roots, key₄₃⟩,
    ⟨cos_roots, cos_roots, cos_of_normalizes key₁₄.normalizes⟩,
    ⟨cos_roots, cos_of_normalizes key₂₁.normalizes⟩,
    cos_same_target⟩

variable [DecidableEq F]

/-- With `D` they generate all even permutations. -/
theorem new_generators_generate (H : Subgroup (Perm (Block F)))
    (all : ∀ X ∈ [D F, root F 0 3, root F 1 0, root F 2 1, root F 3 2, keyWord F], X ≤ H) :
    alternatingGroup (Block F) ≤ H := by
  simp only [List.forall_mem_cons] at all
  obtain ⟨hD, h₄₃, h₁₄, h₂₁, h₃₂, key, -⟩ := all
  have linear : SL F ≤ H := SL_le_of_cycle h₄₃ h₃₂ h₂₁ h₁₄
  refine alternating_le linear key ?_
  simpa only [Adds, shear_mul_shear, one_mul, CharTwo.add_cancel_left] using
    H.mul_mem (linear (root_le_SL 3 0 (shear_mem 1))) (hD (shear_mem 1))

/-- **Step 3.** The non-linear step `D` almost erases a bias that the affine maps fix. -/
theorem norm_avg_D_le (small : e F ≤ 1 / 128) (keyed : ρ.Fixed (translations _) f) (linear : ρ.Fixed (SL F) f)
    (bias : ρ.avg (alternatingGroup _) f = 0) : ‖ρ.avg (D F) f‖ ≤ 2 * e F * ‖f‖ := by
  have is_key : keyWord F ≤ translations _ := Tv_le_iff.2 fun c => ⟨Pi.single 3 c, by compute_words⟩
  rw [← sub_zero (ρ.avg (D F) f), ← avg_alternating_avg (X := D F) bias]
  exact one_more_group (near := [root F 0 3, root F 1 0, root F 2 1]) (far := [root F 3 2, keyWord F])
    e_nonneg zero_le_two
    (pairs := new_generators_pairs)
    (harmless := by simp [commuting_same_target.normalizes])
    (generate := new_generators_generate)
    (fixed := by simp [linear.mono (root_le_SL _ _), keyed.mono is_key])
    (room := by norm_num; linarith)

/-- The three steps together. -/
theorem three_steps (small : e F ≤ 1 / 128) (keyed : ρ.Fixed (translations _) f) (hA : ρ.Fixed (A F) f)
    (hZ : ρ.Fixed (Z F) f) (bias : ρ.avg (alternatingGroup _) f = 0) :
    ‖ρ.avg (D F) (ρ.avg (root F 3 1) (ρ.avg (U F 0) f))‖ ≤ 5 * e F * ‖f‖ := by
  have shrinks (X : Subgroup (Perm (Block F))) := (ρ.isProjection X).norm_le
  have first := almost_fixed_by_G small hA hZ
  have second := almost_fixed_by_SL small (ρ.fixed_avg (G F) f)
  have still_keyed : ρ.Fixed (translations _) (ρ.avg (SL F) (ρ.avg (G F) f)) :=
    fixed_avg_of_normalizes (fixed_avg_of_normalizes keyed <|
      sup_le adding_normalizes_translations (sup_le adding_normalizes_translations Z_normalizes_translations))
      adding_normalizes_translations
  have third := norm_avg_D_le small still_keyed (ρ.fixed_avg _ _) (avg_alternating_avg (avg_alternating_avg bias))
  set f₁ := ρ.avg (G F) f
  set f₂ := ρ.avg (SL F) f₁
  have := e_nonneg (F := F)
  calc ‖ρ.avg (D F) (ρ.avg (root F 3 1) (ρ.avg (U F 0) f))‖
    _ = ‖ρ.avg (D F) (ρ.avg (root F 3 1) (ρ.avg (U F 0) f - f₁)) + ρ.avg (D F) (ρ.avg (root F 3 1) f₁ - f₂) +
        ρ.avg (D F) f₂‖ := by simp
    _ ≤ 1.5 * e F * ‖f‖ + 1.5 * e F * ‖f₁‖ + 2 * e F * ‖f₂‖ :=
      norm_add_le_of_le (norm_add_le_of_le ((shrinks _ _).trans ((shrinks _ _).trans first))
        ((shrinks _ _).trans second)) third
    _ ≤ 1.5 * e F * ‖f‖ + 1.5 * e F * ‖f‖ + 2 * e F * ‖f‖ := by
      gcongr
      exacts [shrinks _ f, (shrinks _ f₁).trans (shrinks _ f)]
    _ = 5 * e F * ‖f‖ := by norm_num; ring

end OptimalRounds.FourWords
