import AESIndependence.Angles.CosineRules
import AESIndependence.Angles.Damping
import AESIndependence.Word.OppositeRoots
import OptimalRounds.FourWords.Multipliers

/-!
# The steps mix quickly in pairs (Lemma 9.3(a), (b))

Three more groups appear when random steps are combined, or moved through a neighbouring gate. They are called `A`, `Z`
and `D`, as in the paper. Every pair of groups that the proof uses has cosine at most `e = 1 / √q`. Most pairs commute
or are a slide and a turn. The exception is two words that are added to each other, which generate `SL₂(F)`.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv
open Subgroup (normalizer)

variable (F : Type) [Field F]

/-- All linear steps with target `x₁`. -/
abbrev A : Subgroup (Perm (Block F)) := adding F {1} {2, 3, 0}

/-- The step `x₂ += c x₃`, seen through the gate `σ₁`. It also adds `c x₃²` to `x₁`. -/
def Z : Subgroup (Perm (Block F)) := after (gate F 1) (root F 2 3)

/-- The non-linear step `x₃ += c (x₄ + x₁ x₂)`. -/
abbrev D : Subgroup (Perm (Block F)) := Tv 3 fun x => x 0 + x 1 * x 2

variable {F} {i j k l : Fin 4} {φ θ : Block F → F}

theorem mem_after_Tv {g p : Perm (Block F)} {moved : F → Perm (Block F)} (h : ∀ c, shear i φ c * g = g * moved c) :
    p ∈ after g (Tv i φ) ↔ ∃ c, moved c = p := by
  simp [mem_after, mem_Tv, eq_mul_inv_iff_mul_eq, h]

/-- All steps with the same target lie in one abelian group. -/
theorem target_abelian (i : Fin 4) : Commuting (⨆ φ : Block F → F, Tv i φ) (⨆ φ, Tv i φ) :=
  iSup_le fun _ => Commuting.symm (iSup_le fun _ => commuting_same_target)

theorem Tv_normalizes_adding {J : Finset (Fin 4)} : Tv i φ ≤ normalizer (adding F {i} J) :=
  Commuting.normalizes <| Commuting.symm <| adding_le_iff.2 fun _ target _ _ =>
    Finset.mem_singleton.1 target ▸ commuting_same_target

section
variable [CharP F 2]

theorem mem_Z (g : Perm (Block F)) : g ∈ Z F ↔ ∃ c, shear 2 (· 3) c * shear 1 (fun x => x 3 ^ 2) c = g :=
  mem_after_Tv fun c => by compute_words

/-- The fixed product bends the linear step `x₃ += c x₄` into `D`. -/
theorem D_eq_after : D F = after (gate F 0) (root F 3 0) :=
  Subgroup.ext fun _ => (mem_after_Tv fun c => by compute_words).symm

theorem Z_normalizes_A : Z F ≤ normalizer (A F) := fun g hg => by
  obtain ⟨c, rfl⟩ := (mem_Z g).1 hg
  have linear : root F 2 3 ≤ normalizer (A F) := root_normalizes_adding 2 3
  exact mul_mem (linear (shear_mem c)) (Tv_normalizes_adding (shear_mem c))

/-- Squaring is linear over the bits, so `Z` sends keys to keys. -/
theorem Z_normalizes_translations : Z F ≤ normalizer (translations (Block F)) := fun g hg => by
  obtain ⟨c, rfl⟩ := (mem_Z g).1 hg
  exact mul_mem (Tv_normalizes_translations (fun _ _ => rfl) (shear_mem c))
    (Tv_normalizes_translations (fun _ _ => CharTwo.add_sq _ _) (shear_mem c))

end

variable [Fintype F] {X Y : Subgroup (Perm (Block F))}

variable (F) in
/-- `1 / √q`, where a word has `q` values. -/
def e : ℝ := (√(Fintype.card F : ℝ))⁻¹

omit [Field F] in
theorem e_nonneg : 0 ≤ e F := by unfold e; positivity

/-- The cosine of the angle between `X` and `Y` is at most `1 / √q`. -/
abbrev SmallCosine (X Y : Subgroup (Perm (Block F))) : Prop := CosLE (X ⊔ Y) X Y (e F)

theorem cos_of_normalizes (h : Y ≤ normalizer X) : SmallCosine X Y := (CosLE.of_normalizes h).mono e_nonneg

theorem cos_same_target : SmallCosine (Tv i φ) (Tv i θ) := cos_of_normalizes commuting_same_target.normalizes

/-- **Lemma 9.3(a).** If the step `xⱼ += c θ` changes `φ` by `c ψ`, then it is a turn for the slide `xᵢ += a φ`. -/
theorem cos_slide_turn (ψ : Block F → F)
    (slope : ∀ a c, shear i φ a * shear j θ c = shear j θ c * shear i φ a * shear i ψ (c * a)) :
    SmallCosine (Tv i φ) (Tv j θ) :=
  have plane : Tv i φ ⊔ Tv i ψ ≤ ⨆ φ, Tv i φ := sup_le (le_iSup _ φ) (le_iSup _ ψ)
  ((spans_Tv slope).cosLE ((target_abelian i).mono plane plane) mem_Tv).swap

variable [CharP F 2]

/-- Two words added to each other (Lemma 8.9). -/
theorem cos_opposite (ne : i ≠ j) : SmallCosine (root F i j) (root F j i) := by
  have mem {i j : Fin 4} (ne : i ≠ j) (g : Perm (Block F)) :
      g ∈ root F i j ↔ ∃ c : F, ∀ x, g x = x + (c * x j) • (Pi.single i 1 : Block F) := by
    have formula (c : F) (x : Block F) : x + (c * x j) • (Pi.single i 1 : Block F) = shear i (· j) c x := by
      ext k
      by_cases hk : k = i <;> simp [shear_apply, hk, ne.symm]
    simp only [formula, mem_Tv, Equiv.ext_iff, eq_comm]
  exact cos_opposite_roots (u := Pi.single i 1) (v := Pi.single j 1) (φ := .proj i) (ψ := .proj j)
    (by simp) (by simp [ne]) (by simp [ne.symm]) (by simp) (mem ne) (mem ne.symm)

/-- Any two linear steps have a small cosine. -/
theorem cos_roots (hij : i ≠ j := by decide) (hkl : k ≠ l := by decide) : SmallCosine (root F i j) (root F k l) := by
  obtain rfl | hjk := eq_or_ne j k <;> obtain rfl | hil := eq_or_ne i l
  · exact cos_opposite hij
  · exact cos_slide_turn _ (root_slope hij hkl hil)
  · exact (cos_slide_turn _ (root_slope hkl hij hjk.symm)).swap
  · exact cos_of_normalizes (commuting_roots hil hjk).symm.normalizes

/-- Seen through the gate `σ₄`, these two steps add `x₃` and `x₄` to each other. -/
theorem cos_D_opposite : SmallCosine (D F) (root F 0 3) := by
  have unmoved : root F 0 3 = after (gate F 0) (root F 0 3) :=
    Subgroup.ext (commuting_same_target.normalizes (shear_mem 1))
  rw [D_eq_after, unmoved, SmallCosine, ← after_sup]
  exact (cos_opposite (by decide)).comap (MulAut.conj (gate F 0))

/-- `Z` turns both of the slides in `U₄`. -/
theorem cos_U_Z : SmallCosine (U F 0) (Z F) := by
  let turn (c : F) := shear 2 (· 3) c * shear 1 (fun x => x 3 ^ 2) c
  have first : Spans turn (root F 0 1) (root F 0 1 ⊔ Tv 0 fun x => x 3 ^ 2) :=
    spans_Tv fun a c => by unfold turn; compute_words
  have second : Spans turn (root F 0 2) (root F 0 2 ⊔ root F 0 3) := spans_Tv fun a c => by unfold turn; compute_words
  rw [U_eq]
  refine ((first.sup second).cosLE ((target_abelian 0).mono ?_ ?_) mem_Z).swap <;>
    simp only [root, sup_le_iff, le_iSup, and_self]

/-- `A` and `U₄` both add multiples of `x₂` and `x₃`, and they add `x₁` and `x₄` to each other. Split a vector by the
group `N` of the former steps. On the part that `N` fixes, only the latter two steps matter. On the other part,
`x₄ += c x₁` turns the slide `U₁` in the plane `N`. -/
theorem cos_U_A : SmallCosine (U F 0) (A F) := by
  let N := adding F {1, 0} {2, 3}
  let SL₂ := root F 0 1 ⊔ root F 1 0
  have normalizes : SL₂ ≤ normalizer N := sup_le (root_normalizes_adding 0 1) (root_normalizes_adding 1 0)
  have generated : A F ⊔ U F 0 ≤ N ⊔ SL₂ := le_of_forall_ge fun H => by simp +contextual [N, SL₂, adding_le_iff]
  obtain ⟨normalA, normalU⟩ := sup_le_iff.1 (generated.trans (sup_le Subgroup.le_normalizer normalizes))
  have spans : Spans (shear 0 (· 1)) (root F 1 2 ⊔ root F 1 3) N := by
    have from_x₂ : Spans (shear 0 (· 1)) (root F 1 2) (root F 1 2 ⊔ root F 0 2) := spans_Tv fun a c => by compute_words
    have from_x₃ : Spans (shear 0 (· 1)) (root F 1 3) (root F 1 3 ⊔ root F 0 3) := spans_Tv fun a c => by compute_words
    convert from_x₂.sup from_x₃ using 1
    exact eq_of_forall_ge_iff fun H => by simp [N, adding_le_iff]; grind
  refine cosLE_of_norm_avg_le e_nonneg fun ρ f hf zero => ?_
  have turns : root F 0 1 ≤ U F 0 := root_le_adding 0 1
  have fixed_part : ‖ρ.avg (A F) (ρ.avg N f)‖ ≤ e F * ‖ρ.avg N f‖ :=
    (ρ.norm_avg_anti (root_le_adding 1 0) _).trans <| (cos_opposite (by decide)).norm_avg_le ρ
      ((hf.avg normalU).mono turns)
      (by rw [← ρ.avg_comm normalizes, ← ρ.avg_sup normalizes, avg_eq_zero_of_le zero generated])
  have other_part : ‖ρ.avg (A F) (f - ρ.avg N f)‖ ≤ e F * ‖f - ρ.avg N f‖ :=
    (ρ.norm_avg_anti (sup_le (root_le_adding 1 2) (root_le_adding 1 3)) _).trans <|
      spans.norm_avg_le adding_abelian (fun c => hf.sub (hf.avg normalU) _ (turns (shear_mem c))) (ρ.avg_sub_avg N f)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg e_nonneg (norm_nonneg f)) ?_
  calc ‖ρ.avg (A F) f‖ ^ 2
    _ = ‖ρ.avg (A F) (ρ.avg N f)‖ ^ 2 + ‖ρ.avg (A F) (f - ρ.avg N f)‖ ^ 2 :=
      (ρ.isProjection N).sq_norm_map (ρ.avg_comm normalA) f
    _ ≤ (e F * ‖ρ.avg N f‖) ^ 2 + (e F * ‖f - ρ.avg N f‖) ^ 2 := by gcongr
    _ = (e F * ‖f‖) ^ 2 := by simp only [mul_pow, (ρ.isProjection N).sq_norm_sub]; ring

end OptimalRounds.FourWords
