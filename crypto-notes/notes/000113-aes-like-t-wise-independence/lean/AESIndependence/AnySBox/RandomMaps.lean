import AESIndependence.AnySBox.Forms
import AESIndependence.Blocks.Flips
import AESIndependence.Word.Field
import Shared.Probability.Uniform

/-!
# Random linear maps of one word

Each use of Lemma 8.3 in Section 11 comes down to the probability that a random invertible map of one word satisfies
some linear equations. These are the five probabilities.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Equiv Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- An event with many disjoint translates is rare. -/
theorem pr_le_of_translates {Γ κ : Type} [Finite Γ] [Nonempty Γ] [Finite κ] [Nonempty κ] (e : κ → Γ ≃ Γ) {A : Γ → Prop}
    (disjoint : ∀ g k k', A (e k g) → A (e k' g) → k = k') : (unif Γ).pr A ≤ 1 / Nat.card κ :=
  calc (unif Γ).pr A = (unif κ).ex fun k => (unif Γ).pr fun g => A (e k g) :=
        (((unif κ).ex_congr fun k => pr_unif_equiv (e k) A).trans (Law.ex_const _ _)).symm
    _ = (unif Γ).ex fun g => (unif κ).pr fun k => A (e k g) := Law.ex_comm _ _ _
    _ ≤ _ := Law.ex_le_const _ fun g => by
      by_cases h : ∃ k, A (e k g)
      · exact h.elim fun k hk => (Law.pr_mono _ fun k' hk' => disjoint g k' k hk' hk).trans (mass_unif' k).le
      · rw [Law.pr_eq_zero _ (not_exists.1 h)]; positivity

/-! ## The three steps of Lemma 11.3 -/

/-- The invertible linear maps that fix each element of `Y`. -/
def fixing (Y : AddSubgroup F) : Subgroup (Perm F) := linearGroup F ⊓ fixingSubgroup (Perm F) (Y : Set F)

/-- Such a map sends a point outside `Y` to a uniform point outside `Y`. -/
theorem pr_fixing_le [Module (ZMod 2) F] {Y : AddSubgroup F} {z : F} (hz : z ∉ Y) {θ : F → F} (hθ : θ.Injective) :
    ((unif (fixing Y)).pr fun g => θ (g.1 z) ∈ Y) ≤ Nat.card Y / (Fintype.card F - Nat.card Y) := by
  classical
  have transitive (w : {w // w ∉ Y}) : ∃ τ : fixing Y, τ.1 z = w := by
    obtain ⟨α, αz, αw, αY⟩ : ∃ α : Character F, α z = 1 ∧ α w = 1 ∧ ∀ y ∈ Y, α y = 0 := by
      obtain ⟨α, αz, αY⟩ := exists_character ZModModule.add_self hz
      obtain ⟨β, βw, βY⟩ := exists_character ZModModule.add_self w.2
      rcases Binary.bit_cases (α w) with αw | αw
      · rcases Binary.bit_cases (β z) with βz | βz
        exacts [⟨α + β, by simp [αz, βz], by simp [αw, βw], fun y hy => by simp [αY y hy, βY y hy]⟩, ⟨β, βz, βw, βY⟩]
      · exact ⟨α, αz, αw, αY⟩
    obtain ⟨τ, linear, e⟩ := flips_linearGroup (u := w.1 - z) (φ := α.toZModLinearMap 2) (by simp [αz, αw])
    exact ⟨⟨τ, linear, fun y => by simp [e, αY y y.2]⟩, by simp [e, αz]⟩
  choose τ hτ using transitive
  have : Nonempty {w // w ∉ Y} := ⟨⟨z, hz⟩⟩
  have one (y : Y) : ((unif (fixing Y)).pr fun g => θ (g.1 z) = y) ≤ 1 / Nat.card {w // w ∉ Y} :=
    pr_le_of_translates (fun w => Equiv.mulRight (τ w)) fun g w w' h h' =>
      Subtype.ext (by rw [← hτ, ← hτ]; exact g.1.injective (hθ (h.trans h'.symm)))
  refine (Law.pr_mono _ fun g h => ⟨⟨_, h⟩, rfl⟩).trans ((Law.pr_exists_le_card_mul_const _ one).trans_eq ?_)
  rw [mul_one_div, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Nat.cast_sub (Fintype.card_subtype_le _)]

/-- A random multiple of a form rarely has a given restriction to `Y`. -/
theorem pr_restriction_le {β : Character F} {w : F} (hβ : β w ≠ 0) (Y : AddSubgroup F) (r : F → ZMod 2) :
    ((unif Fˣ).pr fun c => ∀ y ∈ Y, β (c * y) = r y) ≤ Fintype.card F / Nat.card Y / (Fintype.card F - 1) := by
  classical
  rw [pr_unif, ← Word.cast_card_units, ← card_image_of_injective _ Units.val_injective]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (Nat.cast_pos.2 Nat.card_pos)).2 ?_) (Nat.cast_nonneg _)
  refine card_restriction_le hβ Y r _ fun _ h => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 h
  exact (mem_filter.1 hc).2

/-- A random multiple of a word rarely lies in `Y`. -/
theorem pr_multiple_mem_le {z : F} (hz : z ≠ 0) (Y : AddSubgroup F) :
    ((unif Fˣ).pr fun c => c * z ∈ Y) ≤ (Nat.card Y - 1) / (Fintype.card F - 1) := by
  classical
  rw [pr_unif, ← Word.cast_card_units]
  refine div_le_div_of_nonneg_right (le_sub_iff_add_le.2 ?_) (Nat.cast_nonneg _)
  have fewer := Fintype.card_lt_of_injective_of_notMem (fun c : {c : Fˣ // c * z ∈ Y} => (⟨_, c.2⟩ : Y))
    (fun c d h => Subtype.ext (Units.ext (mul_right_cancel₀ hz (congrArg Subtype.val h)))) (b := 0)
    fun ⟨c, h⟩ => mul_ne_zero c.1.ne_zero hz (congrArg Subtype.val h)
  rw [Fintype.card_subtype, ← Nat.card_eq_fintype_card] at fewer
  exact_mod_cast fewer

/-! ## One equation over the field, for Lemma 11.2(a)

Of the `q / 2` maps that differ from a given one by the transvections of one family, at most one is a solution. -/

variable [Module (ZMod 2) F] {χ : Character (F → F)} {α : Character F} {y : F}

theorem pr_scale_after_le (h : χ (fun w => α w • y) ≠ 0) (r : F → ZMod 2) :
    ((unif (linearGroup F)).pr fun g => ∀ c, χ (fun w => c * g.1 w) = r c) ≤ 2 / Fintype.card F := by
  obtain ⟨β, hβ⟩ := exists_form χ α
  choose τ linear hτ using fun k : α.ker => flips_linearGroup (u := k.1) (φ := α.toZModLinearMap 2) k.2
  refine (pr_le_of_translates (fun k => Equiv.mulRight (⟨τ k, linear k⟩ : linearGroup F)) fun g k k' hk hk' => ?_).trans
    (one_div_card_ker_le α)
  have value (k : α.ker) (c : F) : χ (fun w => c * g.1 (τ k w)) = χ (fun w => c * g.1 w) + β (c * g.1 k) := by
    rw [← hβ, ← map_add]
    refine congrArg χ (funext fun w => ?_)
    rcases Binary.bit_cases (α w) with e | e <;> simp [hτ, e, mem_linearGroup.1 g.2, mul_add]
  refine Subtype.ext (g.1.injective (eq_of_forms (hβ y ▸ h) fun c => ?_))
  exact add_left_cancel (((value k c).symm.trans (hk c)).trans ((hk' c).symm.trans (value k' c)))

theorem pr_scale_before_le (h : χ (fun w => α w • y) ≠ 0) (r : F → ZMod 2) :
    ((unif (linearGroup F)).pr fun g => ∀ c, χ (fun w => g.1 (c * w)) = r c) ≤ 2 / Fintype.card F := by
  obtain ⟨z, hz⟩ := exists_vector χ (fun w => w) y
  rw [hz] at h
  have z0 : z ≠ 0 := by rintro rfl; exact h α.map_zero
  choose τ linear hτ using fun k : (α.comp (.mulLeft y)).ker =>
    flips_linearGroup (u := y) (φ := (α.comp (.mulRight k.1)).toZModLinearMap 2) k.2
  refine (pr_le_of_translates (fun k => Equiv.mulLeft (⟨τ k, linear k⟩ : linearGroup F)) fun g k k' hk hk' => ?_).trans
    (one_div_card_ker_le _)
  have value (k) (c : F) : χ (fun w => τ k (g.1 (c * w))) = χ (fun w => g.1 (c * w)) + α (g.1 (c * z) * k) :=
    (congrArg χ (funext fun w => hτ k _)).trans <| (χ.map_add _ _).trans <| congrArg _ <|
      hz (((α.comp (.mulRight k.1)).comp (.mk' g.1 g.2)).comp (.mulLeft c))
  refine Subtype.ext (eq_of_forms h (g.1.surjective.forall.2 fun c => ?_))
  rw [← div_mul_cancel₀ c z0]
  exact add_left_cancel (((value k _).symm.trans (hk _)).trans ((hk' _).symm.trans (value k' _)))

end AESIndependence.AnySBox
