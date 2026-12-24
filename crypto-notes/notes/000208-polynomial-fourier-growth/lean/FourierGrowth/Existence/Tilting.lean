import FourierGrowth.Existence.ExactCuts
/-!
# Tilting: correcting cuts that have an error (Section 4.5)

We are given provisional cuts, and an object just above the cut at `φ` may have an arrow that points below `φ`, by up
to `ϑ`. Each of these doubtful objects is split into a part that stays above the cut and a part that moves below it,
according to where the arrows of its quotients and subobjects point. The corrected cuts have no error.
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Limits Real Set

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Cuts that agree with the arrows up to the error `ϑ`, as in (4.4). -/
structure RoughCuts (Z : C → ℂ) (ϑ : ℝ) extends Cuts C where
  additive : IsAdditive Z
  ϑ_pos : 0 < ϑ
  ϑ_small : ϑ < π / 5
  μ : ℝ
  μ_pos : 0 < μ
  inSector : ∀ {a b E}, toCuts.Between a b E → ¬ IsZero E → InSector μ (Ioc (a - ϑ) b) (Z E)

namespace RoughCuts
variable {Z : C → ℂ} {ϑ : ℝ} (Q : RoughCuts Z ϑ) {φ φ' α b : ℝ} {E G G' X Y : C}

/-! ## The corrected cut (Definition 4.6) -/

/-- The class 𝒲_φ of the objects just above the provisional cut. -/
abbrev Doubtful (φ : ℝ) (G : C) : Prop := Q.Between φ (φ + ϑ) G

/-- The class 𝒯_φ: the arrows of all non-zero strict quotients point above `φ`. -/
structure StaysAbove (φ : ℝ) (G : C) : Prop where
  doubtful : Q.Doubtful φ G
  quotient : ∀ {X Y}, IsExtension X G Y → Q.Doubtful φ X → Q.Doubtful φ Y → ¬ IsZero Y → 0 < across φ (Z Y)

/-- The class ℱ_φ: the arrow of no strict subobject points above `φ`. -/
structure MovesBelow (φ : ℝ) (G : C) : Prop where
  doubtful : Q.Doubtful φ G
  subobject : ∀ {X Y}, IsExtension X G Y → Q.Doubtful φ X → Q.Doubtful φ Y → across φ (Z X) ≤ 0

/-- The class 𝒰_φ of the objects above the corrected cut. -/
abbrev high (φ : ℝ) : ObjectProperty C := extClosure fun E => Q.above (φ + ϑ) E ∨ Q.StaysAbove φ E

/-- The class 𝒱_φ of the objects below the corrected cut. -/
abbrev low (φ : ℝ) : ObjectProperty C := extClosure fun E => Q.MovesBelow φ E ∨ Q.atMost φ E

open ZeroObject in
theorem doubtful_zero : Q.Doubtful φ 0 := ExtClosed.zero (Q.Between _ _) (isZero_zero C)

include Q in
theorem le_add_ϑ (φ : ℝ) : φ ≤ φ + ϑ := le_add_of_nonneg_right Q.ϑ_pos.le

/-! The corrected cut at `φ` lies between the provisional cuts at `φ` and at `φ + ϑ`. This is (4.6). -/

theorem high_of_above (hE : Q.above (φ + ϑ) E) : Q.high φ E := .basic (.inl hE)

theorem above_of_high (hE : Q.high φ E) : Q.above φ E :=
  extClosure_le _ (fun _ h => h.elim (Q.above_mono · (Q.le_add_ϑ φ)) (·.doubtful.above)) hE

theorem low_of_atMost (hE : Q.atMost φ E) : Q.low φ E := .basic (.inr hE)

theorem atMost_of_low (hE : Q.low φ E) : Q.atMost (φ + ϑ) E :=
  extClosure_le _ (fun _ h => h.elim (·.doubtful.atMost) (Q.atMost_mono · (Q.le_add_ϑ φ))) hE

include Q in
theorem across_additive (φ : ℝ) : IsAdditive fun E => across φ (Z E) := fun _ _ _ t => by
  simp only [Q.additive t, map_add]

/-! ## Symmetries, as in (4.7) -/

/-- A symmetry that turns the provisional cuts and the arrows alike. It turns the corrected cuts too. -/
structure RotatedBy (σ : C ⥤ C) (α : ℝ) : Prop where
  symmetry : IsSymmetry σ
  turns : Q.TurnedBy σ α
  arrows : ∀ E, Z (σ.obj E) = arrow α * Z E

theorem rotatedBy_shift : Q.RotatedBy (shiftFunctor C (1 : ℤ)) π :=
  ⟨isSymmetry_shift, Q.shift_turns, fun E => by rw [Q.additive.map_shift, arrow_pi, neg_one_mul]⟩

namespace RotatedBy
variable {Q} {σ : C ⥤ C} (h : Q.RotatedBy σ α)
include h

theorem doubtful : Q.Doubtful (φ + α) (σ.obj G) ↔ Q.Doubtful φ G := by
  rw [Doubtful, add_right_comm]
  exact ⟨fun hG => ⟨h.turns.above.1 hG.above, h.turns.atMost.1 hG.atMost⟩,
    fun hG => ⟨h.turns.above.2 hG.above, h.turns.atMost.2 hG.atMost⟩⟩

theorem across_eq (e : σ.obj G ≅ G') : across (φ + α) (Z G') = across φ (Z G) := by
  rw [← Q.additive.congr e, h.arrows, across_arrow_mul, add_sub_cancel_right]

/-- The strict subobjects and quotients of σ(G) come from those of `G`. -/
theorem exists_strict (t : IsExtension X (σ.obj G) Y) (hX : Q.Doubtful (φ + α) X) (hY : Q.Doubtful (φ + α) Y) :
    ∃ (X' Y' : C) (_ : σ.obj X' ≅ X) (_ : σ.obj Y' ≅ Y), IsExtension X' G Y' ∧ Q.Doubtful φ X' ∧ Q.Doubtful φ Y' := by
  obtain ⟨X', ⟨eX⟩⟩ := h.symmetry.surjective X
  obtain ⟨Y', ⟨eY⟩⟩ := h.symmetry.surjective Y
  exact ⟨X', Y', eX, eY, h.symmetry.isExtension.1 (t.congr eX.symm (.refl _) eY.symm),
    h.doubtful.1 (ExtClosed.congr (Q.Between _ _) eX.symm hX),
    h.doubtful.1 (ExtClosed.congr (Q.Between _ _) eY.symm hY)⟩

theorem high : Q.high φ E → Q.high (φ + α) (σ.obj E) := by
  refine h.symmetry.extClosure fun G => Or.imp (add_right_comm φ ϑ α ▸ h.turns.above.2) fun stays =>
    ⟨h.doubtful.2 stays.doubtful, fun t hX hY nonzero => ?_⟩
  obtain ⟨_, _, -, e, t, hX, hY⟩ := h.exists_strict t hX hY
  exact h.across_eq e ▸ stays.quotient t hX hY fun zero => nonzero ((h.symmetry.isZero zero).of_iso e.symm)

theorem low : Q.low φ E → Q.low (φ + α) (σ.obj E) := by
  refine h.symmetry.extClosure fun G =>
    Or.imp (fun moves => ⟨h.doubtful.2 moves.doubtful, fun t hX hY => ?_⟩) h.turns.atMost.2
  obtain ⟨_, _, e, -, t, hX, hY⟩ := h.exists_strict t hX hY
  exact h.across_eq e ▸ moves.subobject t hX hY

end RotatedBy

/-! ## It is a t-structure (Lemma 4.7) -/

variable [IsTriangulated C]

/-- **Step 1.** The image of a map from 𝒯_φ to ℱ_φ is a strict quotient of the source, and nearly a strict subobject
of the target. Its arrow cannot point to both sides of `φ`, so the image is zero. -/
theorem orthogonal_doubtful (stays : Q.StaysAbove φ G) (moves : Q.MovesBelow φ G') : G ⟂ G' := by
  intro f
  have narrow : φ + ϑ ≤ φ + π := by linarith [Q.ϑ_small, pi_pos]
  have inHeart {G} (hG : Q.Doubtful φ G) : Q.InHeart φ G := ⟨hG.above, Q.atMost_mono hG.atMost narrow⟩
  obtain ⟨J, p, j, image⟩ := Q.exists_image (inHeart stays.doubtful) (inHeart moves.doubtful) f
  obtain ⟨N, _, tN, hN⟩ := image.kernel
  obtain ⟨W, _, tW, hW⟩ := image.cokernel
  have hJ : Q.Doubtful φ J := ⟨image.inHeart.above, image.atMost moves.doubtful.atMost (Q.le_add_ϑ φ)⟩
  -- Adding the high part `W'` of the cokernel turns the image into a strict subobject `J'`.
  obtain ⟨W', W'', tW', hW', hW''⟩ := hW.truncate (Q.le_add_ϑ φ) narrow
  obtain ⟨J', tJ', tG'⟩ := tW.isExtension.regroup_left tW'
  have J'_below : across φ (Z J') ≤ 0 := moves.subobject tG'
    ⟨ExtClosed.extension _ tJ' hJ.above (Q.above_mono hW'.above (Q.le_add_ϑ φ)),
      (Q.cut _).cocone_low tG' moves.doubtful.atMost hW''.atMost⟩ hW''
  have W'_above : 0 ≤ across φ (Z W') := by
    by_cases zero : IsZero W'
    · exact ((Q.across_additive φ).eq_zero zero).ge
    · exact (Q.inSector hW' zero).across_nonneg fun _ h => ⟨by linarith [h.1], h.2⟩
  have zero : IsZero J := by
    by_contra nonzero
    have J_above := stays.quotient tN.isExtension
      ⟨hN.above, (Q.cut _).cocone_low tN.isExtension stays.doubtful.atMost hJ.atMost⟩ hJ nonzero
    rw [Q.additive tJ', map_add] at J'_below
    linarith
  rw [← image.factors, zero.eq_zero_of_src j, comp_zero]

omit [IsTriangulated C] in
/-- Induction on doubtful objects. By (4.5), proper strict subobjects and quotients advance less far. -/
theorem doubtful_induction {motive : ∀ G, Q.Doubtful φ G → Prop}
    (step : ∀ G hG, (∀ {X Y}, IsExtension X G Y → ∀ hX hY, (¬ IsZero Y → motive X hX) ∧ (¬ IsZero X → motive Y hY)) →
      motive G hG) (G : C) (hG : Q.Doubtful φ G) : motive G hG := by
  have narrow : ϑ < π / 2 := by linarith [Q.ϑ_small, pi_pos]
  have pos : 0 < Q.μ * cos ϑ := mul_pos Q.μ_pos (cos_pos_of_mem_Ioo ⟨by linarith [Q.ϑ_pos], narrow⟩)
  have advances {G} (hG : Q.Doubtful φ G) (nonzero : ¬ IsZero G) : Q.μ * cos ϑ ≤ along φ (Z G) :=
    (Q.inSector hG nonzero).le_along narrow.le Q.ϑ_pos.le Ioc_subset_Icc_self
  have nonneg {G} (hG : Q.Doubtful φ G) : 0 ≤ along φ (Z G) := by
    by_cases zero : IsZero G
    · simp [Q.additive.eq_zero zero]
    · exact pos.le.trans (advances hG zero)
  induction G using induction_on_size (fun G => along φ (Z G)) pos with | _ G ih
  refine step G hG fun {X Y} t hX hY => ?_
  have total : along φ (Z G) = along φ (Z X) + along φ (Z Y) := by rw [Q.additive t, map_add]
  exact ⟨fun nonzero => ih X (nonneg hX) (by linarith [advances hY nonzero]) hX,
    fun nonzero => ih Y (nonneg hY) (by linarith [advances hX nonzero]) hY⟩

/-- A strict subobject of a strict subobject is a strict subobject. -/
theorem subobject_trans {Y' : C} (t : IsExtension X G' Y) (t' : IsExtension G' G Y') (hY : Q.Doubtful φ Y)
    (hY' : Q.Doubtful φ Y') : ∃ V, IsExtension X G V ∧ Q.Doubtful φ V :=
  (t.regroup_right t').imp fun _ h => ⟨h.1, ExtClosed.extension (Q.Between _ _) h.2 hY hY'⟩

/-- If the arrow of a doubtful object points above `φ`, then a smallest strict subobject of this kind stays above. -/
theorem exists_staysAbove (hG : Q.Doubtful φ G) :
    0 < across φ (Z G) → ∃ X Y, IsExtension X G Y ∧ Q.StaysAbove φ X ∧ ¬ IsZero X ∧ Q.Doubtful φ Y := by
  induction G, hG using Q.doubtful_induction with | _ G hG ih
  intro points_above
  by_cases stays : ∀ X Y, IsExtension X G Y → Q.Doubtful φ X → Q.Doubtful φ Y → ¬ IsZero Y → 0 < across φ (Z Y)
  · exact ⟨G, _, .self_zero G, ⟨hG, stays _ _⟩, fun zero => points_above.ne' ((Q.across_additive φ).eq_zero zero),
      Q.doubtful_zero⟩
  simp only [not_forall, not_lt] at stays
  obtain ⟨G', G'', t, hG', hG'', nonzero, points_below⟩ := stays
  rw [Q.additive t, map_add] at points_above
  obtain ⟨X, Y, t', hX, X_nonzero, hY⟩ := (ih t hG' hG'').1 nonzero (by linarith)
  obtain ⟨V, tV, hV⟩ := Q.subobject_trans t' t hY hG''
  exact ⟨X, V, tV, hX, X_nonzero, hV⟩

/-- **Step 2.** Remove strict subobjects that stay above until the rest moves below. -/
theorem split_doubtful (hG : Q.Doubtful φ G) :
    ∃ X Y, IsExtension X G Y ∧ extClosure (Q.StaysAbove φ) X ∧ Q.MovesBelow φ Y := by
  induction G, hG using Q.doubtful_induction with | _ G hG ih
  by_cases moves : ∀ X Y, IsExtension X G Y → Q.Doubtful φ X → Q.Doubtful φ Y → across φ (Z X) ≤ 0
  · exact ⟨_, G, .zero_self G, .zero (isZero_zero C), hG, moves _ _⟩
  simp only [not_forall, not_le] at moves
  obtain ⟨G', G'', t, hG', hG'', points_above⟩ := moves
  obtain ⟨X, Y, t', hX, nonzero, hY⟩ := Q.exists_staysAbove hG' points_above
  obtain ⟨V, tV, hV⟩ := Q.subobject_trans t' t hY hG''
  obtain ⟨A, B, tAB, hA, hB⟩ := (ih tV hX.doubtful hV).2 nonzero
  obtain ⟨U, tU, tB⟩ := tV.regroup_left tAB
  exact ⟨U, B, tB, ExtClosed.extension _ tU (.basic hX) hA, hB⟩

/-- **Lemma 4.7 (a).** The corrected cut. An object is truncated by splitting its doubtful part (Step 3). -/
theorem tilt (φ : ℝ) : IsTStructure (Q.high φ) (Q.low φ) := by
  refine .mk (fun hE => Q.high_of_above ?_) (orthogonal_extClosure ?_) fun E => ?_
  · exact Q.above_mono (Q.shift_above (Q.above_of_high hE)) (by linarith [Q.ϑ_small, pi_pos])
  · rintro X Y (hX | stays) hY
    · exact (Q.cut _).orthogonal hX (Q.atMost_of_low (.basic hY))
    · exact hY.elim (Q.orthogonal_doubtful stays) ((Q.cut φ).orthogonal stays.doubtful.above)
  · obtain ⟨E₁, E', t₁, h₁, hE'⟩ := (Q.cut (φ + ϑ)).truncate E
    obtain ⟨G, E₄, t₄, hG, h₄⟩ := Q.truncate_atMost hE' (Q.le_add_ϑ φ)
    obtain ⟨E₂, E₃, tG, h₂, h₃⟩ := Q.split_doubtful hG
    obtain ⟨Y, t₂, tY⟩ := tG.regroup_right t₄
    obtain ⟨X, tX, t⟩ := t₁.regroup_left t₂
    exact ⟨X, Y, t,
      ExtClosed.extension _ tX (Q.high_of_above h₁) (extClosure_le _ (fun _ h => .basic (.inr h)) h₂),
      ExtClosed.extension _ tY (.basic (.inl h₃)) (Q.low_of_atMost h₄)⟩

/-- The two parts of a doubtful object are its truncations, so on either side of the cut only one part is present. -/
theorem doubtful_sides (hG : Q.Doubtful φ G) :
    (Q.high φ G → extClosure (Q.StaysAbove φ) G) ∧ (Q.low φ G → across φ (Z G) ≤ 0) := by
  obtain ⟨X, Y, t, hX, hY⟩ := Q.split_doubtful hG
  have X_high : Q.high φ X := extClosure_le _ (fun _ h => .basic (.inr h)) hX
  have Y_low : Q.low φ Y := .basic (.inl hY)
  refine ⟨fun high => ExtClosed.congr _ ((Q.tilt φ).isoOfHigh t X_high Y_low high) hX, fun low => ?_⟩
  rw [Q.additive.congr ((Q.tilt φ).isoOfLow t X_high Y_low low)]
  exact hY.subobject (.self_zero Y) hY.doubtful Q.doubtful_zero

/-- **Lemma 4.7 (b).** An object a little above the corrected cut has its arrow above the cut. -/
theorem across_pos (high : Q.high φ E) (near : Q.atMost (φ + 2 * ϑ) E) (nonzero : ¬ IsZero E) :
    0 < across φ (Z E) := by
  have additive := Q.across_additive φ
  have pointsAbove : ExtClosed fun E => IsZero E ∨ 0 < across φ (Z E) := by
    refine ⟨.inl, ?_⟩
    rintro X E Y t (hX | hX) (hY | hY)
    · exact .inl (t.isZero hX hY)
    · exact .inr (hY.trans_eq (additive.congr (t.isoRight hX).symm))
    · exact .inr (hX.trans_eq (additive.congr (t.isoLeft hY)))
    · exact .inr ((add_pos hX hY).trans_eq (additive t).symm)
  obtain ⟨X, G, t, hX, hG⟩ :=
    Cuts.Between.truncate ⟨Q.above_of_high high, near⟩ (Q.le_add_ϑ φ) (by linarith [Q.ϑ_pos])
  refine Or.resolve_left (pointsAbove.extension t ?_ ?_) nonzero
  · exact or_iff_not_imp_left.2 fun nonzero => (Q.inSector hX nonzero).across_pos fun _ h =>
      ⟨by linarith [h.1], by linarith [h.2, Q.ϑ_small, pi_pos]⟩
  · refine extClosure_le (fun E => IsZero E ∨ 0 < across φ (Z E)) (fun T stays => ?_) <|
      (Q.doubtful_sides hG).1 ((Q.tilt φ).cone_high t (Q.high_of_above hX.above) high)
    exact or_iff_not_imp_left.2 (stays.quotient (.zero_self T) Q.doubtful_zero stays.doubtful)

/-- **Lemma 4.7 (c).** An object a little below the corrected cut does not have its arrow above the cut. -/
theorem across_nonpos (low : Q.low φ E) (near : Q.above (φ - ϑ) E) : across φ (Z E) ≤ 0 := by
  obtain ⟨G, Y, t, hG, hY⟩ :=
    Cuts.Between.truncate ⟨near, Q.atMost_of_low low⟩ (sub_le_self φ Q.ϑ_pos.le) (Q.le_add_ϑ φ)
  rw [Q.additive t, map_add]
  refine add_nonpos ((Q.doubtful_sides hG).2 ((Q.tilt φ).cocone_low t low (Q.low_of_atMost hY.atMost))) ?_
  by_cases zero : IsZero Y
  · exact ((Q.across_additive φ).eq_zero zero).le
  · exact (Q.inSector hY zero).across_nonpos fun _ h => ⟨by linarith [h.1, Q.ϑ_small, pi_pos], h.2⟩

/-! ## The corrected cuts have no error (Lemma 4.8) -/

omit [IsTriangulated C] in
theorem least_length_pos : 0 < Q.μ * cos (2 * ϑ) :=
  mul_pos Q.μ_pos (cos_pos_of_mem_Ioo ⟨by linarith [Q.ϑ_pos, pi_pos], by linarith [Q.ϑ_small, pi_pos]⟩)

/-- **Lemma 4.8 (a).** An object between two nearby cuts has its arrow between them. -/
theorem direction (near : |φ' - φ| ≤ ϑ) (high : Q.high φ E) (low : Q.low φ' E) (nonzero : ¬ IsZero E) :
    ∃ ψ ∈ Ioc φ φ', ∃ r ≥ Q.μ * cos (2 * ϑ), Z E = r • arrow ψ := by
  obtain ⟨lower, upper⟩ := abs_le.1 near
  have small := Q.ϑ_small
  have hE : Q.Between φ (φ + 2 * ϑ) E := ⟨Q.above_of_high high, Q.atMost_mono (Q.atMost_of_low low) (by linarith)⟩
  have advances : Q.μ * cos (2 * ϑ) ≤ along φ (Z E) :=
    (Q.inSector hE nonzero).le_along (by linarith) (by linarith) fun _ h => ⟨by linarith [h.1], h.2⟩
  obtain ⟨ψ, mem, polar⟩ := exists_direction (Q.least_length_pos.le.trans advances)
    (Q.across_pos high hE.atMost nonzero) (Q.across_nonpos low (Q.above_mono hE.above (by linarith))) (by linarith)
  rw [polar, map_smul, along_arrow] at advances
  exact ⟨ψ, mem, _, advances.trans (mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _)), polar⟩

/-- **Lemma 4.8 (b).** The corrected cuts are in the right order. -/
theorem high_mono (hE : Q.high φ' E) (le : φ ≤ φ') : Q.high φ E := by
  obtain far | near := le_total (φ + ϑ) φ'
  · exact Q.high_of_above (Q.above_mono (Q.above_of_high hE) far)
  obtain ⟨X, Y, t, hX, hY⟩ := (Q.tilt φ).truncate E
  have Y_high : Q.high φ' Y := ExtClosed.extension _ t.rotate hE <| Q.high_of_above <|
    Q.above_mono (Q.shift_above (Q.above_of_high hX)) (by linarith [Q.ϑ_small, pi_pos])
  have zero : IsZero Y := by
    by_contra nonzero
    obtain ⟨ψ, mem, -⟩ := Q.direction (φ' := φ) (abs_le.2 ⟨by linarith, by linarith⟩) Y_high hY nonzero
    linarith [mem.1, mem.2]
  exact ExtClosed.congr _ (t.isoLeft zero) hX

/-- The corrected cuts. -/
def corrected : ExactCuts Z where
  above := Q.high
  atMost := Q.low
  cut := Q.tilt
  above_mono := Q.high_mono
  shift_above := Q.rotatedBy_shift.high
  shift_atMost := Q.rotatedBy_shift.low
  bounded E := by
    obtain ⟨a, b, above, atMost⟩ := Q.bounded E
    exact ⟨a - ϑ, b, Q.high_of_above (by rwa [sub_add_cancel]), Q.low_of_atMost atMost⟩
  additive := Q.additive
  μ := Q.μ * cos (2 * ϑ)
  μ_pos := Q.least_length_pos
  δ := ϑ
  δ_pos := Q.ϑ_pos
  δ_small := by linarith [Q.ϑ_small, pi_pos]
  direction {a b E} near hE nonzero := by
    have le : a ≤ b := not_lt.1 fun lt => nonzero ((Q.tilt b).isZero (Q.high_mono hE.above lt.le) hE.atMost)
    exact Q.direction (abs_le.2 ⟨by linarith, by linarith⟩) hE.above hE.atMost nonzero

theorem corrected_turns {σ : C ⥤ C} (h : Q.RotatedBy σ α) : Q.corrected.TurnedBy σ α := .of_maps h.symmetry h.high h.low

end RoughCuts

end FourierGrowth
