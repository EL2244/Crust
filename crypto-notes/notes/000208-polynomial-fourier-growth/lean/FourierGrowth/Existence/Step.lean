import FourierGrowth.Existence.Induced
/-!
# The inductive step of the existence theorem (Section 4.7)

The new stability condition is obtained by correcting the provisional cuts. From the construction we know only that
phases move by at most `ϑ` when the variable is forgotten or added. The induction of Section 5 has no slack, and needs
exactly ϑ/2. That follows because `Ind` turns every arrow by exactly ϑ/2.
-/
namespace FourierGrowth.NewVariable
open CategoryTheory Limits Real Set Arrows

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [IsTriangulated D] {ϑ : ℝ} [Arrows C ϑ] [Arrows D ϑ]
variable (V : NewVariable ϑ C D) (P : Stability (Z : C → ℂ)) (P' : Stability (Z : D → ℂ))

/-- **Theorem 4.3 (b)–(d).** How the stability conditions with and without the new variable fit together. -/
structure Compatible : Prop where
  /-- (b) Negating the variable does not change the phase. -/
  negate : ∀ {φ E}, P'.semistable φ E → P'.semistable φ (V.negate.obj E)
  /-- (c) When the variable is forgotten, a piece breaks into pieces whose phases are within ϑ/2 of its own. -/
  Res : ∀ {φ E}, P'.semistable φ E → P.within (Icc (φ - ϑ / 2) (φ + ϑ / 2)) (V.Res.obj E)
  /-- (d) A piece stays a single piece when it is given a free variable. -/
  Ind : ∀ {φ X}, P.semistable φ X → P'.semistable (φ - ϑ / 2) (V.Ind.obj X)

/-- What the construction gives directly: the symmetries, and the weak bounds (4.8). -/
structure RoughlyCompatible : Prop where
  twists : P'.Twist
  negate : ∀ {φ E}, P'.semistable φ E → P'.semistable φ (V.negate.obj E)
  Ind_atMost : ∀ {b X}, P.cuts.atMost b X → P'.cuts.atMost b (V.Ind.obj X)
  Ind_above : ∀ {b X}, P.cuts.above b X → P'.cuts.above (b - ϑ) (V.Ind.obj X)
  Res_atMost : ∀ {b E}, P'.cuts.atMost b E → P.cuts.atMost (b + ϑ) (V.Res.obj E)
  Res_above : ∀ {b E}, P'.cuts.above b E → P.cuts.above (b - ϑ) (V.Res.obj E)

variable {P P'}

/-- **Sections 4.4 to 4.6.** Induce provisional cuts, correct them, and take the slicing of the corrected cuts. -/
theorem exists_roughlyCompatible (angle : ϑ ∈ Ioo 0 (π / 5)) (twists : P.Twist) : ∃ P', V.RoughlyCompatible P P' := by
  let Q := V.induced twists angle
  exact ⟨Q.corrected.stability, {
    twists k := Q.corrected.turn_semistable <|
      Q.corrected_turns ⟨.of_isTriangulated _, V.induced_twist twists angle k, Z_twist k⟩
    negate {φ _} hE := add_zero φ ▸ Q.corrected.turn_semistable
      (Q.corrected_turns ⟨.of_isTriangulated _, V.induced_negate twists angle, by simp [V.Z_negate, arrow]⟩) hE
    Ind_atMost hX := Q.corrected.stability_atMost.2 (Q.low_of_atMost (V.Ind_low twists angle hX))
    Ind_above hX := Q.corrected.stability_above.2 (Q.high_of_above (V.Ind_high (by rwa [sub_add_cancel])))
    Res_atMost hE := Q.atMost_of_low (Q.corrected.stability_atMost.1 hE)
    Res_above hE := V.Res_high twists angle (Q.above_of_high (Q.corrected.stability_above.1 hE)) }⟩

namespace RoughlyCompatible
variable {V} (rough : V.RoughlyCompatible P P') (angle : ϑ ∈ Ioo 0 (π / 5)) {b φ : ℝ} {X : C} {E : D}

include angle in
private theorem two_cos_pos : 0 < 2 * cos (ϑ / 2) :=
  mul_pos two_pos (cos_pos_of_mem_Ioo ⟨by linarith [angle.1, pi_pos], by linarith [angle.2, pi_pos]⟩)

include rough angle

/-- **Lemma 4.10, Step 1.** If Res E had a part `X` above b + ϑ/2, then the arrow of Ind X would point above `b`. But
Ind X is a part of Ind Res E, whose phases are at most `b`. -/
theorem Res_upper (hE : P'.cuts.atMost b E) : P.cuts.atMost (b + ϑ / 2) (V.Res.obj E) := by
  obtain ⟨X, Y, t, hX, hY⟩ := P.cuts.truncate_atMost (rough.Res_atMost hE) (a := b + ϑ / 2) (by linarith [angle.1])
  have negated : P'.cuts.atMost b (V.negate.obj E) :=
    P'.map_within V.negate hE fun _ mem _ piece => P'.mem_within (rough.negate piece) mem
  have whole : P'.cuts.atMost b (V.Ind.obj (V.Res.obj E)) :=
    ExtClosed.extension _ (V.triangle_Ind_Res E) (rough.twists.atMost negated angle.1.le) hE
  have part : P'.cuts.Between (b + ϑ / 2 - ϑ) b (V.Ind.obj X) := ⟨rough.Ind_above hX.above,
    P'.cuts.cocone_atMost (t.map V.Ind) whole (rough.Ind_atMost hY) (by linarith [angle.2, pi_pos])⟩
  have below : across b (Z (V.Ind.obj X)) ≤ 0 := P'.across_nonpos part (by linarith [angle.2, pi_pos])
  rw [V.across_Ind] at below
  have zero : IsZero X := P.isZero_of_across hX (by linarith [angle.2, pi_pos]) <|
    not_lt.1 fun above => below.not_gt (mul_pos (two_cos_pos angle) above)
  exact ExtClosed.congr _ (t.isoRight zero).symm hY

/-- **Lemma 4.10, Step 2.** By the adjunction, Ind X has no phase below φ - ϑ/2. Its arrow points exactly there, so it
has no higher phase either. -/
theorem Ind_semistable (hX : P.semistable φ X) : P'.semistable (φ - ϑ / 2) (V.Ind.obj X) := by
  have above (b) (lt : b < φ - ϑ / 2) : P'.cuts.above b (V.Ind.obj X) :=
    (P'.cuts.cut b).high_of_orthogonal fun E hE => V.orthogonal_Ind <|
      (P.cuts.cut _).orthogonal (P.mem_within hX (show b + ϑ / 2 < φ by linarith)) (rough.Res_upper angle hE)
  obtain ⟨A, B, t, hA, hB⟩ := P'.cuts.truncate_atMost (rough.Ind_atMost (P.mem_within hX (le_refl φ)))
    (a := φ - ϑ / 2) (by linarith [angle.1])
  have piece : P'.semistable (φ - ϑ / 2) B := P'.semistable_of_cuts
    (fun b lt => (P'.cuts.cut b).cone_high t (P'.cuts.above_mono hA.above lt.le) (above b lt)) hB
  have arrows := V.across_Ind (φ - ϑ / 2) X
  rw [Z_additive t, map_add, sub_add_cancel, P.across_semistable hX, P'.across_semistable piece] at arrows
  have zero : IsZero A := P'.isZero_of_across hA (by linarith [angle.2, pi_pos]) (by linarith)
  exact ExtClosed.congr _ (t.isoRight zero).symm piece

/-- **Lemma 4.10, Step 3.** If Res E had a part `Y` below φ - ϑ/2, then Ind Y would be a part of Ind Res E below
φ - ϑ. But Ind Res E consists of two pieces, of the phases `φ` and φ - ϑ. -/
theorem Res_lower (hE : P'.semistable φ E) : P.within (Ici (φ - ϑ / 2)) (V.Res.obj E) := by
  obtain ⟨pos, small⟩ := id angle
  obtain ⟨X, Y, t, hX, hY⟩ := (P.cutBelow (φ - ϑ / 2)).truncate (V.Res.obj E)
  have whole : P'.within (Ici (φ - ϑ)) (V.Ind.obj (V.Res.obj E)) := ExtClosed.extension _ (V.triangle_Ind_Res E)
    (P'.mem_within (rough.twists (-1) (rough.negate hE)) (mem_Ici.2 (by push_cast; linarith)))
    (P'.mem_within hE (sub_le_self φ pos.le))
  have high : P'.within (Ici (φ - ϑ)) (V.Ind.obj X) := P.map_within V.Ind hX fun _ mem _ piece =>
    P'.mem_within (rough.Ind_semistable angle piece) (mem_Ici.2 (by linarith [mem_Ici.1 mem]))
  have low : P'.within (Iio (φ - ϑ)) (V.Ind.obj Y) := P.map_within V.Ind hY fun _ mem _ piece =>
    P'.mem_within (rough.Ind_semistable angle piece) (mem_Iio.2 (by linarith [mem_Iio.1 mem]))
  have Ind_zero := (P'.cutBelow _).isZero ((P'.cutBelow _).cone_high (t.map V.Ind) high whole) low
  -- So Z(Y) = 0, and the phases of `Y` are too close together for its arrows to cancel.
  have arrows := V.across_Ind (φ - ϑ - ϑ - ϑ / 2) Y
  rw [Z_additive.eq_zero Ind_zero, map_zero, sub_add_cancel] at arrows
  have close : P.cuts.Between (φ - ϑ - ϑ) (φ - ϑ / 2) Y :=
    ⟨(P.cuts.cut _).cone_high t (P.within_mono hX fun _ mem => mem_Ioi.2 (by linarith [mem_Ici.1 mem]))
      (rough.Res_above (P'.mem_within hE (sub_lt_self φ pos))), P.within_mono hY Iio_subset_Iic_self⟩
  have zero : IsZero Y := P.isZero_of_across close (by linarith) <|
    ((mul_eq_zero.1 arrows.symm).resolve_left (two_cos_pos angle).ne').le
  exact ExtClosed.congr _ (t.isoLeft zero) hX

/-- **Lemma 4.10.** -/
theorem compatible : V.Compatible P P' where
  negate := rough.negate
  Res hE := P.within_Icc (rough.Res_lower angle hE) (rough.Res_upper angle (P'.mem_within hE (mem_Iic.2 le_rfl)))
  Ind := rough.Ind_semistable angle

end RoughlyCompatible

/-- **The inductive step of Theorem 4.3.** A reasonable stability condition with (Twist) extends to one more
variable. -/
theorem exists_stability (angle : ϑ ∈ Ioo 0 (π / 5)) (twists : P.Twist) :
    ∃ P' : Stability (Z : D → ℂ), P'.Twist ∧ V.Compatible P P' := by
  obtain ⟨P', rough⟩ := V.exists_roughlyCompatible angle twists
  exact ⟨P', rough.twists, rough.compatible angle⟩

end FourierGrowth.NewVariable
