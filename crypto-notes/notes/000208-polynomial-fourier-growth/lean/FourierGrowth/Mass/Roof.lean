import FourierGrowth.Existence.Step
/-!
# A step that loses nothing (Section 2.4; Steps 2 and 3 of Proposition 5.3)

When a variable is forgotten, a piece of mass `m` becomes a path under a roof that slopes at the angle ϑ/2 (Figure 2).
Cut off the roof at the height that the path reaches, and let `w` be the width of the cut. The piece then behaves as if
the variable were free in a portion m - w of its mass, and fixed in the rest.
-/
namespace FourierGrowth
open CategoryTheory Limits Real Set Arrows

/-- The coordinates of Figure 2. A path from 0 to a horizontal arrow of length `m` passes through the point `z`. The
roof that is cut off at `z` has two slopes of length ζ, and a flat top of length ξ + η. -/
theorem exists_roof {φ β m : ℝ} {z z' : ℂ} (slope : sin β ≠ 0) (total : z + z' = m • arrow φ) :
    ∃ ξ η ζ : ℝ, z = ξ • arrow φ + ζ • arrow (φ + β) ∧ z' = ζ • arrow (φ - β) + η • arrow φ ∧
      m = ξ + η + 2 * cos β * ζ := by
  obtain ⟨ζ, height⟩ : ∃ ζ, ζ * sin β = across φ z := ⟨_, div_mul_cancel₀ _ slope⟩
  have rising : z = (along φ z - ζ * cos β) • arrow φ + ζ • arrow (φ + β) := by
    rw [across_apply] at height
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, arrow_re,
      arrow_im, smul_eq_mul, along_apply, cos_add, sin_add]
    · linear_combination sin φ * height - z.re * sin_sq_add_cos_sq φ
    · linear_combination -cos φ * height - z.im * sin_sq_add_cos_sq φ
  generalize along φ z - ζ * cos β = ξ at rising
  refine ⟨ξ, m - ξ - 2 * cos β * ζ, ζ, rising, ?_, by ring⟩
  rw [eq_sub_of_add_eq' total, rising]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, arrow_re, arrow_im, smul_eq_mul, cos_add, sin_add, cos_sub, sin_sub] <;> ring

/-- Subtracting the rising part, and a copy of it that is turned by ϑ, cancels both slopes. -/
theorem slopes_cancel (φ ϑ ξ η ζ : ℝ) :
    ζ • arrow (φ - ϑ / 2) + η • arrow φ - arrow (-ϑ) * (ξ • arrow φ + ζ • arrow (φ + ϑ / 2)) =
      η • arrow φ + ξ • arrow (φ + π - ϑ) := by
  rw [show φ - ϑ / 2 = -ϑ + (φ + ϑ / 2) by ring, show φ + π - ϑ = π + (-ϑ + φ) by ring, arrow_add (-ϑ), arrow_add π,
    arrow_add (-ϑ), arrow_pi]
  simp only [Complex.real_smul]
  ring

variable {C D : Type*}
  [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated C] [IsTriangulated D] {ϑ φ : ℝ} [Arrows C ϑ] [Arrows D ϑ]
variable {V : NewVariable ϑ C D} {P : Stability (Z : C → ℂ)} {P' : Stability (Z : D → ℂ)} {E : D}

/-- **Steps 2 and 3.** For a piece `E` there is a width `w` such that forgetting the variable saves (1 - c) w, as in
(5.2), and such that `E` has mass at most `w` after an object in which the variable is free has been subtracted. -/
theorem NewVariable.Compatible.exists_width (compatible : V.Compatible P P') (twists : P'.Twist) (pos : 0 < ϑ)
    (small : ϑ < π) (hE : P'.semistable φ E) :
    ∃ w, cos (ϑ / 2) * P.mass (V.Res.obj E) ≤ ‖Z E‖ - (1 - cos (ϑ / 2)) * w ∧
      ∃ X R, IsExtension (V.Ind.obj X) E R ∧ P'.mass R ≤ w := by
  -- The rising part `X` of the path, and the rest `Y`.
  obtain ⟨X, Y, t, above, below⟩ := (P.cutAbove φ).truncate (V.Res.obj E)
  have roof := compatible.Res hE
  have hX : P.within (Icc φ (φ + ϑ / 2)) X := P.within_Icc (P.within_mono above Ioi_subset_Ici_self)
    (P.cuts.cocone_atMost t (P.within_mono roof fun _ h => h.2) below (by linarith))
  have hY : P.within (Icc (φ - ϑ / 2) φ) Y := P.within_Icc ((P.cutBelow _).cone_high t
    (P.within_mono above (Ioi_subset_Ici (by linarith))) (P.within_mono roof fun _ h => h.1)) below
  have total : Z X + Z Y = Z E := by rw [← Z_additive t, V.Z_Res]
  obtain ⟨ξ, η, ζ, rising, falling, length⟩ := exists_roof (β := ϑ / 2)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' (total.trans (P'.charge_eq hE))
  refine ⟨η + ξ, ?_, ?_⟩
  · -- Step 2: the path is no longer than what remains of the roof.
    have short : P.mass (V.Res.obj E) ≤ ξ + ζ + (ζ + η) := (P.mass_extension t).trans <| add_le_add
      (P.mass_le_sides (by linarith) (by linarith) hX rising) (P.mass_le_sides (by linarith) (by linarith) hY falling)
    have := mul_le_mul_of_nonneg_left short (cos_pos_of_mem_Ioo (x := ϑ / 2) ⟨by linarith, by linarith⟩).le
    linarith
  -- Step 3: the remainder has its phases in [φ, φ + π - ϑ], and its arrow has the coordinates η and ξ there.
  obtain ⟨R, subtract, -, other⟩ := V.subtract t
  have lower : P'.within (Ici φ) R := ExtClosed.extension _ subtract.rotate (P'.mem_within hE (le_refl φ)) <|
    P'.shift_within (I := Ici (φ - ϑ / 2))
      (P.map_within V.Ind hX fun _ h _ piece => P'.mem_within (compatible.Ind piece) (sub_le_sub_right h.1 _))
      fun _ h => mem_Ici.2 (by linarith [mem_Ici.1 h])
  have upper : P'.within (Iic (φ + π - ϑ)) R := ExtClosed.extension _ other
    (P.map_within V.Ind hY fun _ h _ piece => P'.mem_within (compatible.Ind piece) (mem_Iic.2 (by linarith [h.2])))
    (P'.mem_within (P'.shift_mem (twists (-1) (compatible.negate hE))) (mem_Iic.2 (by push_cast; linarith)))
  refine ⟨X, R, subtract, P'.mass_le_sides (by linarith) (by linarith) (P'.within_Icc lower upper) ?_⟩
  rw [← slopes_cancel φ ϑ ξ η ζ, ← rising, ← falling]
  linear_combination -total - Z_additive subtract - V.Z_Ind X

end FourierGrowth
