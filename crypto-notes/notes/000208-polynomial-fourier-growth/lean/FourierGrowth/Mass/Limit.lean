import FourierGrowth.Mass.Norm
import FourierGrowth.Modules.Points
/-!
# The limit of the method (Remark 5.4)

A single point in one variable has mass at most 1 and norm (1 + ρ)/2. So its mass is less than 2c times its norm for
every ρ > 1/c - 1, a number of order ϑ². Since our use of Lemma 5.2 asks for 3dϑ < π, this argument proves Theorem 1.1
only for ρ of order 1/d².
-/
noncomputable section
namespace FourierGrowth
open CategoryTheory Real Set Arrows GradedModule
open 𝒟 (Res)

variable {σ : Parameters} (𝒮 : StabilityConditions σ) {n : ℕ} {b φ : ℝ} {E : 𝒟 σ.K (n + 1)}

theorem Res_atMost (h : (𝒮.P (n + 1)).cuts.atMost b E) : (𝒮.P n).cuts.atMost (b + σ.ϑ / 2) (Res.obj E) :=
  (𝒮.P _).map_within Res h fun _ mem _ piece => (𝒮.P n).within_mono ((𝒮.compatible n).Res piece)
    fun _ h => mem_Iic.2 (by linarith [h.2, mem_Iic.1 mem])

theorem Res_above (h : (𝒮.P (n + 1)).cuts.above b E) : (𝒮.P n).cuts.above (b - σ.ϑ / 2) (Res.obj E) :=
  (𝒮.P _).map_within Res h fun _ mem _ piece => (𝒮.P n).within_mono ((𝒮.compatible n).Res piece)
    fun _ h => mem_Ioi.2 (by linarith [h.1, mem_Ioi.1 mem])

/-! ## An object that is a single piece, of phase φ, once its variable is forgotten -/

section
variable (piece : (𝒮.P n).semistable φ (Res.obj E))
include piece

/-- Its phases are above φ - ϑ, since a lower part would still be low without the variable. -/
theorem above_of_Res_semistable : (𝒮.P (n + 1)).cuts.above (φ - σ.ϑ) E := by
  obtain ⟨X, Y, t, hX, hY⟩ := ((𝒮.P (n + 1)).cuts.cut (φ - σ.ϑ)).truncate E
  have high : (𝒮.P n).cuts.above (φ - σ.ϑ + σ.ϑ / 2) (Res.obj E) :=
    (𝒮.P n).mem_within piece (mem_Ioi.2 (by linarith [σ.pos]))
  have zero := ((𝒮.P n).cuts.cut _).isZero
    ((𝒮.P n).cuts.cone_above (t.map Res) (Res_above 𝒮 hX) high (by linarith [σ.pos, σ.small])) (Res_atMost 𝒮 hY)
  exact ExtClosed.congr _ (t.isoLeft ((newVariable σ n).isZero_of_Res zero)) hX

/-- In the same way they are at most φ + ϑ. Then they are at most φ, since a part above φ would point to the left of φ,
and without the variable it cannot. -/
theorem atMost_of_Res_semistable : (𝒮.P (n + 1)).cuts.atMost φ E := by
  have pos := σ.pos
  have small := σ.small
  have low : (𝒮.P n).cuts.atMost φ (Res.obj E) := (𝒮.P n).mem_within piece (le_refl φ)
  have rough : (𝒮.P (n + 1)).cuts.atMost (φ + σ.ϑ) E := by
    obtain ⟨X, Y, t, hX, hY⟩ := ((𝒮.P (n + 1)).cuts.cut (φ + σ.ϑ)).truncate E
    have zero := ((𝒮.P n).cuts.cut φ).isZero ((𝒮.P n).cuts.above_mono (Res_above 𝒮 hX) (by linarith))
      ((𝒮.P n).cuts.cocone_atMost (t.map Res) low (Res_atMost 𝒮 hY) (by linarith))
    exact ExtClosed.congr _ (t.isoRight ((newVariable σ n).isZero_of_Res zero)).symm hY
  obtain ⟨X, Y, t, hX, hY⟩ := (𝒮.P (n + 1)).cuts.truncate_atMost rough (a := φ) (by linarith)
  have right : across φ (Z X) ≤ 0 := (newVariable σ n).Z_Res X ▸ (𝒮.P n).across_nonpos ⟨Res_above 𝒮 hX.above,
    (𝒮.P n).cuts.cocone_atMost (t.map Res) low (Res_atMost 𝒮 hY) (by linarith)⟩ (by linarith)
  exact ExtClosed.congr _ (t.isoRight ((𝒮.P _).isZero_of_across hX (by linarith) right)).symm hY

/-- Its arrow points along an edge of this range of phases, so its path is straight. -/
theorem mass_le_of_Res_semistable : (𝒮.P (n + 1)).mass E ≤ ‖Z E‖ := by
  have phases := (𝒮.P _).within_Icc ((𝒮.P _).within_mono (above_of_Res_semistable 𝒮 piece) Ioi_subset_Ici_self)
    (atMost_of_Res_semistable 𝒮 piece)
  refine ((𝒮.P (n + 1)).mass_le_sides (ξ := 0) (by linarith [σ.pos]) (by linarith [σ.pos, σ.small]) phases
    ?_).trans_eq (zero_add _)
  rw [zero_smul, zero_add, ← (newVariable σ n).Z_Res]
  exact (𝒮.P n).charge_eq piece

end

/-- **Remark 5.4.** Proposition 5.3 fails for every ρ > 1/c - 1. -/
theorem exists_mass_lt_norm {ρ : ℝ} (large : 1 / σ.c - 1 < ρ) :
    ∃ E : 𝒟 σ.K 1, (𝒮.P 1).mass E < 2 * σ.c * noisyNorm ρ (r E) := by
  let x : Fin 1 → Bool := Fin.cons false Fin.elim0
  let E := 𝒟.of (isFinite_point σ.K x)
  have iso : Res.obj E ≅ .of (isFinite_line (a := 0)) := (𝒟.liftOf _ _).trans (𝒟.ofIso _ _ (resPoint σ.K x))
  have mass := mass_le_of_Res_semistable 𝒮 (ExtClosed.congr _ iso.symm 𝒮.point)
  rw [((newVariable σ 0).Z_Res E).symm.trans ((Z_additive.congr iso).trans Z_line), norm_arrow] at mass
  have norm : noisyNorm ρ (r E) = (1 + ρ) / 2 := by
    rw [r_point, noisyNorm_succ, noisyNorm_zero_vars _ Fin.elim0, noisyNorm_zero_vars _ Fin.elim0]
    simp [x, add_div]
  rw [sub_lt_iff_lt_add, div_lt_iff₀ σ.c_pos] at large
  exact ⟨E, mass.trans_lt (by rw [norm]; linarith)⟩

end FourierGrowth
