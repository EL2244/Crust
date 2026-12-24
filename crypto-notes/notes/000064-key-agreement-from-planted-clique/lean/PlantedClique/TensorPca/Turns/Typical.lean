import PlantedClique.Gaussians.Isometries
import PlantedClique.Gaussians.Polar

/-!
# Bob's reply, when the noise is typical

Bob sends X = s d ξᵀ + G, where s = r′ / 3, and `F` is the polar factor of X. Lemma 14.8(d) is about the number ⟨d, Fξ⟩.
Here we show, with no probability, that on typical noise this number is about s √M and is a Lipschitz function of ξ and
G.

We divide both ξ and G by √M, and write `Z` for the transpose of G. So `ξ` and the columns of `Z` are nearly unit
vectors, and the reply becomes the tall matrix `s ξ dᵀ + Z`.
-/

noncomputable section

namespace PlantedClique.Pca.Alignment

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {s : ℝ} {d : J → ℝ} {ξ ξ' : I → ℝ} {Z Z' : Matrix I J ℝ}

/-- The transpose of Bob's reply, divided by √M. -/
def tallReply (s : ℝ) (d : J → ℝ) (ξ : I → ℝ) (Z : Matrix I J ℝ) : Matrix I J ℝ := s • vecMulVec ξ d + Z

/-- The component ⟨d, Fξ⟩, divided by √M. -/
def component (s : ℝ) (d : J → ℝ) (ξ : I → ℝ) (Z : Matrix I J ℝ) : ℝ := ξ ⬝ᵥ polar (tallReply s d ξ Z) *ᵥ d

/-- What the noise looks like, except with negligible probability. -/
@[mk_iff] structure Typical (s : ℝ) (d : J → ℝ) (ξ : I → ℝ) (Z : Matrix I J ℝ) : Prop where
  /-- The vector `ξ` is nearly a unit vector. -/
  length : |ξ ⬝ᵥ ξ - 1| ≤ 0.01
  /-- The columns of `Z` are nearly orthonormal. -/
  columns : NearlyOrthonormal 0.01 Z
  /-- They are nearly orthogonal to `ξ`. -/
  apart : l2Norm (Zᵀ *ᵥ unit ξ) ≤ 0.005
  /-- Without the signal, the component would be much smaller than `s`. -/
  chance : |ξ ⬝ᵥ polar Z *ᵥ d| ≤ s / 100

@[fun_prop] theorem measurable_component {Ω : Type} [MeasurableSpace Ω] {ξ : Ω → I → ℝ} {Z : Ω → Matrix I J ℝ}
    (hξ : Measurable ξ) (hZ : Measurable Z) : Measurable fun ω => component s d (ξ ω) (Z ω) := by
  unfold component tallReply; fun_prop

@[fun_prop] theorem measurable_typical {Ω : Type} [MeasurableSpace Ω] {ξ : Ω → I → ℝ} {Z : Ω → Matrix I J ℝ}
    (hξ : Measurable ξ) (hZ : Measurable Z) : Measurable fun ω => Typical s d (ξ ω) (Z ω) := by
  simp only [typical_iff]; fun_prop

/-- The component is the strength `s` times a factor near 1, plus what the signal changes in the whitening of the noise,
plus what would be there by chance. -/
theorem component_eq (hd : l2Norm d = 1) : component s d ξ Z
    = s * (ξ ⬝ᵥ ξ + ξ ⬝ᵥ ξ * d ⬝ᵥ (whitening (tallReply s d ξ Z) - 1) *ᵥ d)
      + (Zᵀ *ᵥ ξ) ⬝ᵥ (whitening (tallReply s d ξ Z) - whitening Z) *ᵥ d + ξ ⬝ᵥ polar Z *ᵥ d := by
  rw [component, polar, polar]
  generalize whitening (tallReply s d ξ Z) = R
  simp only [tallReply, ← mulVec_mulVec, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, rankOne_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, adjoint_dotProduct, dotProduct_self_of_unit hd, smul_eq_mul]
  ring

omit [DecidableEq J] in
private theorem opNorm_signal (hd : l2Norm d = 1) (pos : 0 < s) (ξ : I → ℝ) :
    (s • vecMulVec ξ d).opNorm = s * l2Norm ξ := by
  rw [opNorm_real_smul, opNorm_vecMulVec, hd, mul_one, abs_of_pos pos]

namespace Typical

theorem short (h : Typical s d ξ Z) : l2Norm ξ ≤ 1.1 :=
  le_of_sq_le_sq (by linarith [(abs_le.1 h.length).2, dotProduct_self_eq_l2Norm_sq ξ]) (by norm_num)

variable (hd : l2Norm d = 1) (pos : 0 < s) (faint : s ≤ 0.01)
include hd pos

theorem opNorm_signal_le (h : Typical s d ξ Z) : (tallReply s d ξ Z - Z).opNorm ≤ s * 1.1 := by
  grw [tallReply, add_sub_cancel_right, opNorm_signal hd pos, h.short]

include faint

/-- A faint signal leaves the columns nearly orthonormal. -/
theorem nearlyOrthonormal (h : Typical s d ξ Z) {ε : ℝ} (room : 0.05 ≤ ε := by norm_num) :
    NearlyOrthonormal ε (tallReply s d ξ Z) :=
  (h.columns.perturb (h.opNorm_signal_le hd pos) (by linarith)).mono (by linarith)

/-- On typical noise the component is about `s`. -/
theorem abs_component_sub_le (h : Typical s d ξ Z) : |component s d ξ Z - s| ≤ s / 5 := by
  -- The whitening `R` of the reply is near the identity, and within `O(s)` of that of the noise.
  let R := whitening (tallReply s d ξ Z)
  have near : (R - 1).opNorm ≤ 0.05 := (h.nearlyOrthonormal hd pos faint le_rfl).whitening_sub_one (by norm_num)
  have change : (R - whitening Z).opNorm ≤ 16 * (s * 1.1) := by
    grw [← h.opNorm_signal_le hd pos]
    exact (h.nearlyOrthonormal hd pos faint).whitening_sub_le (h.columns.mono (by norm_num))
  -- So the first term is nearly `s`.
  have first : |s * (ξ ⬝ᵥ ξ + ξ ⬝ᵥ ξ * d ⬝ᵥ (R - 1) *ᵥ d) - s| ≤ s * (0.01 + 1.01 * 0.05) := by
    have size : |ξ ⬝ᵥ ξ| ≤ 1.01 := by linarith [abs_sub_abs_le_abs_sub (ξ ⬝ᵥ ξ) 1, abs_one (α := ℝ), h.length]
    have error : |d ⬝ᵥ (R - 1) *ᵥ d| ≤ 0.05 := by grw [abs_dotProduct_mulVec_le, near, hd, mul_one, mul_one]
    rw [← mul_sub_one, abs_mul, abs_of_pos pos, add_sub_right_comm]
    grw [abs_add_le, abs_mul, h.length, size, error]
  -- The second is a small fraction of `s`, because the columns are nearly orthogonal to `ξ`.
  have second : |(Zᵀ *ᵥ ξ) ⬝ᵥ (R - whitening Z) *ᵥ d| ≤ 16 * (s * 1.1) * (1.1 * 0.005) := by
    have apart : l2Norm (Zᵀ *ᵥ ξ) ≤ 1.1 * 0.005 := by
      rw [← l2Norm_smul_unit ξ, mulVec_smul, l2Norm_smul_of_nonneg (l2Norm_nonneg ξ)]
      grw [h.short, h.apart]
    grw [abs_dotProduct_mulVec_le, change, apart, hd, mul_one]
  rw [component_eq hd, add_sub_right_comm, add_sub_right_comm]
  exact (abs_add_three _ _ _).trans (by linarith [h.chance])

/-- On typical noise the component is Lipschitz, since the polar factor is. -/
theorem component_sub_le (h : Typical s d ξ Z) (h' : Typical s d ξ' Z') {δ : ℝ} (hξ : l2Norm (ξ - ξ') ≤ δ)
    (hZ : (Z - Z').opNorm ≤ δ) : component s d ξ Z - component s d ξ' Z' ≤ 26 * δ := by
  have nonneg := (l2Norm_nonneg _).trans hξ
  have replies : (tallReply s d ξ Z - tallReply s d ξ' Z').opNorm ≤ 0.01 * δ + δ := by
    rw [tallReply, tallReply, add_sub_add_comm, ← smul_sub, ← sub_vecMulVec]
    grw [opNorm_add_le, opNorm_signal hd pos, faint, hξ, hZ]
  let U := polar (tallReply s d ξ Z)
  let U' := polar (tallReply s d ξ' Z')
  have factors : (U - U').opNorm ≤ 22.5 * δ :=
    ((h.nearlyOrthonormal hd pos faint).polar_sub_le (h'.nearlyOrthonormal hd pos faint)).trans (by linarith)
  have bound (x : I → ℝ) (A : Matrix I J ℝ) : x ⬝ᵥ A *ᵥ d ≤ A.opNorm * l2Norm x :=
    le_of_abs_le (by grw [abs_dotProduct_mulVec_le, hd, mul_one])
  calc ξ ⬝ᵥ U *ᵥ d - ξ' ⬝ᵥ U' *ᵥ d = (ξ - ξ') ⬝ᵥ U *ᵥ d + ξ' ⬝ᵥ (U - U') *ᵥ d := by
        rw [sub_dotProduct, sub_mulVec, dotProduct_sub, sub_add_sub_cancel]
    _ ≤ U.opNorm * l2Norm (ξ - ξ') + (U - U').opNorm * l2Norm ξ' := add_le_add (bound _ _) (bound _ _)
    _ ≤ 1 * δ + 22.5 * δ * 1.1 := by
        gcongr
        exacts [opNorm_polar_le _, h'.short]
    _ ≤ 26 * δ := by linarith

end Typical

end PlantedClique.Pca.Alignment
