import FourierGrowth.Mass.Norm
import FourierGrowth.Modules.Cube
import FourierGrowth.Statements
import Shared.LinearAlgebra.Rank
/-!
# Polynomials of low degree are light (Sections 2.5 and 5.3)

The whole cube is a single piece. At ϑ = 1/d, a projection of degree `d` swings its arrow by only a radian, so the image
is no heavier than the cube. Since the mass bounds the norm, this proves Theorem 5.1.
-/
noncomputable section
namespace FourierGrowth
open Arrows GradedModule Real Set

section
variable {σ : Parameters} (𝒮 : StabilityConditions σ) {n d R : ℕ}

/-- The object is a single piece, of phase φ and mass `m`. -/
def IsSinglePiece (E : 𝒟 σ.K n) (φ m : ℝ) : Prop := (𝒮.P n).semistable φ E ∧ Z E = m • arrow φ

variable {𝒮} in
theorem IsSinglePiece.congr {E E' : 𝒟 σ.K n} {φ m : ℝ} (iso : E ≅ E') (h : IsSinglePiece 𝒮 E φ m) :
    IsSinglePiece 𝒮 E' φ m :=
  ⟨ExtClosed.congr _ iso h.1, (Z_additive.congr iso.symm).trans h.2⟩

/-- **The whole cube is a single piece**, of mass (2c)ⁿ, however often its 2ⁿ arrows coil around. -/
theorem isSinglePiece_cube (n : ℕ) :
    IsSinglePiece 𝒮 (𝒟.of (isFinite_cube (n := n))) (-(n * σ.ϑ / 2)) ((2 * σ.c) ^ n) := by
  induction n with
  | zero =>
    exact .congr (𝒟.ofIso isFinite_line _ (cubeZero σ.K).symm) ⟨by simpa using 𝒮.point, Z_line.trans (by simp)⟩
  | succ n ih =>
    rw [show -((n + 1 : ℕ) * σ.ϑ / 2) = -(n * σ.ϑ / 2) - σ.ϑ / 2 by push_cast; ring]
    refine .congr (E := (newVariable σ n).Ind.obj (𝒟.of isFinite_cube))
      ((𝒟.liftOf _ isFinite_cube).trans (𝒟.ofIso _ _ (cubeSucc σ.K n).symm)) ⟨(𝒮.compatible n).Ind ih.1, ?_⟩
    rw [NewVariable.Z_Ind, ih.2, one_add_arrow, sub_eq_add_neg, arrow_add, smul_mul_smul_comm, pow_succ',
      mul_comm (arrow _)]
    rfl

theorem isSinglePiece_cubes (n R : ℕ) :
    IsSinglePiece 𝒮 (𝒟.of (isFinite_cubes (n := n) (R := R))) (-(n * σ.ϑ / 2)) (R * (2 * σ.c) ^ n) := by
  induction R with
  | zero =>
    have zero := 𝒟.isZero_of isFinite_cubes (isZero_cubes_zero σ.K n)
    exact ⟨ExtClosed.zero _ zero, (Z_additive.eq_zero zero).trans (by simp)⟩
  | succ R ih =>
    obtain ⟨piece, charge⟩ := isSinglePiece_cube 𝒮 n
    have t := 𝒟.isExtension_of (cubesSucc_shortExact σ.K n R) isFinite_cube isFinite_cubes isFinite_cubes
    refine ⟨ExtClosed.extension _ t piece ih.1, (Z_additive t).trans ((congrArg₂ (· + ·) charge ih.2).trans ?_)⟩
    rw [← add_smul, Nat.cast_succ, add_one_mul, add_comm]

/-- **Polynomials of low degree are light.** The rank of a projection of degree `d` is represented by an object that is
no heavier than the cubes on which it acts (Figure 3, right). -/
theorem exists_light_object (radian : d * σ.ϑ = 1) (P : (Fin n → Bool) → Matrix (Fin R) (Fin R) σ.K)
    (degree : ∀ s t, HasCubeDegreeLE (P · s t) d) (idempotent : ∀ x, P x * P x = P x) :
    ∃ J : 𝒟 σ.K n, (∀ x, r J x = (P x).rank) ∧ (𝒮.P n).mass J ≤ R * (2 * σ.c) ^ n := by
  obtain ⟨piece, charge⟩ := isSinglePiece_cubes 𝒮 n R
  obtain ⟨e, projection, ranks⟩ :=
    exists_projection_of_module isFinite_cubes d.cast_nonneg (multiply_idempotent P degree idempotent)
  -- Forward is the direction γ, halfway between the cube and the turned cube.
  obtain ⟨γ, phase⟩ : ∃ γ, -(n * σ.ϑ / 2) = γ + 1 / 2 := ⟨_, (sub_add_cancel ..).symm⟩
  rw [phase] at piece charge
  obtain ⟨J, _, _, image, phases, represents⟩ := exists_image_of_projection 𝒮 (α := γ - π / 2) projection
    ((𝒮.P n).mem_within piece ⟨le_rfl, le_rfl⟩) le_rfl (by push_cast; linarith [pi_gt_three])
    (by push_cast; linarith [pi_gt_three])
  refine ⟨J, fun x => by rw [represents, ranks, rank, finrank_range_multiply], ?_⟩
  -- The path of `J` is nearly straight, and the path of the quotient never leads back.
  have straight := (𝒮.P n).mass_mul_cos_le (γ := γ) (τ := 1 / 2) (by norm_num) (by linarith [pi_gt_three])
    ((𝒮.P n).within_mono phases (Icc_subset_Icc (by push_cast; linarith) le_rfl))
  obtain ⟨W, _, quotient, hW⟩ := image.cokernel
  have advance : along γ (Z J) + along γ (Z W) = R * (2 * σ.c) ^ n * cos (1 / 2) := by
    rw [← map_add, ← Z_additive quotient.isExtension, charge, map_smul, along_arrow, add_sub_cancel_left, smul_eq_mul]
  exact le_of_mul_le_mul_right (by linarith [(𝒮.P n).along_nonneg hW])
    (cos_pos_of_mem_Ioo (x := 1 / 2) ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩)

end

/-- Where the constant 11 comes from: 1/c - 1 ≥ ϑ²/8 and cos 3β ≥ 8/11. -/
theorem Parameters.le_ρ (σ : Parameters) (small : σ.ϑ ≤ 1 / 2) : σ.ϑ ^ 2 / 11 ≤ σ.ρ := by
  have pos := σ.pos
  have square : σ.ϑ ^ 2 ≤ 1 / 4 := by nlinarith
  have bend : σ.ϑ ^ 2 / 8 ≤ 1 / σ.c - 1 := by
    have taylor := (abs_le.1 (cos_bound (x := σ.ϑ / 2) (abs_le.2 ⟨by linarith, by linarith⟩))).2
    rw [abs_of_pos (half_pos pos), ← c] at taylor
    rw [le_sub_iff_add_le, le_div_iff₀ σ.c_pos]
    linarith [mul_le_mul_of_nonneg_left taylor (sq_nonneg σ.ϑ), mul_le_mul_of_nonneg_left square (pow_pos pos 4).le,
      pow_pos pos 4]
  have loss : 8 / 11 ≤ cos (3 * σ.ϑ / 2) := by
    have : 119 / 128 ≤ cos (3 * σ.ϑ / 4) := by linarith [one_sub_sq_div_two_le_cos (x := 3 * σ.ϑ / 4)]
    rw [show 3 * σ.ϑ / 2 = 2 * (3 * σ.ϑ / 4) by ring, cos_two_mul]
    linarith [pow_le_pow_left₀ (by norm_num) this 2]
  exact (by ring : σ.ϑ ^ 2 / 11 = σ.ϑ ^ 2 / 8 * (8 / 11)).trans_le
    (mul_le_mul bend loss (by norm_num) (le_trans (by positivity) bend))

/-- The rank of a pointwise idempotent R × R matrix of degree `d` has norm at most R. -/
theorem noisyNorm_rank_le {K : Type} [Field K] {n d R : ℕ} (two : 2 ≤ d) (P : (Fin n → Bool) → Matrix (Fin R) (Fin R) K)
    (degree : ∀ s t, HasCubeDegreeLE (P · s t) d) (idempotent : ∀ x, P x * P x = P x) :
    noisyNorm (rho d) (fun x => ((P x).rank : ℝ)) ≤ R := by
  have two : (2 : ℝ) ≤ d := by exact_mod_cast two
  have small : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos two
  let σ : Parameters := { K, ϑ := 1 / d, pos := by positivity, small := by linarith [pi_gt_three] }
  obtain ⟨𝒮⟩ := stability_conditions_exist σ
  obtain ⟨J, represents, light⟩ := exists_light_object 𝒮 (mul_one_div_cancel (by positivity)) P degree idempotent
  have rate : rho d ≤ σ.ρ := le_trans (le_of_eq (by simp only [rho, σ]; field_simp)) (σ.le_ρ small)
  have bound := (mass_bounds_norm 𝒮 J).trans light
  rw [funext represents, mul_comm] at bound
  exact (noisyNorm_mono _ (by unfold rho; positivity) rate).trans
    (le_of_mul_le_mul_right bound (σ.scale_pos n))

/-- The ranks of two complementary projections add up to the dimension. -/
theorem rank_one_sub {K : Type} [Field K] {R : ℕ} {P : Matrix (Fin R) (Fin R) K} (idempotent : P * P = P) :
    (1 - P).rank + P.rank = R := by
  have upper := Matrix.rank_add_rank_le_rank_mul_add_card (1 - P) P
  have lower := Matrix.rank_add_le (1 - P) P
  simp only [sub_mul, one_mul, idempotent, sub_self, Matrix.rank_zero, sub_add_cancel, Matrix.rank_one,
    Fintype.card_fin] at upper lower
  omega

/-- **Theorem 5.1**: the bound on the norm, for `P` and for 1 - P. -/
theorem matrix_growth : MatrixGrowth := by
  intro K _ n d R P two degree idempotent mean
  have degree (s t) : HasCubeDegreeLE (valueAt P · s t) d := ⟨P s t, degree s t, fun _ => rfl⟩
  have normalize {F : (Fin n → Bool) → ℝ} (bound : noisyNorm (rho d) F ≤ R) : noisyNorm (rho d) (F · / R) ≤ 1 := by
    simpa only [div_eq_inv_mul, noisyNorm_const_mul, abs_inv, Nat.abs_cast] using div_le_one_of_le₀ bound R.cast_nonneg
  have direct : noisyNorm (rho d) (normalizedRank P) ≤ 1 := normalize (noisyNorm_rank_le two _ degree idempotent)
  have complement : noisyNorm (rho d) (1 - normalizedRank P ·) ≤ 1 := by
    obtain rfl | nonzero := eq_or_ne R 0
    · simp [normalizedRank, noisyNorm_const]
    refine le_of_eq_of_le (congrArg _ (funext fun x => ?_)) <| normalize <| noisyNorm_rank_le two (1 - valueAt P ·)
      (fun s t => (HasDegreeLEIn.const _).sub (degree s t)) fun x => by simp [mul_sub, sub_mul, idempotent]
    rw [normalizedRank, sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, rank_one_sub (idempotent x),
      div_self (Nat.cast_ne_zero.2 nonzero)]
  rw [noisyNorm_eq_levels, Fintype.card_fin] at direct complement
  rw [Finset.sum_congr rfl fun k mem => by rw [levelL1_one_sub _ (Finset.mem_Icc.1 mem).1], Law.ex_sub, Law.ex_const]
    at complement
  exact le_min (by linarith [le_abs_self (1 - mean)]) (by linarith [le_abs_self mean])

end FourierGrowth
