import FourierGrowth.Mass.Projections
import FourierGrowth.Mass.Roof
import FourierGrowth.NoisyNorm
/-!
# The mass bounds the norm (Proposition 5.3)

This is the heart of the proof. The norm of a function is ½‖f₀ + f₁‖ + (ρ/2)‖f₀ - f₁‖. The sum is represented by
forgetting a variable. The difference is represented by the two halves of a remainder, whose mass is paid for by what
the sum has saved.
-/
noncomputable section
namespace FourierGrowth
open Arrows Real Set

namespace Parameters
variable (σ : Parameters)

/-- c = cos β, where β = ϑ/2. A free variable multiplies the length of an arrow by 2c. -/
def c : ℝ := cos (σ.ϑ / 2)

/-- The fraction of the bits that the noise keeps, about ϑ²/8. -/
def ρ : ℝ := (1 / σ.c - 1) * cos (3 * σ.ϑ / 2)

theorem c_pos : 0 < σ.c := cos_pos_of_mem_Ioo ⟨by linarith [σ.pos, pi_pos], by linarith [σ.small, pi_pos]⟩

theorem scale_pos (n : ℕ) : 0 < (2 * σ.c) ^ n := pow_pos (mul_pos two_pos σ.c_pos) n

theorem cos_pos : 0 < cos (3 * σ.ϑ / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [σ.pos, pi_pos], by linarith [σ.small, pi_pos]⟩

theorem ρ_nonneg : 0 ≤ σ.ρ := mul_nonneg (sub_nonneg.2 ((one_le_div σ.c_pos).2 (cos_le_one _))) σ.cos_pos.le

/-- The balance (2.2), with room for the loss in Step 1. -/
theorem balance : σ.c * σ.ρ = (1 - σ.c) * cos (3 * σ.ϑ / 2) := by
  rw [ρ, ← mul_assoc, mul_sub, mul_one_div_cancel σ.c_pos.ne', mul_one]

/-- The norm, scaled so that the constant 1 has the mass of the whole cube. -/
def size {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (2 * σ.c) ^ n * noisyNorm σ.ρ f

end Parameters

variable {σ : Parameters} (𝒮 : StabilityConditions σ) {n : ℕ}

/-- The difference f₀ - f₁ of the two halves of a function. -/
def difference : ((Fin (n + 1) → Bool) → ℝ) →+ (Fin n → Bool) → ℝ :=
  .mk' (fun f y => f (Fin.cons false y) - f (Fin.cons true y)) fun _ _ => funext fun _ => add_sub_add_comm ..

theorem size_add_le (f g : (Fin n → Bool) → ℝ) : σ.size (f + g) ≤ σ.size f + σ.size g :=
  (mul_le_mul_of_nonneg_left (noisyNorm_add_le f g σ.ρ_nonneg) (σ.scale_pos n).le).trans_eq (mul_add ..)

theorem size_sub_le (f g : (Fin n → Bool) → ℝ) : σ.size (f - g) ≤ σ.size f + σ.size g :=
  (mul_le_mul_of_nonneg_left (noisyNorm_sub_le f g σ.ρ_nonneg) (σ.scale_pos n).le).trans_eq (mul_add ..)

/-- Equation (5.1), for the function of an object. -/
theorem size_succ (E : 𝒟 σ.K (n + 1)) :
    σ.size (r E) = σ.c * σ.size (r (𝒟.Res.obj E)) + σ.c * σ.ρ * σ.size (difference (r E)) := by
  simp only [Parameters.size, noisyNorm_succ (r E), ← r_Res, difference, AddMonoidHom.mk'_apply]
  ring

/-- **Splitting a piece into its halves** loses at most a factor cos 3β. The halves are the images of t - u and `u` in
a heart. Since (t - u) u = 0, together they advance no further than the piece. -/
theorem exists_halves {E : 𝒟 σ.K (n + 1)} {ψ : ℝ} (hE : (𝒮.P (n + 1)).semistable ψ E) :
    ∃ J₀ J₁ : 𝒟 σ.K n, difference (r E) = r J₀ - r J₁ ∧
      ((𝒮.P n).mass J₀ + (𝒮.P n).mass J₁) * cos (3 * σ.ϑ / 2) ≤ ‖Z E‖ := by
  have pos := σ.pos
  have small := σ.small
  obtain ⟨M, iso, e, projection, product, ranks⟩ := exists_half_projections E
  have roof := ExtClosed.congr _ iso ((𝒮.compatible n).Res hE)
  -- The two maps go from M(-2) to M(-1) to M = Res E. Forward is the direction γ of the middle one.
  obtain ⟨γ, rfl⟩ : ∃ γ, ψ = γ + σ.ϑ := ⟨ψ - σ.ϑ, by ring⟩
  obtain ⟨J₀, _, _, image₀, phases₀, r₀⟩ := exists_image_of_projection 𝒮 (α := γ - π / 2) (projection false) roof
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨J, _, _, image, phases, r₁⟩ := exists_image_of_projection 𝒮 (α := γ - π / 2 + σ.ϑ) (projection true) roof
    (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have image₁ := image.map (𝒟.twist (-1)) ((𝒮.twists n).turns (-1))
  rw [show γ - π / 2 + σ.ϑ + (-1 : ℤ) * σ.ϑ = γ - π / 2 by simp] at image₁
  refine ⟨J₀, (𝒟.twist (-1)).obj J, funext fun y => ?_, ?_⟩
  · rw [r_twist zero_le_one, r₀, r₁]
    exact congrArg₂ Sub.sub (ranks false y).symm (ranks true y).symm
  obtain ⟨G, W, first, second, hG⟩ := image₁.exists_cohomology image₀
    ((𝒮.P n).between_iff.2 ((𝒮.P n).within_mono roof fun φ h => by constructor <;> linarith [h.1, h.2])) product
  have advance : along γ (Z ((𝒟.twist (-1)).obj J)) + (along γ (Z G) + along γ (Z J₀)) = ‖Z E‖ := by
    have middle : Z ((𝒟.twist (-1)).obj M) = arrow ((-1 : ℤ) * σ.ϑ) * Z E :=
      (Z_twist (-1) M).trans (congrArg _ ((Z_additive.congr iso.symm).trans ((newVariable σ n).Z_Res E)))
    rw [← map_add, ← map_add, ← Z_additive second, ← Z_additive first, middle, along_arrow_mul,
      ← (𝒮.P _).along_semistable hE]
    simp
  have mass₀ := (𝒮.P n).mass_mul_cos_le (γ := γ) (τ := 3 * σ.ϑ / 2) (by linarith) (by linarith)
    ((𝒮.P n).within_mono phases₀ (Icc_subset_Icc (by push_cast; linarith) (by linarith)))
  have mass₁ := (𝒮.P n).mass_mul_cos_le (γ := γ) (τ := 3 * σ.ϑ / 2) (E := (𝒟.twist (-1)).obj J) (by linarith)
    (by linarith) ((𝒮.twists n).within (-1) phases fun φ h => by
      push_cast at h ⊢; constructor <;> linarith [h.1, h.2])
  linarith [(𝒮.P n).along_nonneg hG]

/-- **Step 1.** If the mass bounds the norm in `n` variables, then it bounds the difference of the halves in n + 1. -/
theorem size_difference_le (ih : ∀ X, σ.size (r X) ≤ (𝒮.P n).mass X) (E : 𝒟 σ.K (n + 1)) :
    σ.size (difference (r E)) * cos (3 * σ.ϑ / 2) ≤ (𝒮.P (n + 1)).mass E := by
  refine (𝒮.P _).le_mass (fun E => σ.size (difference (r E)) * cos (3 * σ.ϑ / 2)) (fun t => ?_) (fun ψ E hE => ?_) E
  · rw [r_additive t, map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (size_add_le ..) σ.cos_pos.le
  · obtain ⟨J₀, J₁, halves, light⟩ := exists_halves 𝒮 hE
    rw [halves]
    exact (mul_le_mul_of_nonneg_right ((size_sub_le ..).trans (add_le_add (ih J₀) (ih J₁))) σ.cos_pos.le).trans light

/-- **Proposition 5.3**: (2c)ⁿ ‖r_E‖_ρ ≤ m(E). -/
theorem mass_bounds_norm (E : 𝒟 σ.K n) : (2 * σ.c) ^ n * noisyNorm σ.ρ (r E) ≤ (𝒮.P n).mass E := by
  induction n with
  | zero => simpa only [pow_zero, one_mul, noisyNorm_zero_vars _ Fin.elim0] using 𝒮.base E Fin.elim0
  | succ n ih =>
    refine (𝒮.P _).le_mass (fun E => σ.size (r E)) (fun t => r_additive t ▸ size_add_le ..) (fun φ E hE => ?_) E
    obtain ⟨w, saving, X, R, subtract, remainder⟩ :=
      (𝒮.compatible n).exists_width (𝒮.twists _) σ.pos (by linarith [σ.small, pi_pos]) hE
    have same : difference (r E) = difference (r R) := by
      rw [r_additive subtract, map_add, add_eq_right]
      exact funext fun y => sub_eq_zero.2 (r_Ind X y)
    calc σ.size (r E)
        = σ.c * σ.size (r (𝒟.Res.obj E)) + (1 - σ.c) * (σ.size (difference (r R)) * cos (3 * σ.ϑ / 2)) := by
          rw [size_succ, same, σ.balance]; ring
      _ ≤ σ.c * (𝒮.P n).mass (𝒟.Res.obj E) + (1 - σ.c) * w :=
          add_le_add (mul_le_mul_of_nonneg_left (ih _) σ.c_pos.le)
            (mul_le_mul_of_nonneg_left ((size_difference_le 𝒮 ih R).trans remainder) (sub_nonneg.2 (cos_le_one _)))
      _ ≤ ‖Z E‖ := le_sub_iff_add_le.1 saving

end FourierGrowth
