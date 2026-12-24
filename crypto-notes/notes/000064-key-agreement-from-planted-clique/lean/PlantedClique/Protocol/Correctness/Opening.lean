import PlantedClique.Protocol.Correctness.OneRound
import PlantedClique.Protocol.Blind

/-!
# The value after the first two messages (Proposition 9.6, Step 3)

Given the noisy copies `c` and `d` of the two secrets, Bob reads a vector of mean ρ ⟨φ, ψ⟩ c, and he sends it back along
`d`. So his reply has a mean proportional to θ ⟨φ, ψ⟩ d cᵀ. Each copy resembles its secret, and so the first value has a
mean proportional to θ ⟨φ, ψ⟩.
-/

noncomputable section

namespace PlantedClique.Params

open CliqueToHypergraph Finset Matrix

variable (L : Params) {φ ψ : L.Cell → ℝ} {θ : ℝ} {c : L.Dim (L.R + 1) → ℝ} {d : L.Dim L.R → ℝ}

/-- The factor between θ ⟨φ, ψ⟩ and the mean of the first value. -/
def openingGain : ℝ := L.ρ ^ 2 / (L.ν ^ 2 * L.m) * (√(L.n ^ L.R : ℕ) * √(L.n ^ (L.R + 1) : ℕ))

/-- All powers of `m` cancel in it. -/
theorem openingGain_eq : L.openingGain = 1 / (L.ν ^ 2 * L.n ^ 12 * √L.n) := by
  have long : √(L.n ^ (L.R + 1) : ℕ) = L.m := by simp [L.n_pow_R_add_one]
  have short : √(L.n ^ L.R : ℕ) = L.m / √L.n := by
    rw [← long, pow_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]; field_simp
  rw [openingGain, long, short, eq_div_of_mul_eq (by positivity) L.ρ_sq_mul]
  field_simp

theorem abs_openingGain_le : |L.openingGain| ≤ 1 :=
  calc _ = 1 / (L.ν ^ 2 * L.n ^ 12 * √L.n) := by rw [openingGain_eq, abs_of_nonneg (by positivity)]
    _ ≤ 1 := by grw [← L.one_le_ν, ← Real.one_le_sqrt.2 L.one_le_n, ← L.one_le_n]; norm_num

/-- Bob scales his reply so far down that an entry `x` of ξ of the usual size gives means of at most 1 / m. -/
theorem abs_reply_mean_le (strength : |θ| ≤ 1) (hd : L.Modest d) (j : L.Dim L.R) {x : ℝ} (hx : |x| ≤ 2 * L.ℓ * L.s) :
    |L.replyScale θ * d j * x| ≤ 1 / L.m := by
  have faint : L.ρ * L.s ≤ 1 := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ L.one_le_n)).trans L.ρ_mul_s_le
  have room : 2 * (L.ℓ : ℝ) ^ 2 ≤ (L.ν : ℝ) ^ 2 := by nlinarith only [L.ℓ_le_half_ν, L.ℓ_large]
  calc _ = |θ| * L.ρ / (L.ν ^ 2 * L.m) * |d j| * |x| := by
        simp only [replyScale, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_pos L.ρ_pos]
    _ ≤ 1 * L.ρ / (L.ν ^ 2 * L.m) * L.ℓ * (2 * L.ℓ * L.s) := by grw [strength, hd, hx]
    _ = L.ρ * L.s * (2 * (L.ℓ : ℝ) ^ 2) / (L.ν ^ 2 * L.m) := by ring
    _ ≤ 1 * (L.ν : ℝ) ^ 2 / (L.ν ^ 2 * L.m) := by gcongr
    _ = 1 / L.m := by field_simp

namespace Typical

variable {L}

/-- What Bob reads is ρ ⟨φ, ψ⟩ c plus noise of variance 2 s². -/
theorem around_read (h : L.Typical φ ψ θ) (hc : L.Modest c) :
    Around ((L.first c φ).map fun Y => mat (rowSum Y) *ᵥ ψ) ((L.ρ * φ ⬝ᵥ ψ) • c) (2 * (L.s : ℝ) ^ 2) := by
  have sent := (around_noise (K := L.K)).noisyCopy_add (u := L.ρ • outer c φ) (K := L.K') fun G drawn q => by
    crude [h.abs_first_mean_le hc, abs_le_of_mem_noise drawn]
  have read := sent.mat_mulVec ψ
  rw [mat_smul_outer_mulVec, h.length] at read
  simpa only [first, noisyCopy, Law.bind_map, Law.map_map] using read

/-- His reply is almost never clipped, so its mean is nearly a multiple of d cᵀ. -/
theorem abs_ex_reply_sub_le (h : L.Typical φ ψ θ) (hc : L.Modest c) (hd : L.Modest d) (q) :
    |(((L.first c φ).bind fun Y => L.reply θ d (mat (rowSum Y) *ᵥ ψ)).ex fun X => sgn (X q))
      - outer (L.replyScale θ • d) ((L.ρ * φ ⬝ᵥ ψ) • c) q| ≤ L.tiny := by
  have s_pos : (0 : ℝ) < L.s := by positivity
  -- The mean and the width of what he reads are both about `s` at most, and he scales that down below 1 / ℓ.
  have faint {x : ℝ} (hx : |x| ≤ L.s) : |L.replyScale θ * d q.1 * x| ≤ 1 / L.ℓ := by
    grw [L.abs_reply_mean_le h.strength hd q.1 (by nlinarith only [hx, s_pos, L.ℓ_large]), ← L.ℓ_le_m]
  have mean : |((L.ρ * φ ⬝ᵥ ψ) • c) q.2| ≤ L.s := by
    have small := h.abs_meanRead_le hc q.2
    rwa [meanRead, unitSignal, mulVec_smul, mat_smul_outer_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      Nat.abs_cast, inv_mul_le_iff₀ s_pos, mul_one] at small
  have centered := (faint mean).trans (one_div_le_one_div_of_le two_pos (by linarith [L.ℓ_large]))
  have narrow : 2 * (L.s : ℝ) ^ 2 * (L.replyScale θ * d q.1) ^ 2 ≤ 1 / ((L.ℓ : ℝ) ^ 2 / 2) :=
    calc _ = 2 * |L.replyScale θ * d q.1 * L.s| ^ 2 := by rw [sq_abs]; ring
      _ ≤ 2 * (1 / (L.ℓ : ℝ)) ^ 2 := by gcongr; exact faint (Nat.abs_cast _).le
      _ = _ := by field_simp
  have clipping := ((h.around_read hc).abs_ex_clip_sub_le (by nlinarith only [L.ℓ_large]) narrow centered).trans
    (L.two_mul_exp_le_tiny (by linarith [sq_nonneg (L.ℓ : ℝ)]))
  simpa only [Law.ex_bind, Law.ex_map, reply, ex_signs_sgn, Pi.smul_apply, smul_eq_mul, outer, mul_assoc] using clipping

/-- The mean of the first value, given the two secrets and their noisy copies. -/
private theorem abs_ex_value_given_sub_le (h : L.Typical φ ψ θ) {alice : L.Secret (L.R + 1) × _}
    {bob : L.Secret L.R × _} (hc : L.Modest alice.2) (hd : L.Modest bob.2) :
    |(((L.first alice.2 φ).bind fun Y => L.reply θ bob.2 (mat (rowSum Y) *ᵥ ψ)).ex fun X => L.value (X, alice.1, bob.1))
      - L.openingGain * (θ * φ ⬝ᵥ ψ) * L.likeness alice * L.likeness bob| ≤ 1 / (L.m : ℝ) ^ 70 := by
  refine le_of_eq_of_le (congrArg (|_ - ·|) ?_) (L.abs_ex_value_sub_le le_rfl (h.abs_ex_reply_sub_le hc hd) _ _)
  have inner {t} (new : L.Secret t × _) : rowSum new.1 ⬝ᵥ new.2 / √(L.n ^ t : ℕ) = L.likeness new * √(L.n ^ t : ℕ) := by
    rw [likeness, div_mul, Real.div_sqrt]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [mul_div_mul_comm, mul_div_assoc (L.replyScale θ), mul_div_assoc (L.ρ * _), inner, inner, openingGain, replyScale]
  ring

/-- The mean of the first value. -/
theorem abs_ex_first_value_sub_le (h : L.Typical φ ψ θ) :
    |((L.opening φ ψ θ).ex fun o => L.value o.2) - L.openingGain * (θ * φ ⬝ᵥ ψ)| ≤ 1 / (L.m : ℝ) ^ 60 := by
  let secrets := (L.fresh (L.R + 1)).prod (L.fresh L.R)
  have modest : L.Overwhelming 2 secrets fun s => L.Modest s.1.2 ∧ L.Modest s.2.2 :=
    ((Overwhelming.of_pr_le (L.pr_copy_not_modest le_rfl)).of_map (Law.prod_map_fst _ _)).and
      ((Overwhelming.of_pr_le (L.pr_copy_not_modest L.R.le_succ)).of_map (Law.prod_map_snd _ _))
  have mean := modest.abs_ex_sub_le (by positivity) (fun s good => h.abs_ex_value_given_sub_le good.1 good.2)
    fun s mem => by
      obtain ⟨alice, bob⟩ := Law.mem_support_prod.1 mem
      simp only [value_eq_sum]
      crude [L.abs_likeness_le le_rfl alice, L.abs_likeness_le L.R.le_succ bob, L.abs_openingGain_le, h.strength,
        h.overlap]
  -- The two likenesses are independent, and each has the mean 1.
  simp only [secrets, Law.ex_prod, Law.ex_const_mul, ex_likeness, mul_one] at mean
  exact mean.trans (by crude)

end Typical

end PlantedClique.Params
