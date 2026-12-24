import LowDegreeSharing.LowerBound.RoughCopy
import Shared.Probability.Concentration.Chebyshev

/-!
# A sample with a short formula (Lemma 4.5)

The values of a random affine map are pairwise independent, so they make a good histogram. Degree plays no part here,
and neither does the size of the group.
-/

noncomputable section

namespace LowDegreeSharing

open Finset

variable {ι G Y : Type} [Fintype ι] [AddCommGroup G]

/-- An affine map from seeds `ι → Bool` to `G` is given by its coefficients `a₀` and `aᵢ`. -/
abbrev Affine (ι G : Type) := G × (ι → G)

/-- `ρ(u) = a₀ + ∑ uᵢ aᵢ`. -/
def affine (ρ : Affine ι G) (u : ι → Bool) : G := ρ.1 + ∑ i, (u i).toNat • ρ.2 i

/-- For a fixed seed, the value is additive in the coefficients. -/
def affineAt (u : ι → Bool) : Affine ι G →+ G :=
  .mk' (affine · u) fun ρ σ => by simp only [affine, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
    sum_add_distrib, add_add_add_comm ρ.1]

variable [Finite G]

/-- Each value of a random affine map is uniform. -/
theorem law_affine (u : ι → Bool) : (law fun ρ : Affine ι G => affine ρ u) = unif G :=
  law_of_surjective (Ω := Affine ι G) (Ω' := G) (affineAt u) fun a => ⟨(a, 0), show affine (a, 0) u = a by simp [affine]⟩

/-- Any two values are independent. -/
theorem law_affine_pair {u v : ι → Bool} (h : u ≠ v) :
    (law fun ρ : Affine ι G => (affine ρ u, affine ρ v)) = unif (G × G) := by
  classical
  obtain ⟨i, differ⟩ := Function.ne_iff.1 h
  refine law_of_surjective (Ω := Affine ι G) (Ω' := G × G) ((affineAt u).prod (affineAt v)) fun ⟨a, b⟩ => ?_
  -- Only `a₀` and the coefficient of a bit in which the seeds differ are needed.
  have value (x y : G) (w : ι → Bool) : affine (x, Pi.single i (y - x)) w = if w i then y else x := by
    rw [affine, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => by simp [hj]]
    cases w i <;> simp
  show ∃ ρ, (affine ρ u, affine ρ v) = (a, b)
  cases hu : u i
  · exact ⟨(a, Pi.single i (b - a)), by simp_all⟩
  · exact ⟨(b, Pi.single i (a - b)), by simp_all⟩

/-- So the mean over the sample has the variance that it would have for independent samples. -/
theorem variance_affine_mean (φ : G → ℝ) :
    ((unif (Affine ι G)).variance fun ρ => (law (affine ρ)).ex φ) = (unif G).variance φ / 2 ^ Fintype.card ι := by
  classical
  have each (u : ι → Bool) : ((unif (Affine ι G)).variance fun ρ => φ (affine ρ u)) = (unif G).variance φ := by
    rw [← law_affine (G := G) u]; rfl
  simp only [ex_law, ex_unif (ι → Bool)]
  rw [Law.variance_div_const, Law.variance_sum_of_uncorrelated]
  · simp [each]
    field_simp
  · intro u _ v _ h
    rw [ex_unif_comp (law_affine u), ex_unif_comp (law_affine v), ← Law.ex_prod_mul, unif_prod_unif]
    exact ex_unif_comp (law_affine_pair h) fun w => φ w.1 * φ w.2

/-- Whatever is done with the randomness, if there are few outcomes then the sample gives nearly their true
distribution. -/
theorem ex_affine_statDist_sq [Finite Y] (K : G → Law Y) :
    ((unif (Affine ι G)).ex fun ρ => statDist ((law (affine ρ)).bind K) ((unif G).bind K) ^ 2) ≤
      Nat.card Y / 4 / 2 ^ Fintype.card ι := by
  have := Fintype.ofFinite Y
  set p := (unif G).bind K
  have deviation (y : Y) :
      ((unif (Affine ι G)).ex fun ρ => (((law (affine ρ)).bind K).mass y - p.mass y) ^ 2) ≤
        p.mass y / 2 ^ Fintype.card ι := by
    have mean : ((unif (Affine ι G)).ex fun ρ => (law (affine ρ)).ex fun r => (K r).mass y) = p.mass y := by
      simp only [ex_law]
      rw [Law.ex_comm]
      simp only [ex_unif_comp (law_affine _) fun r => (K r).mass y, Law.ex_const]
      rfl
    have variance := variance_affine_mean (ι := ι) fun r => (K r).mass y
    rw [Law.variance, mean] at variance
    refine variance.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Law.variance_le_ex _ _ fun r => ⟨Law.mass_nonneg _ _, Law.mass_le_one _ _⟩
  have cauchySchwarz (q : Law Y) : statDist q p ^ 2 ≤ Nat.card Y / 4 * ∑ y, (q.mass y - p.mass y) ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) fun y => |q.mass y - p.mass y|
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at this
    rw [statDist_eq_half_sum, Nat.card_eq_fintype_card]
    linarith
  refine (Law.ex_mono _ fun ρ => cauchySchwarz _).trans ?_
  rw [Law.ex_const_mul, Law.ex_sum]
  calc _ ≤ Nat.card Y / 4 * ∑ y, p.mass y / 2 ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => deviation y) (by positivity)
    _ = _ := by rw [← sum_div, Law.sum_mass, mul_one_div]

/-- **Lemma 4.5.** If two maps take at most `2 ^ M` values, then a seed of `M + κ` bits gives a rough copy of both, for
all but a sixteenth of the affine maps. -/
theorem pr_not_roughCopy [Finite Y] {δ ε : ℝ} (errors : SmallErrors δ ε) {M : ℕ} (few : Nat.card Y ≤ 2 ^ M)
    (g₀ g₁ : G → Y) :
    ((unif (Affine (Fin (M + extraBits δ ε)) G)).pr fun ρ => ¬IsRoughCopy δ ε g₀ g₁ (affine ρ)) ≤ 1 / 16 := by
  set μ := unif (Affine (Fin (M + extraBits δ ε)) G)
  have γpos := errors.gap_pos
  have each (g : G → Y) : (μ.ex fun ρ => copyError g (affine ρ) ^ 2) ≤ gap δ ε ^ 2 / 256 :=
    calc _ ≤ Nat.card Y / 4 / (2 : ℝ) ^ Fintype.card (Fin (M + extraBits δ ε)) :=
          ex_affine_statDist_sq fun r => .pure (g r)
      _ ≤ 2 ^ M / 4 / (2 ^ M * (64 / gap δ ε ^ 2)) := by
        rw [Fintype.card_fin, pow_add]
        gcongr
        exacts [mod_cast few, errors.le_two_pow_extraBits]
      _ = _ := by field_simp; norm_num
  calc _ ≤ μ.pr fun ρ => gap δ ε ^ 2 / 8 ≤ copyError g₀ (affine ρ) ^ 2 + copyError g₁ (affine ρ) ^ 2 := by
        refine μ.pr_mono fun ρ far => ?_
        linarith [pow_le_pow_left₀ (by positivity) (not_lt.1 far) 2,
          sq_nonneg (copyError g₀ (affine ρ) - copyError g₁ (affine ρ))]
    _ ≤ _ := μ.pr_ge_le (fun _ => by positivity) (by positivity)
    _ ≤ 1 / 16 := by
      rw [Law.ex_add, div_le_iff₀ (by positivity)]
      linarith [each g₀, each g₁]

end LowDegreeSharing
