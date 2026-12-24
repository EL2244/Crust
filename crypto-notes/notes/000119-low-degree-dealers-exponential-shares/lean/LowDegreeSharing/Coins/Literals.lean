import LowDegreeSharing.LowerBound.Sampling
import Shared.Probability.Fourier.Hypercontractivity
import Shared.Probability.Concentration.Moments
import Shared.LinearAlgebra.Numerical

/-!
# Coins from a short seed (Lemma 6.2)

Each coin is a copy of one seed bit or of its negation. Two runs are then slightly correlated, and hypercontractivity
limits the damage, however many coins there are.

The paper substitutes for the group element and the coins in one calculation. We substitute for the coins first, and
then reuse the calculation of Lemma 4.5 for the group element. This gives `2 η` where the paper has `3 η`.
-/

noncomputable section

namespace LowDegreeSharing

open Finset Real Cube

variable {ℓ : ℕ} {ι' Y : Type} {Λ η : ℝ}

/-- For each coin, a bit of the seed and whether to negate it. -/
abbrev Literals (ℓ : ℕ) (ι' : Type) := Fin ℓ → ι' × Bool

/-- `ζ(v)`: the coins that come of the seed `v`. -/
def literals (ζ : Literals ℓ ι') (v : ι' → Bool) : Fin ℓ → Bool := fun j => xor (v (ζ j).1) (ζ j).2

variable [Fintype ι'] [Nonempty ι']

/-- `θ`: the correlation of two seeds. -/
def correlation (v w : ι' → Bool) : ℝ := (unif ι').ex fun i => bitSign (xor (v i) (w i))

theorem abs_correlation_le (v w : ι' → Bool) : |correlation v w| ≤ 1 :=
  Law.abs_ex_le_const _ fun i => by cases xor (v i) (w i) <;> simp

/-- The coins of two runs are uniform, and are as correlated as the two seeds. -/
theorem ex_literals_mul (v w : ι' → Bool) (φ ψ : (Fin ℓ → Bool) → ℝ) :
    ((unif (Literals ℓ ι')).ex fun ζ => φ (literals ζ v) * ψ (literals ζ w)) =
      (unif _).ex fun z => φ z * (noisy (correlation v w) z).ex ψ := by
  have one : (law fun p : ι' × Bool => (xor (v p.1) p.2, xor (w p.1) p.2)) = noisyPair Bool (correlation v w) := by
    refine Law.ext' fun χ => ?_
    have each (i : ι') : ((unif Bool).ex fun b => χ (xor (v i) b, xor (w i) b)) =
        (1 + bitSign (xor (v i) (w i))) / 4 * (χ (true, true) + χ (false, false)) +
          (1 - bitSign (xor (v i) (w i))) / 4 * (χ (true, false) + χ (false, true)) := by
      rw [ex_unif_bool]
      cases v i <;> cases w i <;> simp <;> ring
    rw [ex_noisyPair (abs_correlation_le v w) true, ex_law, ex_unif_pair]
    simp only [each, Law.ex_add, Law.ex_sub, Law.ex_mul_const, Law.ex_div_const, Law.ex_const]
    rfl
  have all := ex_pi_noisyPair (correlation v w) fun z : Fin ℓ → Bool × Bool => φ (fun j => (z j).1) * ψ fun j => (z j).2
  rw [← one, ← law_pi_eq_pi] at all
  exact all.trans (Law.ex_congr _ fun z => Law.ex_const_mul _ (φ z) ψ)

theorem ex_literals (v : ι' → Bool) (φ : (Fin ℓ → Bool) → ℝ) :
    ((unif (Literals ℓ ι')).ex fun ζ => φ (literals ζ v)) = (unif _).ex φ := by
  simpa using ex_literals_mul v v φ fun _ => 1

theorem ex_literals_mean (φ : (Fin ℓ → Bool) → ℝ) :
    ((unif (Literals ℓ ι')).ex fun ζ => (law (literals ζ)).ex φ) = (unif _).ex φ := by
  simp only [ex_law]
  rw [Law.ex_comm]
  simp only [ex_literals, Law.ex_const]

/-- **Hypercontractivity.** At correlation `θ`, an event of probability at least `exp (-Λ)` is at most `exp (2 Λ |θ|)`
times as likely to happen in both runs as it would be if they were independent. -/
theorem ex_mul_noisy_le {θ : ℝ} (hθ : |θ| ≤ 1) {φ : (Fin ℓ → Bool) → ℝ} (range : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1)
    (heavy : exp (-Λ) ≤ (unif _).ex φ) :
    ((unif _).ex fun z => φ z * (noisy θ z).ex φ) ≤ (unif _).ex φ ^ 2 * exp (2 * Λ * |θ|) := by
  simp only [← noiseOp_eq_ex hθ, ex_mul_noiseOp, ← sq]
  set p := (unif _).ex φ
  have pos : 0 < p := (exp_pos _).trans_le heavy
  calc _ ≤ ∑ S : Finset (Fin ℓ), |θ| ^ #S * coeff φ S ^ 2 :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_pow _ _)) (sq_nonneg _)
    _ ≤ p ^ (2 / (1 + |θ|)) := small_set_expansion (abs_nonneg θ) hθ
      (fun z => (abs_of_nonneg (range z).1).trans_le (range z).2) (Law.ex_mono _ fun z => (abs_of_nonneg (range z).1).le)
    _ ≤ p ^ ((2 : ℕ) + -2 * |θ|) := rpow_le_rpow_of_exponent_ge pos (Law.ex_le_const _ fun z => (range z).2)
      ((le_div_iff₀ (by positivity)).2 (by push_cast; linarith [sq_nonneg |θ|]))
    _ ≤ _ := by
      rw [rpow_add pos, rpow_natCast, rpow_def_of_pos pos]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg p)
      linarith [mul_le_mul_of_nonneg_right ((le_log_iff_exp_le pos).2 heavy) (abs_nonneg θ)]

/-- Two random seeds are so weakly correlated that this factor is close to 1 on average. -/
theorem ex_exp_correlation_le (pos : 0 < η) (small : η ≤ 1) (long : 16 * Λ ^ 2 / η ^ 4 ≤ Fintype.card ι') (v : ι' → Bool) :
    ((unif _).ex fun w => exp (2 * Λ * |correlation v w|)) ≤ 1 + η ^ 2 := by
  have mpos : (0 : ℝ) < Fintype.card ι' := Nat.cast_pos.2 Fintype.card_pos
  -- The correlation is an average of independent signs.
  let θ (x : ι' → Bool) : ℝ := ∑ i, (Fintype.card ι' : ℝ)⁻¹ * bitSign (x i)
  have flip : Function.Involutive fun (w : ι' → Bool) i => xor (v i) (w i) := fun w => by simp
  have average (w) : correlation v w = θ fun i => xor (v i) (w i) := by
    rw [correlation, ex_unif, div_eq_inv_mul, mul_sum]
  simp only [average]
  rw [ex_unif_comp (law_bijective flip.bijective) fun x => exp (2 * Λ * |θ x|), unif_fun]
  set μ := (unif Bool).iid ι'
  have zero : (unif Bool).ex bitSign = 0 := by simp [ex_unif_bool]
  have weights : ∑ _i : ι', (Fintype.card ι' : ℝ)⁻¹ ^ 2 = (Fintype.card ι' : ℝ)⁻¹ := by
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  have long : 16 * Λ ^ 2 * (Fintype.card ι' : ℝ)⁻¹ ≤ η ^ 4 := by
    rwa [← div_eq_mul_inv, div_le_iff₀' mpos, ← div_le_iff₀ (by positivity)]
  have square : (μ.ex fun x => (2 * Λ * |θ x|) ^ 2) ≤ η ^ 4 / 4 := by
    simp only [mul_pow, sq_abs, Law.ex_const_mul]
    rw [Law.ex_signs_sq bitSign_sq zero, weights]
    linarith
  have tail (l : ℝ) (hl : l ^ 2 = 16 * Λ ^ 2) : (μ.ex fun x => exp (l * θ x)) ≤ 2 := by
    have := Law.subGaussian_signs bitSign_sq zero univ (fun _ : ι' => (Fintype.card ι' : ℝ)⁻¹) l
    simp only [Law.ex_signs zero, sub_zero, weights, hl] at this
    exact this.trans ((exp_le_exp (y := 1 / 2)).2 (by linarith [pow_le_one₀ (n := 4) pos.le small]) |>.trans (by numerical))
  have exponential : (μ.ex fun x => exp (2 * Λ * |θ x|) ^ 2) ≤ 4 := by
    refine (μ.ex_mono (ψ := fun x => exp (4 * Λ * θ x) + exp (-4 * Λ * θ x)) fun x => ?_).trans ?_
    · rw [sq, ← exp_add]
      rcases abs_choice (θ x) with h | h <;> rw [h]
      · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by linarith)) (exp_pos _).le
      · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 (by linarith))
    · rw [Law.ex_add]
      linarith [tail (4 * Λ) (by ring), tail (-4 * Λ) (by ring)]
  have cauchySchwarz : (μ.ex fun x => 2 * Λ * |θ x| * exp (2 * Λ * |θ x|)) ≤ η ^ 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg η) <| (μ.ex_mul_sq_le _ _).trans <|
      (mul_le_mul square exponential (μ.ex_nonneg _ fun _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  have tangent (t : ℝ) : exp t ≤ 1 + t * exp t := by
    have := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add, neg_add_cancel, exp_zero] at this
    linarith
  refine (μ.ex_mono fun x => tangent _).trans ?_
  rw [Law.ex_add, Law.ex_const]
  linarith

/-- So the sample estimates a probability of at least `exp (-Λ)` with relative error `η`. -/
theorem ex_literals_deviation_le (pos : 0 < η) (small : η ≤ 1) (long : 16 * Λ ^ 2 / η ^ 4 ≤ Fintype.card ι')
    {φ : (Fin ℓ → Bool) → ℝ} (range : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (heavy : exp (-Λ) ≤ (unif _).ex φ) :
    ((unif (Literals ℓ ι')).ex fun ζ => |(law (literals ζ)).ex φ - (unif _).ex φ|) ≤ η * (unif _).ex φ := by
  have second : ((unif (Literals ℓ ι')).ex fun ζ => (law (literals ζ)).ex φ ^ 2) ≤ (unif _).ex φ ^ 2 * (1 + η ^ 2) := by
    have square (ζ : Literals ℓ ι') : (law (literals ζ)).ex φ ^ 2 =
        (unif _).ex fun v => (unif _).ex fun w => φ (literals ζ v) * φ (literals ζ w) := by
      simp only [Law.ex_const_mul, Law.ex_mul_const, ex_law, sq]
    rw [Law.ex_congr _ square, Law.ex_comm]
    refine Law.ex_le_const _ fun v => ?_
    rw [Law.ex_comm]
    refine (Law.ex_mono _ fun w =>
      (ex_literals_mul v w φ φ).trans_le (ex_mul_noisy_le (abs_correlation_le v w) range heavy)).trans ?_
    rw [Law.ex_const_mul]
    exact mul_le_mul_of_nonneg_left (ex_exp_correlation_le pos small long v) (sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg pos.le ((exp_pos _).le.trans heavy)) ((Law.ex_sq_le _ _).trans ?_)
  simp only [sq_abs]
  rw [Law.ex_sub_const_sq, Law.variance_eq, ex_literals_mean]
  linarith

/-- Whatever is done with the coins, if there are few outcomes then the sample gives nearly their true distribution. -/
theorem ex_literals_statDist [Finite Y] (pos : 0 < η) (small : η ≤ 1) (few : Nat.card Y / η ≤ exp Λ)
    (long : 16 * Λ ^ 2 / η ^ 4 ≤ Fintype.card ι') (K : (Fin ℓ → Bool) → Law Y) :
    ((unif (Literals ℓ ι')).ex fun ζ => statDist ((law (literals ζ)).bind K) ((unif _).bind K)) ≤ 3 / 2 * η := by
  have := Fintype.ofFinite Y
  set p := (unif _).bind K
  have deviation (y : Y) : ((unif (Literals ℓ ι')).ex fun ζ => |((law (literals ζ)).bind K).mass y - p.mass y|) ≤
      η * p.mass y + 2 * exp (-Λ) := by
    rcases le_total (exp (-Λ)) (p.mass y) with heavy | light
    · exact le_add_of_le_of_nonneg (ex_literals_deviation_le (φ := fun z => (K z).mass y) pos small long
        (fun z => ⟨Law.mass_nonneg _ _, Law.mass_le_one _ _⟩) heavy) (by positivity)
    · have mean : ((unif (Literals ℓ ι')).ex fun ζ => ((law (literals ζ)).bind K).mass y) = p.mass y :=
        ex_literals_mean fun z => (K z).mass y
      refine (Law.ex_mono _ fun ζ => abs_sub _ _).trans ?_
      simp only [abs_of_nonneg (Law.mass_nonneg _ _), Law.ex_add, Law.ex_const, mean]
      linarith [mul_nonneg pos.le (p.mass_nonneg y)]
  have total := sum_le_sum fun y (_ : y ∈ univ) => deviation y
  rw [sum_add_distrib, ← mul_sum, Law.sum_mass, sum_const, card_univ, nsmul_eq_mul] at total
  rw [div_le_iff₀ pos, ← div_le_iff₀' (exp_pos Λ), div_eq_mul_inv, ← exp_neg, Nat.card_eq_fintype_card] at few
  simp only [statDist_eq_half_sum, Law.ex_div_const, Law.ex_sum]
  linarith

/-- **Lemma 6.2.** Substituting `ρ(u)` for the group element and `ζ(v)` for the coins changes the distribution of a map
with few values only slightly, on average over `ρ` and `ζ`. -/
theorem ex_copyError_coins {ι G : Type} [Fintype ι] [AddCommGroup G] [Finite G] [Finite Y] (pos : 0 < η) (small : η ≤ 1)
    (few : Nat.card Y / η ≤ exp Λ) (longU : Nat.card Y / η ^ 2 ≤ 2 ^ Fintype.card ι)
    (longV : 16 * Λ ^ 2 / η ^ 4 ≤ Fintype.card ι') (g : G × (Fin ℓ → Bool) → Y) :
    ((unif (Literals ℓ ι' × Affine ι G)).ex fun σ => copyError g (Prod.map (affine σ.2) (literals σ.1))) ≤ 2 * η := by
  let halfway (ζ : Literals ℓ ι') : Law Y := (law (literals ζ)).bind fun z => law fun r => g (r, z)
  have coins : ((unif (Literals ℓ ι')).ex fun ζ => statDist (halfway ζ) (law g)) ≤ 3 / 2 * η := by
    rw [law_prod' g]
    exact ex_literals_statDist pos small few longV _
  have element (ζ : Literals ℓ ι') : ((unif (Affine ι G)).ex fun ρ =>
      statDist (law fun x => g (Prod.map (affine ρ) (literals ζ) x)) (halfway ζ)) ≤ η / 2 := by
    have swap : halfway ζ = (unif G).bind fun r => law fun v => g (r, literals ζ v) := by
      simpa only [halfway, law_bind, Law.bind_pure_comp, unif_map] using
        Law.bind_comm (unif (ι' → Bool)) (unif G) fun v r => .pure (g (r, literals ζ v))
    have copy (ρ : Affine ι G) : (law fun x => g (Prod.map (affine ρ) (literals ζ) x)) =
        (law (affine ρ)).bind fun r => law fun v => g (r, literals ζ v) := by
      simp only [law_prod, law_bind, Prod.map_apply]
    simp only [swap, copy]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ((Law.ex_sq_le _ _).trans ?_)
    refine (ex_affine_statDist_sq fun r => law fun v => g (r, literals ζ v)).trans ?_
    rw [div_le_iff₀ (by positivity)] at longU ⊢
    linarith
  unfold copyError
  refine (Law.ex_mono _ fun σ : Literals ℓ ι' × Affine ι G => statDist_triangle _ (halfway σ.1) _).trans ?_
  rw [ex_unif_pair]
  simp only [Law.ex_add, Law.ex_const]
  linarith [Law.ex_le_const (unif (Literals ℓ ι')) element]

end LowDegreeSharing
