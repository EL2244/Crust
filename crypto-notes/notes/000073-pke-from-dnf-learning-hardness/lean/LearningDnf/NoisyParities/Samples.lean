import Foundations.Prob.Characters
import LearningDnf.NoisyParities.Projection
import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps

/-! # Projected examples of a formula are noisy parities

With luck the projection keeps the one Fourier coefficient that Jackson's lemma provides, and no other. Then the points have
become uniform and the errors have become independent noise. If the labels are coin tosses, nothing is left at all. -/

noncomputable section
namespace LearningDnf.NoisyParities
open Pke Finset Distinguishers
open NoisyParity (nz)

variable {N b k L : ℕ}

/-- A uniform point, labelled with its parity under the secret σ, plus noise of rate t/(b + 1), plus a constant c. -/
def noisyParity (t : Fin (b + 1)) (σ : V N) (c : F2) (p : V N × Fin (b + 1)) : Example N := (p.1, p.1 ⬝ᵥ σ + nz t p.2 + c)

theorem ex_sign_noise (t : Fin (b + 1)) : ((unif (Fin (b + 1))).ex fun e => F2.sign (nz t e)) =
    1 - 2 * (t.val / (b + 1 : ℝ)) := by
  have one (e : Fin (b + 1)) : nz t e = 1 ↔ e.val < t.val := by unfold nz; split_ifs with h <;> simp only [h] <;> decide
  simp only [Law.ex_sign, one]
  rw [pr_unif, Fin.card_filter_val_lt, min_eq_right t.2.le]
  simp

theorem bias_noisyParity (t : Fin (b + 1)) (σ : V N) (c : F2) (a : Example N) : bias (law (noisyParity t σ c)) a =
    (if a.1 + a.2 • σ = 0 then 1 else 0) * (unif (Fin (b + 1))).ex fun e => F2.sign (a.2 * (c + nz t e)) := by
  have split (p) : chi a (noisyParity t σ c p) = F2.sign ((a.1 + a.2 • σ) ⬝ᵥ p.1) * F2.sign (a.2 * (c + nz t p.2)) := by
    simp only [chi_apply, parity, noisyParity, ← F2.sign_add, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm σ]
    congr 1
    ring
  rw [← ex_sign_dotProduct, ← Law.ex_prod_mul]
  simp only [bias, law, Law.ex_map, split, ex_unif_pair]
  rfl

theorem bias_noisyParity_secret (t : Fin (b + 1)) (σ : V N) (c : F2) :
    bias (law (noisyParity t σ c)) (σ, 1) = F2.sign c * (1 - 2 * (t.val / (b + 1 : ℝ))) := by
  simp only [bias_noisyParity, one_smul, LinearBits.add_self σ, ite_true, one_mul, F2.sign_add, Law.ex_const_mul, ex_sign_noise]

theorem bias_noisyParity_other (t : Fin (b + 1)) (σ : V N) (c : F2) (a : Example N) (nonzero : a ≠ 0) (other : a ≠ (σ, 1)) :
    bias (law (noisyParity t σ c)) a = 0 := by
  rw [bias_noisyParity, ite_eq_right, zero_mul]
  rcases F2.eq_zero_or_one a.2 with h | h <;> rw [h]
  · exact fun e => nonzero (Prod.ext (by simpa using e) h)
  · rw [one_smul, ← LinearBits.add_self σ, add_left_inj]
    exact fun e => other (Prod.ext e h)

/-- The noise rate t/(b + 1) has a bias of at least 1/(2N + 1). -/
def Biased (N : ℕ) (t : Fin (b + 1)) : Prop := b + 1 ≤ (b + 1 - 2 * t.val) * (2 * N + 1)

/-- Rounding a correlation to a sign and a noise rate. -/
theorem exists_rate (b : ℕ) {β : ℝ} (large : 1 / (2 * N + 1) ≤ |β|) (le_one : |β| ≤ 1) : ∃ (t : Fin (b + 1)) (c : F2),
    Biased N t ∧ |β - F2.sign c * (1 - 2 * (t.val / (b + 1 : ℝ)))| ≤ 2 / (b + 1) := by
  obtain ⟨c, sign⟩ : ∃ c : F2, β = F2.sign c * |β| := (le_total 0 β).elim
    (fun h => ⟨0, by rw [F2.sign_zero, one_mul, abs_of_nonneg h]⟩) fun h => ⟨1, by rw [F2.sign_one, abs_of_nonpos h]; ring⟩
  generalize |β| = θ at large le_one sign
  have M_pos : (0 : ℝ) < b + 1 := by positivity
  have θ_pos : 0 < θ := lt_of_lt_of_le (by positivity) large
  obtain ⟨t, below, above⟩ : ∃ t : ℕ, t ≤ (b + 1) * ((1 - θ) / 2) ∧ (b + 1) * ((1 - θ) / 2) < t + 1 :=
    ⟨_, Nat.floor_le (mul_nonneg M_pos.le (by linarith)), Nat.lt_floor_add_one _⟩
  have half : 2 * t < b + 1 := by exact_mod_cast (by nlinarith : (2 * t : ℝ) < b + 1)
  refine ⟨⟨t, by omega⟩, c, ?_, ?_⟩
  · have scaled := (div_le_iff₀ (by positivity)).1 large
    have real : (b + 1 : ℝ) ≤ (b + 1 - 2 * t) * (2 * N + 1) := le_trans (by nlinarith)
      (mul_le_mul_of_nonneg_right (by linarith : (b + 1) * θ ≤ b + 1 - 2 * t) (by positivity))
    refine (Nat.cast_le (α := ℝ)).1 ?_
    rw [Nat.cast_mul, Nat.cast_sub half.le]
    push_cast
    exact real
  · have gap : θ - (1 - 2 * (t / (b + 1 : ℝ))) = ((b + 1) * θ - (b + 1) + 2 * t) / (b + 1) := by field_simp; ring
    rw [sign, ← mul_sub, abs_mul, F2.abs_sign, one_mul, gap, abs_div, abs_of_pos M_pos]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) M_pos.le

/-- For every formula there are a secret and a noise rate with the following property. With probability 2^-(k+1), the
projection turns true examples into noisy parities and turns examples with random labels into uniform strings, up to
distance δ. -/
theorem projection_works {B : ℕ} {δ : ℝ} (d : HardLabels (IsDnf N) L) (smooth : d.Smooth B) (pos : 0 < δ)
    (fine : (2 / (b + 1)) ^ 2 ≤ δ ^ 2 / 2) (many : 16 * B ≤ δ ^ 2 * 2 ^ k) (ω : d.Ω) :
    ∃ (t : Fin (b + 1)) (c : F2) (σ : V N), Biased N t ∧ 1 / 2 ^ k / 2 ≤ (unif (Fin k → Example N)).pr fun u =>
      Close δ (law (project u (trueExample d ω))) (law (noisyParity t σ c)) ∧
      Close δ (law (project u (tossedExample d ω))) (unif _) := by
  obtain ⟨σ, heavy⟩ := exists_correlated_parity (d.mem ω) (law (d.point ω))
  have nonzero : ((σ, 1) : Example N) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  obtain ⟨t, c, biased, rounded⟩ := exists_rate (N := N) b (β := bias (law (trueExample d ω)) (σ, 1))
    (by simpa only [bias, law, Law.ex_map, chi_apply, parity, trueExample, one_mul, F2.sign_add] using heavy)
    (by simpa [bias] using (law (trueExample d ω)).abs_ex_sub_const_le (φ := chi (σ, 1)) (b := 0) (c := 1) fun w => by
          rw [sub_zero, chi_apply, F2.abs_sign])
  have true_far := pr_survives_and_far_le (k := k) (X := trueExample d ω) nonzero pos (bias_noisyParity_other t σ c)
    (by rw [bias_noisyParity_secret, ← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) rounded 2).trans fine)
    (sum_sq_bias_le (B := B) fun x => by simpa only [pr_law, trueExample] using smooth ω x)
  have unbiased : bias (law (tossedExample d ω)) (σ, 1) = 0 := by
    simp [bias, law, -unif_map, ex_unif_pair, ex_unif_F2, chi_apply, parity, tossedExample, F2.sign_add, F2.sign_one]
  have tossed_far := pr_survives_and_far_le (k := k) (X := tossedExample d ω) (ν := unif _) nonzero pos
    (fun a ha _ => (ex_chi a).trans (ite_eq_right ha))
    (by rw [unbiased, bias, ex_chi, ite_eq_right nonzero, sub_self, zero_pow two_ne_zero]; positivity)
    (sum_sq_bias_le (B := B) fun x => by
      simpa only [pr_law, tossedExample, pr_unif_fst fun ξ => d.point ω ξ = x] using smooth ω x)
  have rare : 2 * B * (1 / 4 ^ k) / (δ ^ 2 / 2) ≤ 1 / 2 ^ k / 4 := calc
    _ = 16 * B / (δ ^ 2 * 2 ^ k) * (1 / 2 ^ k / 4) := by
      rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 many)
  refine ⟨t, c, σ, biased, ?_⟩
  have cover (P Q : (Fin k → Example N) → Prop) : 1 / 2 ^ k ≤ (unif _).pr (fun u => P u ∧ Q u) +
      ((unif _).pr (fun u => Survives (σ, 1) u ∧ ¬P u) + (unif _).pr fun u => Survives (σ, 1) u ∧ ¬Q u) := by
    rw [← pr_survives nonzero]
    exact le_trans (Law.pr_mono _ fun u h => by tauto) ((Law.pr_or_le ..).trans (add_le_add le_rfl (Law.pr_or_le ..)))
  linarith [cover (fun u => Close δ (law (project u (trueExample d ω))) (law (noisyParity t σ c)))
    fun u => Close δ (law (project u (tossedExample d ω))) (unif _)]

end LearningDnf.NoisyParities
