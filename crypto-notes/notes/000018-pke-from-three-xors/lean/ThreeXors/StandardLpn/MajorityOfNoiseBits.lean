import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.ThreeObjects.InvertingToDistinguishing.VotingForKeyBits

/-! # A majority vote removes the noise

The majority of 2J + 1 independent noise bits is 1 with probability at most 2^-T under either of two conditions
(`voteSt`). The first suits a constant rate, and the second a low one.

The main theorem does not need this file. -/

open scoped Classical

noncomputable section
namespace Pke.GeneralProof
open Finset NoisyParity

/-- A noise bit is 1 with probability at most a/(b + 1). -/
theorem pr_lpn_noise_le_rate (a b : ℕ) : ((unif (Fin (b + 1))).pr fun ω => nz a ω = 1) ≤ a / ((b : ℝ) + 1) := by
  have cd : #{i : Fin (b + 1) | i.1 < a} ≤ a := Fin.card_filter_val_lt.trans_le (min_le_right ..)
  refine le_trans (Law.pr_mono (E' := fun ω => ω.1 < a) _ fun ω w => by_contra fun n => ?_) ?_
  · rw [nz, ite_eq_right n] at w
    exact zero_ne_one w
  · rw [pr_unif, Fintype.card_fin]
    push_cast
    exact div_le_div_of_nonneg_right (by exact_mod_cast cd) (by positivity)

/-- The vote fails with probability at most 2^-T if the bias 1 - 2a/(b + 1) is positive and J times its square is at
least 4T. This is the Chernoff bound. -/
theorem vote_bias {a b J T : ℕ} (h : 2 * a ≤ b) (hJ : 4 * T * (b + 1) ^ 2 ≤ J * (b + 1 - 2 * a) ^ 2) :
    MajorityRarelyErrs a b J T := by
  obtain ⟨d, hd⟩ : ∃ d, b + 1 = 2 * a + d := ⟨b + 1 - 2 * a, by omega⟩
  rw [show b + 1 - 2 * a = d by omega] at hJ
  have p : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hd' : (b : ℝ) + 1 = 2 * a + d := by exact_mod_cast hd
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- Each bit is 0 with probability at least 1/2 plus half the bias.
  have coin : 1 / 2 + d / (2 * ((b : ℝ) + 1)) ≤ (unif (Fin (b + 1))).pr fun ω => nz a ω = 0 := by
    have e : (a : ℝ) / ((b : ℝ) + 1) + d / (2 * ((b : ℝ) + 1)) = 1 / 2 := by field_simp; linarith
    have m : ((unif (Fin (b + 1))).pr fun ω => ¬nz a ω = 1) ≤ (unif (Fin (b + 1))).pr fun ω => nz a ω = 0 :=
      Law.pr_mono _ fun ω w => (F2.eq_zero_or_one _).resolve_right w
    rw [Law.pr_not] at m
    linarith [pr_lpn_noise_le_rate a b]
  -- Apply the Chernoff bound.
  have m := pr_majority_ne_le (ι := Fin (2 * J + 1)) (Ω := fun _ => Fin (b + 1)) (X := fun _ ω => nz a ω) (c := 0)
    (η := d / (2 * ((b : ℝ) + 1))) (by positivity) fun _ => coin
  rw [Fintype.card_fin] at m
  have l1 : d / (2 * ((b : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine le_trans (Law.pr_mono _ fun c hc => ?_)
    (m.trans ((Prediction.miss_pow_le_half_pow (pow_le_one₀ (by positivity) l1) ?_).trans_eq (one_div_pow ..)))
  · rw [majority, Fintype.card_fin, ite_eq_left (by omega)]
    exact one_ne_zero
  · have c : 4 * T * (b + 1) ^ 2 ≤ (2 * J + 1) * d ^ 2 := hJ.trans (Nat.mul_le_mul_right _ (by omega))
    have c' : (4 : ℝ) * T * ((b : ℝ) + 1) ^ 2 ≤ ((2 * J + 1 : ℕ) : ℝ) * d ^ 2 := by exact_mod_cast c
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) c'

/-- The vote fails with probability at most 2^-T if the rate is at most 2^-ζ, with ζ ≥ 4 and J ζ ≥ 4T. Give each error
the weight 2^ζ, and apply Markov's inequality to the product of the weights. -/
theorem vote_rate {a b J T ζ : ℕ} (h : a * 2 ^ ζ ≤ b + 1) (four : 4 ≤ ζ) (hJ : 4 * T ≤ J * ζ) :
    MajorityRarelyErrs a b J T := by
  let φ (ω : Fin (b + 1)) : ℝ := if nz a ω = 1 then 2 ^ ζ else 1
  have nonneg (ω) : 0 ≤ φ ω := by simp only [φ]; split_ifs <;> positivity
  -- The mean weight of one bit is at most 2.
  have factor : (unif (Fin (b + 1))).ex φ ≤ 2 := by
    refine le_trans (Law.ex_mono (ψ := fun ω => 1 + 2 ^ ζ * if nz a ω = 1 then 1 else 0) _ fun ω => ?_) ?_
    · simp only [φ]
      split_ifs <;> linarith
    · rw [Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq]
      have : (2 : ℝ) ^ ζ * (a / ((b : ℝ) + 1)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity), mul_comm]
        exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left (pr_lpn_noise_le_rate a b) (show (0 : ℝ) ≤ 2 ^ ζ by positivity)]
  -- So the mean product is at most 2^(2J + 1), while a failed vote has a product of at least 2^(ζ (J + 1)).
  have moment : ((unif (Fin (2 * J + 1) → Fin (b + 1))).ex fun ω => ∏ i, φ (ω i)) ≤ 2 ^ (2 * J + 1) := by
    rw [ex_unif_prod (Ω := fun _ : Fin (2 * J + 1) => Fin (b + 1)) fun _ => φ, prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) factor _
  calc _ ≤ (unif (Fin (2 * J + 1) → Fin (b + 1))).pr fun ω => (2 ^ ζ) ^ (J + 1) ≤ ∏ i, φ (ω i) := by
        refine Law.pr_mono _ fun ω hω => ?_
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_right₀ (one_le_pow₀ one_le_two) hω
    _ ≤ 2 ^ (2 * J + 1) / (2 ^ ζ) ^ (J + 1) :=
        (Law.pr_ge_le _ (fun ω => prod_nonneg fun i _ => nonneg (ω i)) (by positivity)).trans (by gcongr)
    _ ≤ 1 / 2 ^ T := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add, ← pow_mul]
        refine pow_le_pow_right₀ one_le_two ?_
        have := Nat.mul_le_mul_left J four
        rw [mul_add, mul_comm ζ J]
        omega

/-- Both conditions hold with the constant 4. -/
theorem voteSt : MajorityErrorBounds := ⟨4, fun _ _ _ _ => ⟨vote_bias, fun _ => vote_rate⟩⟩

end Pke.GeneralProof
