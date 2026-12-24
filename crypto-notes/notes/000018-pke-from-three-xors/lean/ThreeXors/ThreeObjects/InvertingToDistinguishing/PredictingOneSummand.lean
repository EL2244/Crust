import ThreeXors.ThreeObjects.InvertingToDistinguishing.MomentsOfCombinedLists
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PotentialAndRounding

/-! # From a sum of outputs to one output (Lemma 15.14)

A predictor with correlation ε for a sum of c outputs gives a predictor with correlation about ε^(2/c) for one output.
The usual proof of this XOR lemma estimates an average from ε^(-2) samples, which is more than the inverter has. Here c
short lists of samples are combined in all ways, and the average prediction is rounded at random (`summandPredictor`).

This file joins the three steps of the proof: the two moments of `MomentsOfCombinedLists`, and the good pairs and the
rounding of `PotentialAndRounding`. Throughout, `l` gives the output at each hyperedge, `h` is the predictor for sums,
and `y` holds the lists. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace Prediction
open Pke Finset Classical

section
variable {X : Type} {c M E : ℕ} (l : X → F2) (h : (Fin c → X) → F2) (y : Fin c → Fin M → X)

/-- The paper's F, which is 1 on the tuples whose sum of outputs is predicted correctly, and -1 on the others. -/
def sumPredictedSign (p : Fin c → X) : ℝ := sg (h p + ∑ i, l (p i))

/-- The paper's ŵ(a), the real prediction of the output at `a` that `summandPredictor` rounds. -/
def averagePrediction (co : SummandCoins X c E) (a : X) : ℝ :=
  2 * (zeroPredictions h y (fun i j => l (y i j)) co a : ℝ) / (M : ℝ) ^ c - 1

/-- The sum of the outputs of the summands that are held fixed. The predictor does not know it. -/
def sumOfFixedOutputs (J : Fin c → F2) (i₀ : Fin c) (b : Fin c → X) : F2 :=
  ∑ i, if i ≠ i₀ ∧ J i = 1 then l (b i) else 0

variable (J : Fin c → F2) (i₀ : Fin c) (b : Fin c → X)

/-- ŵ(a) is the average sign of the predictions that the combinations make. -/
theorem averagePrediction_eq (M_pos : 0 < M) (σ : F2) (η : Fin E) (a : X) :
    averagePrediction l h y (J, i₀, b, σ, η) a = ((M : ℝ) ^ c)⁻¹ *
      ∑ j, sg (h (combinedTuple J i₀ b a y j) + (∑ i, if i = i₀ ∨ J i = 1 then 0 else l (y i (j i))) + σ) := by
  have count (bit : (Fin c → Fin M) → F2) :
      ((M : ℝ) ^ c)⁻¹ * ∑ j, sg (bit j) = 2 * (#{j | bit j = 0} : ℝ) / (M : ℝ) ^ c - 1 := by
    have sign (x : F2) : sg x = 2 * (if x = 0 then 1 else 0) - 1 := by unfold sg; split_ifs <;> norm_num
    simp only [sign, sum_sub_distrib, ← mul_sum, sum_boole]
    simp [field]
  rw [count]
  rfl

/-- The summands of a combination are those from the lists, the fixed ones, and the one to be predicted. -/
theorem sum_outputs_combinedTuple (a : X) (j : Fin c → Fin M) :
    ∑ i, l (combinedTuple J i₀ b a y j i) =
      (∑ i, if i = i₀ ∨ J i = 1 then 0 else l (y i (j i))) + sumOfFixedOutputs l J i₀ b + l a := by
  rw [← Fintype.sum_ite_eq' i₀ fun _ => l a, sumOfFixedOutputs, ← sum_add_distrib, ← sum_add_distrib]
  congr 1 with i
  by_cases target : i = i₀ <;> by_cases fixed : J i = 1 <;> simp [combinedTuple, target, fixed]

/-- The average w of the analysis, which depends on all the outputs, is the average prediction ŵ(a) that the predictor
can compute, times the sign of the true output at `a`, times a sign that does not depend on `a`. That last sign comes
from σ and the outputs of the fixed summands, so guessing σ sets it as we like. -/
theorem combinedAverage_eq_prediction (M_pos : 0 < M) (σ : F2) (η : Fin E) (a : X) :
    combinedAverage (sumPredictedSign l h) J i₀ y b a =
      sg (σ + sumOfFixedOutputs l J i₀ b) * (averagePrediction l h y (J, i₀, b, σ, η) a * sg (l a)) := by
  have regroup : ∀ guess listed fixed target σ : F2,
      guess + (listed + fixed + target) = σ + fixed + (guess + listed + σ + target) := by decide
  simp only [combinedAverage, averagePrediction_eq l h y J i₀ b M_pos, mul_sum, sum_mul]
  congr 1 with j
  rw [sumPredictedSign, sum_outputs_combinedTuple, regroup _ _ _ _ σ, sg_add, sg_add _ (l a)]
  ring

variable [Finite X] [Nonempty X] (R : ℕ) [NeZero R] {Λ : ℕ}

/-- `summandPredictor` rounds ŵ(a)/θ, where θ = 2Λ/2^η. -/
theorem ex_sg_summandPredictor (Λ_pos : 0 < Λ) (σ : F2) (η : Fin E) :
    ((unif (X × Fin R)).ex fun w =>
      sg (summandPredictor Λ h y (fun i j => l (y i j)) (J, i₀, b, σ, η) w.1 w.2 + l w.1)) =
    (unif X).ex fun a =>
      meanRoundedSign R (averagePrediction l h y (J, i₀, b, σ, η) a / (2 * Λ / 2 ^ η.1)) * sg (l a) := by
  have θ_pos : (0 : ℝ) < 2 * Λ / 2 ^ η.1 := by positivity
  simp only [ex_unif_pair, sg_add, meanRoundedSign, lt_div_iff₀' θ_pos, mul_comm _ (sg (l _)), Law.ex_const_mul]
  rfl

/-- **Step 3 of Lemma 15.14.** For a good pair (y, b), some sign σ and some scale η give the predictor correlation at
least 1/(32Λ). -/
theorem good_pair_predicts [NeZero E] {γ T : ℝ} (M_pos : 0 < M) (Λ_pos : 0 < Λ)
    (scales : 8 * Λ ≤ γ * 4 ^ E) (fine : 64 * Λ ≤ R) (T_le_one : T ^ 2 ≤ 1)
    (good : HasGoodPotential (unif X) Λ γ T (combinedAverage (sumPredictedSign l h) J i₀ y b)) :
    ∃ (σ : F2) (η : Fin E), 1 / (32 * Λ) ≤ (unif (X × Fin R)).ex fun w =>
      sg (summandPredictor Λ h y (fun i j => l (y i j)) (J, i₀, b, σ, η) w.1 w.2 + l w.1) := by
  have Λ_pos' : (0 : ℝ) < Λ := Nat.cast_pos.2 Λ_pos
  -- |T| is at least 2^-E, so one of the scales fits it.
  have large : 1 ≤ |T| * 2 ^ E := (one_le_sq_iff₀ (by positivity)).1 <|
    calc 1 ≤ γ / (8 * Λ) * 4 ^ E := by rwa [div_mul_eq_mul_div, one_le_div (by positivity)]
      _ ≤ T ^ 2 * 4 ^ E := by grw [good.not_small]
      _ = (|T| * 2 ^ E) ^ 2 := by rw [mul_pow, sq_abs, pow_right_comm]; norm_num
  have T_pos : 0 < |T| := pos_of_mul_pos_left (one_pos.trans_le large) (by positivity)
  obtain ⟨η, θ_lower, θ_upper⟩ := exists_rounding_scale Λ_pos' ((sq_le_one_iff_abs_le_one T).1 T_le_one) large
  -- Choose σ so that the unknown sign is that of T.
  obtain ⟨σ, aligned⟩ : ∃ σ, T * sg (σ + sumOfFixedOutputs l J i₀ b) = |T| := by
    obtain nonneg | nonpos := le_total 0 T
    · exact ⟨0 - sumOfFixedOutputs l J i₀ b, by rw [sub_add_cancel, abs_of_nonneg nonneg]; simp [sg]⟩
    · exact ⟨1 - sumOfFixedOutputs l J i₀ b, by rw [sub_add_cancel, abs_of_nonpos nonpos]; simp [sg]⟩
  -- Then the potential of the pair is that of the average prediction, with |T| for T.
  have potential : |T| ^ 2 / 4 ≤
      pairPotential (unif X) Λ |T| fun a => averagePrediction l h y (J, i₀, b, σ, η) a * sg (l a) := by
    simpa only [pairPotential, combinedAverage_eq_prediction l h y J i₀ b M_pos σ η, ← mul_assoc T, aligned,
      mul_pow (sg _), sq (sg _), sg_mul_self, one_mul, sq_abs] using good.potential
  refine ⟨σ, η, ?_⟩
  rw [ex_sg_summandPredictor l h y J i₀ b R Λ_pos]
  exact correlation_of_potential _ R _ l Λ_pos' T_pos (mod_cast fine) θ_lower θ_upper potential

end

/-- **Proof of Lemma 15.14:** two moments, good pairs, and rounding. -/
theorem xor_lemma_with_few_samples : XorLemmaWithFewSamples := by
  intro X _ _ c ρ E R _ _ _ l h ε ρ_pos ε_pos long scales fine predicts
  have M_pos : 0 < ρ ^ 2 := by positivity
  have sign (p : Fin c → X) : sumPredictedSign l h p * sumPredictedSign l h p = 1 := sg_mul_self _
  -- Step 1 chooses the fixed summands J and the summand i₀ to be predicted.
  obtain ⟨J, i₀, γ_large, first, second⟩ := two_moments_of_lists M_pos ε_pos
    (by rw [Nat.cast_pow, pow_right_comm, ← mul_pow]; exact one_lt_pow₀ long two_ne_zero) sign predicts
  set γ := overlapCorrelation (sumPredictedSign l h) J
  have γ_pos : 0 < γ := lt_of_lt_of_le (by positivity) γ_large
  set Λ : ℕ := 2 ^ c * ρ ^ 2 with Λ_eq
  have Λ_pos : 0 < Λ := by positivity
  simp only [Nat.cast_pow, show (2 ^ c * ρ ^ 2 : ℝ) = Λ from mod_cast Λ_eq.symm] at scales second ⊢
  -- By Step 2, many lists y form a good pair with many b.
  refine (many_good_pairs (unif X) (Nat.cast_pos.2 Λ_pos) γ_pos (meanGiven_sq_le_one sign J) (ex_meanGiven_sq _ J)
    first second).trans (Law.pr_mono _ fun y many => ?_)
  -- The other coins J, i₀, σ and η are guessed.
  let join : (Fin c → X) × ((Fin c → F2) × Fin c × F2 × Fin E) ≃ SummandCoins X c E :=
    { toFun := fun (b, J, i₀, σ, η) => (J, i₀, b, σ, η), invFun := fun (J, i₀, b, σ, η) => (b, J, i₀, σ, η) }
  have price : ε ^ 2 / (16 * Λ * 2 ^ c * c * E) ≤ γ / (8 * Λ) / Fintype.card ((Fin c → F2) × Fin c × F2 × Fin E) :=
    calc _ ≤ γ / (16 * Λ * 2 ^ c * c * E) := by gcongr
      _ = γ / (8 * Λ) / (2 ^ c * (c * (2 * E))) := by ring
      _ = _ := by simp
  refine price.trans (pr_good_by_guessing join (many.trans (Law.pr_mono _ fun b good => ?_)))
  -- By Step 3, some guess is right for each good pair.
  obtain ⟨σ, η, correlates⟩ := good_pair_predicts (E := E) l h y J i₀ b R M_pos Λ_pos (by grw [scales, γ_large]) fine
    (meanGiven_sq_le_one sign J b) good
  exact ⟨(J, i₀, σ, η), correlates⟩

end Prediction
