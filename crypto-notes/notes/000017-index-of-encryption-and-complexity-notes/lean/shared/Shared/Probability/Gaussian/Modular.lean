import Shared.Probability.Gaussian.Discrete
import Shared.Probability.Basic

/-!
# Gaussian errors modulo `q`

The laws `discreteGaussianMod` and `roundedGaussianMod` have the intended probabilities, and cutting off the tails changes
the discrete Gaussian very little.
-/

noncomputable section

open MeasureTheory Real

variable {q : ℕ} {p : ℤ → ℝ} {σ : ℝ}

/-- A sum over the integers may be taken class by class. -/
theorem Summable.sum_residues (hp : Summable p) (hq : 0 < q) : ∑ r ∈ Finset.range q, ∑' k : ℤ, p (r + q * k) = ∑' x, p x := by
  have hq' : (0 : ℤ) < q := by omega
  have each (r : ℕ) (hr : r ∈ Finset.range q) : ∑' k : ℤ, p (r + q * k) = ∑' x : ℤ, if (x % q).toNat = r then p x else 0 := by
    have inj : Function.Injective fun k : ℤ => r + q * k := fun _ _ e => mul_left_cancel₀ hq'.ne' (add_left_cancel e)
    refine (tsum_congr fun k => (ite_eq_left ?_).symm).trans (inj.tsum_eq (f := fun x : ℤ => if (x % q).toNat = r then p x else 0)
      fun x hx => ⟨x / q, ?_⟩)
    · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by simpa using hr), Int.toNat_natCast]
    · have e : (x % q).toNat = r := by_contra fun h => hx (ite_eq_right h)
      simp only [← e, Int.toNat_of_nonneg (Int.emod_nonneg x hq'.ne'), Int.emod_add_mul_ediv]
  rw [Finset.sum_congr rfl each, ← Summable.tsum_finsetSum fun _ _ => hp.ite _]
  refine tsum_congr fun x => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by have := Int.emod_lt_of_pos x hq'; omega))]

theorem Summable.mul_residue (hp : Summable p) (hq : 0 < q) (φ : ZMod q → ℝ) : Summable fun x : ℤ => p x * φ x := by
  have : NeZero q := ⟨hq.ne'⟩
  exact hp.mul_of_abs_le fun x => norm_le_pi_norm φ x

theorem lawMod_ex (hq : 0 < q) (h0 : ∀ x, 0 ≤ p x) (pos : 0 < ∑' x, p x) (φ : ZMod q → ℝ) :
    (lawMod q p).ex φ = (∑' x : ℤ, p x * φ x) / ∑' x, p x := by
  have hp : Summable p := by_contra fun h => pos.ne' (tsum_eq_zero_of_not_summable h)
  unfold lawMod
  dsimp only
  rw [dite_eq_left ⟨fun _ _ => div_nonneg (tsum_nonneg fun _ => h0 _) pos.le, by rw [← Finset.sum_div, hp.sum_residues hq, div_self pos.ne']⟩,
    ← (hp.mul_residue hq φ).sum_residues hq]
  change ∑ r ∈ Finset.range q, (∑' k : ℤ, p (r + q * k)) / (∑' x, p x) * φ r = _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [tsum_mul_right, div_mul_eq_mul_div]

theorem hasSum_lawMod (hq : 0 < q) (h0 : ∀ x, 0 ≤ p x) (hp : HasSum p 1) (φ : ZMod q → ℝ) :
    HasSum (fun x : ℤ => p x * φ x) ((lawMod q p).ex φ) := by
  rw [lawMod_ex hq h0 (hp.tsum_eq ▸ one_pos), hp.tsum_eq, div_one]
  exact (hp.summable.mul_residue hq φ).hasSum

/-! ## The discrete Gaussian -/

theorem hasSum_discreteGaussianMod (hq : 0 < q) (hσ : 0 < σ) (φ : ZMod q → ℝ) :
    HasSum (fun x : ℤ => discreteGaussianMass σ x * φ x) ((discreteGaussianMod q σ).ex φ) :=
  hasSum_lawMod hq (fun x => (discreteGaussianMass_pos hσ x).le) (hasSum_discreteGaussianMass hσ) φ

theorem pr_discreteGaussianMod (hq : 0 < q) (hσ : 0 < σ) (E : ZMod q → Prop) [DecidablePred E] :
    (discreteGaussianMod q σ).pr E = ∑' x : ℤ, if E x then discreteGaussianMass σ x else 0 := by
  rw [Law.pr_eq, ← (hasSum_discreteGaussianMod hq hσ _).tsum_eq]
  simp only [mul_ite, mul_one, mul_zero]

theorem mass_discreteGaussianMod (hq : 0 < q) (hσ : 0 < σ) (a : ZMod q) :
    (discreteGaussianMod q σ).mass a = ∑' x : ℤ, if (x : ZMod q) = a then discreteGaussianMass σ x else 0 :=
  pr_discreteGaussianMod hq hσ _

/-- An event that only large integers satisfy is rare. -/
theorem pr_discreteGaussianMod_le (hq : 0 < q) (hσ : 0 < σ) {B : ℝ} (hB : 0 ≤ B) {E : ZMod q → Prop}
    (large : ∀ x : ℤ, E x → B ≤ |(x : ℝ)|) : (discreteGaussianMod q σ).pr E ≤ 2 * gaussianWeight σ B := by
  classical
  have summable := (hasSum_discreteGaussianMass hσ).summable
  rw [pr_discreteGaussianMod hq hσ]
  refine (Summable.tsum_le_tsum (fun x => ?_) (summable.ite _) (summable.ite _)).trans (discreteGaussianMass_tail hσ hB)
  by_cases h : E x
  · rw [ite_eq_left h, ite_eq_left (large x h)]
  · rw [ite_eq_right h]
    split_ifs
    exacts [(discreteGaussianMass_pos hσ x).le, le_rfl]

theorem ex_truncatedGaussian (σ : ℝ) (B : ℕ) (φ : ℤ → ℝ) : (truncatedGaussian σ B).ex φ =
    (∑ x ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ x * φ x) / ∑ x ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ x := by
  change ∑ x ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ x / (∑ k ∈ Finset.Icc (-B : ℤ) B, gaussianWeight σ k) * φ x = _
  simp only [Finset.sum_div, div_mul_eq_mul_div]

/-- Cutting the discrete Gaussian at `±B` moves it by no more than the mass of its tails. -/
theorem close_truncatedGaussian (hq : 0 < q) (hσ : 0 < σ) (B : ℕ) :
    Close (2 * gaussianWeight σ (B + 1)) (discreteGaussianMod q σ) ((truncatedGaussian σ B).map Int.cast) := by
  classical
  have summable := (hasSum_discreteGaussianMass hσ).summable
  have oneSided (E : ZMod q → Prop) : (discreteGaussianMod q σ).pr E ≤
      ((truncatedGaussian σ B).map Int.cast).pr E + 2 * gaussianWeight σ (B + 1) := by
    have middle : HasSum (fun x : ℤ => if x ∈ Finset.Icc (-B : ℤ) B ∧ E x then discreteGaussianMass σ x else 0) _ :=
      hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-B : ℤ) B) fun _ h => ite_eq_right fun k => h k.1
    rw [pr_discreteGaussianMod hq hσ]
    refine (hasSum_le (fun x => ?_) (summable.ite _).hasSum (middle.add (summable.ite _).hasSum)).trans
      (add_le_add ?_ (discreteGaussianMass_tail hσ (by positivity)))
    · have pos := discreteGaussianMass_pos hσ x
      have cover : x ∈ Finset.Icc (-B : ℤ) B ∨ (B + 1 : ℝ) ≤ |(x : ℝ)| :=
        (le_or_gt |x| B).imp (fun h => Finset.mem_Icc.2 (abs_le.1 h)) fun h => by exact_mod_cast Int.add_one_le_of_lt h
      split_ifs <;> first | linarith | tauto
    · rw [Law.pr_map, Law.pr_eq, ex_truncatedGaussian, Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      by_cases h : E x
      · rw [ite_eq_left ⟨hx, h⟩, ite_eq_left h, mul_one]
        exact div_le_div_of_nonneg_left (exp_pos _).le (Finset.sum_pos (fun _ _ => exp_pos _) ⟨x, hx⟩)
          ((summable_gaussianWeight hσ).sum_le_tsum _ fun _ _ => (exp_pos _).le)
      · simp [h]
  intro E
  have other := oneSided (¬E ·)
  rw [Law.pr_not, Law.pr_not] at other
  exact abs_le.2 ⟨by linarith, by linarith [oneSided E]⟩

/-! ## The rounded Gaussian -/

/-- The mean of a bounded function of a variable with countably many values. -/
theorem MeasureTheory.hasSum_measureReal_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ] {X : α → β} (hX : Measurable X) {φ : β → ℝ} {C : ℝ}
    (bound : ∀ b, |φ b| ≤ C) : HasSum (fun b => μ.real {a | X a = b} * φ b) (∫ a, φ (X a) ∂μ) := by
  have int : Integrable φ (μ.map X) := .of_bound Measurable.of_discrete.aestronglyMeasurable C (ae_of_all _ bound)
  have h := hasSum_integral_iUnion (μ := μ.map X) (s := fun b : β => {b}) (fun b => measurableSet_singleton b)
    (fun _ _ ne => Set.disjoint_singleton.2 ne) int.integrableOn
  rw [Set.iUnion_of_singleton, Measure.restrict_univ, integral_map hX.aemeasurable int.1] at h
  refine h.congr_fun fun b => ?_
  rw [integral_singleton, map_measureReal_apply hX (measurableSet_singleton b)]
  rfl

theorem hasSum_roundedGaussianMass (σ : ℝ) : HasSum (roundedGaussianMass σ) 1 :=
  ((hasSum_measureReal_mul (μ := stdNormal) (X := fun z => round (σ * z)) (φ := fun _ => 1) (by fun_prop)
    fun _ => le_rfl).congr_fun fun _ => (mul_one _).symm).congr_value (by simp)

theorem roundedGaussianMass_eq (hσ : 0 < σ) (x : ℤ) :
    roundedGaussianMass σ x = normalCDF ((x + 1 / 2) / σ) - normalCDF ((x - 1 / 2) / σ) := by
  rw [← stdNormal_real_Ico (div_le_div_of_nonneg_right (by linarith) hσ.le)]
  refine congrArg stdNormal.real (Set.ext fun z => ?_)
  simp only [Set.mem_ofPred_eq, round_eq, Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hσ, lt_div_iff₀ hσ]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

theorem ex_roundedGaussianMod (hq : 0 < q) (σ : ℝ) (φ : ZMod q → ℝ) :
    (roundedGaussianMod q σ).ex φ = ∫ z, φ (round (σ * z) : ℤ) ∂stdNormal := by
  have : NeZero q := ⟨hq.ne'⟩
  exact (hasSum_lawMod hq (fun _ => measureReal_nonneg) (hasSum_roundedGaussianMass σ) φ).unique
    (hasSum_measureReal_mul (X := fun z => round (σ * z)) (φ := fun x : ℤ => φ x) (by fun_prop) fun x => norm_le_pi_norm φ x)

theorem pr_roundedGaussianMod (hq : 0 < q) (σ : ℝ) (E : ZMod q → Prop) :
    (roundedGaussianMod q σ).pr E = stdNormal.real {z | E (round (σ * z) : ℤ)} := by
  classical
  have rounding : Measurable fun z => round (σ * z) := by fun_prop
  rw [Law.pr_eq, ex_roundedGaussianMod hq]
  exact integral_ite_one (rounding (t := {x : ℤ | E x}) trivial)
