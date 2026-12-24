import Vrf.Math.Info.Tails
import Vrf.Math.Info.Entropy
/-! # Links to Mathlib's objects, cases that meet the bounds, and controls -/
noncomputable section
namespace Vrf.Math.Info.Witness
open Finset Real LowerBounds.Entropy MeasureTheory
open scoped Classical

/-- The divergence is Mathlib's, and `AC` is absolute continuity. -/
theorem kl_pin {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : (AC (fun a => P.real {a}) (fun a => Q.real {a}) ↔ P ≪ Q) ∧
    (P ≪ Q → kl (fun a => P.real {a}) (fun a => Q.real {a}) = (InformationTheory.klDiv P Q).toReal) := by
  have pos (R : Measure α) [IsProbabilityMeasure R] (a) : 0 < R.real {a} ↔ R {a} ≠ 0 := by
    rw [lt_iff_le_and_ne, and_iff_right measureReal_nonneg, ne_comm, Ne, measureReal_eq_zero_iff]
  refine ⟨⟨fun h => .mk fun s _ hs => ?_, fun h a => by simp only [pos]; exact mt fun k => h k⟩, fun h => ?_⟩
  · rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff s.to_countable]
    exact fun a ha => by_contra fun k => (pos Q a).1 (h a ((pos P a).2 k)) (measure_mono_null (Set.singleton_subset_iff.2 ha) hs)
  · rw [InformationTheory.toReal_klDiv_of_measure_eq h (by simp), integral_fintype .of_finite]
    refine sum_congr rfl fun a _ => ?_
    by_cases z : P {a} = 0; · simp [Measure.real, z]
    have e := Measure.setLIntegral_rnDeriv h {a}
    rw [lintegral_singleton] at e
    have q : Q.real {a} ≠ 0 := ((pos Q a).2 (mt (fun k => h k) z)).ne'
    have : P.real {a} = (P.rnDeriv Q a).toReal * Q.real {a} := by rw [Measure.real, ← e, ENNReal.toReal_mul]; rfl
    rw [smul_eq_mul, llr, div_eq_of_eq_mul q this]
/-- The weights `piW` are those of Mathlib's product measure, `prob` is the measure of an event and `ex` the integral. -/
theorem product_pin {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, Fintype (Y i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSingletonClass (Y i)] (P : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)] :
    (∀ i, IsProb fun y => (P i).real {y}) ∧ (∀ E, prob (piW fun i y => (P i).real {y}) E = (Measure.pi P).real {x | E x}) ∧
    ∀ f, ex (fun i y => (P i).real {y}) f = ∫ x, f x ∂Measure.pi P := by
  have one (x) : piW (fun i y => (P i).real {y}) x = (Measure.pi P).real {x} := by
    rw [Measure.real, ← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]; rfl
  refine ⟨fun i => ⟨fun _ => measureReal_nonneg, by simp⟩, fun E => ?_, fun f => ?_⟩
  · simp only [prob, one]; rw [← sum_filter, sum_measureReal_singleton]; simp
  · rw [integral_fintype .of_finite]; simp only [ex, one, smul_eq_mul]

/-- The number of heads among n fair coins has differences at most 1 and mean n/2, and passes the mean by n/2 with chance
`2^-n`, where `mcdiarmid` gives `exp(-n/2)`. The constant 3 in place of 2 would fail. -/
theorem heads (n : ℕ) (hn : 0 < n) : let w : Fin n → Bool → ℝ := fun _ _ => 1 / 2
    let f : (Fin n → Bool) → ℝ := fun x => ∑ i, if x i then 1 else 0
    (∀ i, IsProb (w i)) ∧ (∀ x i y, f (Function.update x i y) - f x ≤ 1) ∧ ex w f = n / 2 ∧
      prob (piW w) (fun x => ex w f + n / 2 ≤ f x) = (1 / 2) ^ n ∧ exp (-(2 * (n / 2 : ℝ) ^ 2 / n)) < 1 ∧
      exp (-(3 * (n / 2 : ℝ) ^ 2 / n)) < (1 / 2) ^ n := by
  intro w f
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw (i) : IsProb (w i) := ⟨fun _ => by norm_num, by simp [w]⟩
  have mean : ex w f = n / 2 := by
    have one (i) : ex w (fun x => if x i then 1 else 0) = 1 / 2 := by
      rw [← ex_part hw {i}, ← ex_const hw (1 / 2)]; congr 1; funext x; rw [part_singleton hw]; simp [w]
    rw [ex_sum]; simp only [one]; simp [div_eq_mul_inv]
  refine ⟨hw, fun x i y => ?_, mean, ?_, exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity)), ?_⟩
  · rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    split_ifs <;> norm_num
  · have : ∀ x, (n : ℝ) / 2 + n / 2 ≤ f x ↔ x = fun _ => true := fun x => ⟨fun h => funext fun i => by_contra fun k => by
      have := sum_lt_sum (s := univ) (f := fun i => if x i then (1 : ℝ) else 0) (g := fun _ => 1)
        (fun j _ => by split_ifs <;> norm_num) ⟨i, mem_univ _, by simp [k]⟩
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      linarith, fun h => by simp [f, h]⟩
    simp only [mean, this]; rw [prob_eq]; simp [piW, w]
  · rw [show -(3 * (n / 2 : ℝ) ^ 2 / n) = n * (-(3 / 4)) by field_simp; ring, exp_nat_mul]
    refine pow_lt_pow_left₀ ?_ (exp_pos _).le hn.ne'
    rw [← lt_log_iff_exp_lt (by norm_num), one_div, log_inv]; linarith [log_two_lt_d9]

/-- `dv` is met at `f = ln(p/q)` if both laws are positive. -/
theorem dv_meets {α : Type} [Fintype α] {p q : α → ℝ} (hp : IsProb p) (p0 : ∀ a, 0 < p a) (q0 : ∀ a, 0 < q a) :
    AC p q ∧ ∑ a, p a * log (p a / q a) = kl p q + log (∑ a, q a * exp (log (p a / q a))) := by
  refine ⟨fun a _ => q0 a, ?_⟩
  simp [exp_log (div_pos (p0 _) (q0 _)), mul_div_cancel₀ _ (q0 _).ne', hp.sum_one, kl]
/-- A sure head against a fair coin has divergence ln 2, and `pinsker` gives 1/2. The constant 3 in place of 2 would fail. -/
theorem head_fair : let p : Bool → ℝ := fun b => if b then 1 else 0; let q : Bool → ℝ := fun _ => 1 / 2
    IsProb p ∧ IsProb q ∧ AC p q ∧ kl p q = log 2 ∧ ∑ x, p x * p x - ∑ x, q x * p x = 1 / 2 ∧ log 2 < 3 * (1 / 2) ^ 2 :=
  ⟨⟨fun b => by cases b <;> simp, by simp⟩, ⟨fun _ => by norm_num, by simp⟩, fun _ _ => by norm_num, by simp [kl], by norm_num,
    by linarith [log_two_lt_d9]⟩
/-- Control: a sure head against a sure tail is outside `AC`, its sum `kl` is zero, and both `dv` and `pinsker` fail. -/
theorem ac_needed : let p : Bool → ℝ := fun b => if b then 1 else 0; let q : Bool → ℝ := fun b => if b then 0 else 1
    IsProb p ∧ IsProb q ∧ ¬AC p q ∧ kl p q + log (∑ a, q a * exp (p a)) < ∑ a, p a * p a ∧
      kl p q < 2 * (∑ x, p x * p x - ∑ x, q x * p x) ^ 2 :=
  ⟨⟨fun b => by cases b <;> simp, by simp⟩, ⟨fun b => by cases b <;> simp, by simp⟩, fun h => by simpa using h true,
    by simp [kl], by simp [kl]⟩
/-- Let X leave the guess with chance η, and then be uniform on the N other values. Its entropy is η ln N + h(η), where `fano`
gives η ln(N + 1) + h(η). -/
theorem fano_near (N : ℕ) (hN : 0 < N) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    let w : Option (Fin N) → ℝ := fun o => if o = none then 1 - η else η / N
    IsProb w ∧ prob w (fun o => none ≠ o) = η ∧ Hc w id (fun _ => ()) = η * log N + binEntropy η ∧
      Fintype.card (Option (Fin N)) = N + 1 := by
  intro w
  have n0 : (N : ℝ) ≠ 0 := by positivity
  have hw : IsProb w := ⟨fun o => by simp only [w]; split_ifs <;> [linarith; positivity], by
    simp [w, Fintype.sum_option, mul_div_cancel₀ _ n0]⟩
  refine ⟨hw, by simp [prob, w, Fintype.sum_option, mul_div_cancel₀ _ n0], ?_, by simp⟩
  have a (o) : pa w (fun o => (id o, ())) o = w o := by simp [pa, mass, sum_filter]
  have b (o) : pa w (fun _ => ()) o = 1 := by simp [pa, mass, hw.sum_one]
  simp only [Hc_eq_sum, a, b, Fintype.sum_option, binEntropy, log_inv]
  rcases h0.eq_or_lt with rfl | h
  · simp [w]
  · simp [w, log_div h.ne' n0]; field_simp; ring
end Vrf.Math.Info.Witness
