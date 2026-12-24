import GowersFour.Converse
import Shared.Probability.Concentration.Hoeffding
import Shared.LinearAlgebra.GrowthTactic
/-!
# The exponent is at least 8 (Section 4)

A function of modulus 1 on `𝔽_pⁿ` has `U⁴` norm at least `p ^ (-n/16)`. There are so few cubics that a random choice of
signs has correlation hardly more than `p ^ (-n/2)` with any of them.
-/

noncomputable section

open BigOperators Law Real ComplexConjugate

namespace GowersFour

variable {p n : ℕ} [Fact p.Prime] {G A : Type} [AddCommGroup G] [AddCommGroup A]

/-- There are few polynomials, because a function is determined by its value at 0 and its derivatives along the axes. -/
theorem card_annihilated_le [Finite A] (d : ℕ) :
    Nat.card {P : (Fin n → ZMod p) → A // Annihilated d P} ≤ Nat.card A ^ (n + 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, pow_one]
    exact Nat.card_le_card_of_injective (fun _ => 0) fun P Q _ => Subtype.ext (funext fun x => (P.2 x).trans (Q.2 x).symm)
  | succ d ih =>
    let e := Pi.basisFun (ZMod p) (Fin n)
    let Polynomials (d : ℕ) := {P : (Fin n → ZMod p) → A // Annihilated d P}
    let data (P : Polynomials (d + 1)) : A × (Fin n → Polynomials d) := (P.1 0, fun i => ⟨∂ (e i) P.1, P.2 _⟩)
    have determined : Function.Injective data := fun ⟨P, _⟩ ⟨Q, _⟩ same => Subtype.ext <| funext fun x => by
      let steps : AddSubmonoid (Fin n → ZMod p) :=
        { carrier := {h | ∀ y, P y = Q y → P (y + h) = Q (y + h)}
          zero_mem' := by simp
          add_mem' := fun hu hv y hy => by rw [← add_assoc]; exact hv _ (hu y hy) }
      have axis (i) : e i ∈ steps := fun y hy => by
        simpa only [data, fwdDiff, hy, sub_left_inj] using congrArg (fun t => (t.2 i).1 y) same
      have all : x ∈ steps := by
        rw [← e.sum_repr x]
        exact sum_mem fun i _ => by rw [smul_eq_val_smul]; exact nsmul_mem (axis i) _
      simpa only [zero_add] using all 0 (congrArg (·.1) same)
    refine (Nat.card_le_card_of_injective data determined).trans ?_
    rw [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, pow_succ, pow_mul, pow_succ']
    exact Nat.mul_le_mul (Nat.le_self_pow (by positivity) _) (Nat.pow_le_pow_left ih n)

variable [Fintype G]

/-- The direction `h₁ = 0` alone contributes this much to the norm. -/
theorem inv_card_le_gowersNorm {f : G → ℂ} (unit : ∀ x, ‖f x‖ = 1) : 1 / Nat.card G ≤ gowersNorm 4 f ^ 16 := by
  have trivial : Δ 0 f = fun _ => 1 := funext fun x => by simp [Δ, Complex.mul_conj, ← Complex.sq_norm, unit]
  refine le_of_eq_of_le ?_ (((unif G).mass_mul_le_ex (fun _ => pow_nonneg (gowersNorm_nonneg _ _) _) 0).trans
    ((ex_unif_eq_expect _).trans (gowersNorm_succ 2 f).symm).le)
  rw [trivial, mass_unif', gowersNorm_pow]
  simp [meanDerivative, Δ]

/-- Random signs correlate with no member of a small family, by Hoeffding's inequality for the real and imaginary
parts. -/
theorem exists_uncorrelated {ι : Type} [Finite ι] {g : ι → G → ℂ} (bounded : ∀ i, OneBounded (g i)) {t : ℝ} (ht : 0 ≤ t)
    (few : 4 * Nat.card ι < exp (Nat.card G * t ^ 2 / 2)) :
    ∃ f : G → ℂ, (∀ x, ‖f x‖ = 1) ∧ ∀ i, correlation f (g i) < 2 * t := by
  have := Fintype.ofFinite ι
  simp only [Nat.card_eq_fintype_card] at few
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let part (j : ι × Bool) (x : G) := if j.2 then (conj (g j.1 x)).re else (conj (g j.1 x)).im
  have unit (b) : |sign b| = 1 := by cases b <;> simp [sign]
  have small (j x) : |part j x| ≤ 1 := by
    simp only [part]
    split_ifs
    exacts [(Complex.abs_re_le_norm _).trans ((bounded _).conj x), (Complex.abs_im_le_norm _).trans ((bounded _).conj x)]
  have rare (j) := hoeffding_centered_abs (μ := fun _ : G => unif Bool) (S := .univ) (X := fun x b => sign b * part j x)
    (c := fun _ => 1) (v := Fintype.card G) (by simp [ex_unif_bool, sign]) (by simp [abs_mul, unit, small]) (by simp)
    (mul_nonneg ht pos.le)
  obtain ⟨s, good⟩ := exists_forall_not _ <| (Finset.sum_le_sum (s := .univ) fun j _ => rare j).trans_lt <| by
    rw [show (t * Fintype.card G) ^ 2 / (2 * Fintype.card G) = Fintype.card G * t ^ 2 / 2 by field_simp]
    refine lt_of_eq_of_lt ?_ ((div_lt_one (exp_pos _)).2 few)
    simp only [exp_neg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨fun x => sign (s x), fun x => by simp [unit], fun i => ?_⟩
  rw [correlation, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_lt_iff₀ pos, mul_assoc, two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact add_lt_add (not_le.1 (good (i, true))) (not_le.1 (good (i, false)))

variable (p) in
/-- The counterexample, against cubics with values in `ℤ/q` for any `q`. -/
theorem exists_counterexample (q : ℕ) [NeZero q] {C : ℝ} (hC : C < 8) :
    ∃ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ), 0 < δ ∧ δ ≤ 1 / 2 ∧ OneBounded f ∧ δ ≤ gowersNorm 4 f ∧
      ∀ P : (Fin n → ZMod p) → ZMod q, Annihilated 4 P → (correlation f fun x => ω (P x)) < δ ^ C := by
  have eventually {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
      ∀ᶠ n : ℕ in Filter.atTop, exp (-(a * n)) ≤ 1 / 2 ∧ log 4 + ((n : ℝ) + 1) ^ 4 * b < exp (c * n) / 8 := by growth
  have logp := log_pos (one_lt_prime (p := p))
  obtain ⟨n, small, few⟩ := (eventually (a := log p / 16) (c := log p * (1 - C / 8)) (log q) (by linarith)
    (mul_pos logp (by linarith))).exists
  have size : Nat.card (Fin n → ZMod p) = exp (log p * n) := by
    rw [card_eq_rpow (p := p), Module.finrank_fin_fun, rpow_def_of_pos prime_pos]
  obtain ⟨f, unit, uncorrelated⟩ := exists_uncorrelated (t := exp (-(log p / 16 * n)) ^ C / 2)
    (fun P : {P : (Fin n → ZMod p) → ZMod q // Annihilated 4 P} => oneBounded_phase P.1) (by positivity) <| by
      refine lt_of_le_of_lt ?_ ((exp_lt_exp.2 few).trans_eq (congrArg exp ?_))
      · rw [exp_add, exp_log four_pos, show ((n : ℝ) + 1) ^ 4 = ((n + 1) ^ 4 : ℕ) by push_cast; rfl, exp_nat_mul,
          exp_log (Nat.cast_pos.2 (NeZero.pos q))]
        have := card_annihilated_le (p := p) (n := n) (A := ZMod q) 4
        rw [Nat.card_eq_fintype_card (α := ZMod q), ZMod.card] at this
        exact_mod_cast Nat.mul_le_mul_left 4 this
      · rw [size, ← exp_mul,
          show log p * (1 - C / 8) * n = log p * n + (2 : ℕ) * (-(log p / 16 * n) * C) by push_cast; ring,
          exp_add, exp_nat_mul]
        ring
  refine ⟨n, _, f, exp_pos _, small, fun x => (unit x).le, ?_, fun P hP => by linarith [uncorrelated ⟨P, hP⟩]⟩
  refine le_of_pow_le_pow_left₀ (n := 16) (by omega) (gowersNorm_nonneg _ _)
    (le_of_eq_of_le ?_ (inv_card_le_gowersNorm unit))
  rw [size, one_div, ← exp_neg, ← exp_nat_mul]
  exact congrArg exp (by push_cast; ring)

/-- Theorem 1.1(a) fails for every exponent below 8. -/
theorem exponent_at_least_eight (p : ℕ) [Fact p.Prime] {C : ℝ} (hC : C < 8) :
    ∃ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ), 0 < δ ∧ δ ≤ 1 / 2 ∧ OneBounded f ∧ δ ≤ gowersNorm 4 f ∧
      ∀ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 → (correlation f fun x => ω (P.eval x)) < δ ^ C := by
  obtain ⟨n, δ, f, pos, small, bounded, large, none⟩ := exists_counterexample p p hC
  exact ⟨n, δ, f, pos, small, bounded, large, fun P cubic => none _ (annihilated_eval cubic)⟩

/-- Up to a constant, a non-classical cubic on `𝔽₂ⁿ` takes its values in `(1/8)ℤ/ℤ`. -/
theorem IsNonclassicalCubic.eighths {P : (Fin n → ZMod 2) → UnitAddCircle} (h : IsNonclassicalCubic P)
    (x : Fin n → ZMod 2) : ∃ k : ZMod 8, ZMod.toAddCircle k = P x - P 0 := by
  have torsion : 8 • (P x - P 0) = 0 := by
    rw [← h x x x x x]
    simp only [fwdDiff, ZModModule.add_self x, zero_add]
    abel
  obtain ⟨k, -, hk⟩ := (AddCircle.nsmul_eq_zero_iff (by norm_num)).1 torsion
  exact ⟨k, by rw [← hk, ZMod.toAddCircle_natCast, mul_one]⟩

/-- Theorem 1.1(b) also fails for every exponent below 8. -/
theorem exponent_at_least_eight_two {C : ℝ} (hC : C < 8) :
    ∃ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod 2) → ℂ), 0 < δ ∧ δ ≤ 1 / 2 ∧ OneBounded f ∧ δ ≤ gowersNorm 4 f ∧
      ∀ P, IsNonclassicalCubic P → (correlation f fun x => (P x).toCircle) < δ ^ C := by
  obtain ⟨n, δ, f, pos, small, bounded, large, none⟩ := exists_counterexample 2 8 hC
  refine ⟨n, δ, f, pos, small, bounded, large, fun P cubic => ?_⟩
  choose k hk using cubic.eighths
  refine lt_of_eq_of_lt ?_ (none k fun a b c d x => ?_)
  · have phase (x) : ω (k x) = (P x).toCircle * conj ((P 0).toCircle : ℂ) := by rw [← toCircle_sub, ← hk]; rfl
    simp only [correlation, phase, map_mul, Complex.conj_conj, ← mul_assoc, ← Finset.expect_mul, norm_mul,
      Circle.norm_coe, mul_one]
  · rw [← ZMod.toAddCircle_eq_zero, ← cubic a b c d x]
    simp only [fwdDiff, map_sub, hk, sub_sub_sub_cancel_right]

end GowersFour
