import ConstantDepthEncryption.Background.Circuits
import ConstantDepthEncryption.Security.Correlation
import Shared.Complexity.Boolean.Smolensky

/-!
# A circuit of AC⁰[p] cannot count modulo `q`

By the approximation of Razborov and Smolensky (Lemma 7.2, from the shared library) the circuit is nearly a polynomial of low
degree, and by Theorem 7.3 such a polynomial is nearly uncorrelated with the count. This stays true if the inputs of the circuit
are themselves polynomials of low degree.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Finset

variable {ι : Type} [Fintype ι] {p q : ℕ} {ε : ℝ}

/-- The correlation of the function `y` with counting modulo `q`. -/
def correlation (q : ℕ) (y : (ι → Bool) → ℝ) : ℝ := ‖(unif (ι → Bool)).cex fun v => wave q v * y v‖

theorem correlation_sub_le (y y' : (ι → Bool) → ℝ) :
    (correlation q fun v => y v - y' v) ≤ correlation q y + correlation q y' := by
  simp only [correlation, Complex.ofReal_sub, mul_sub, Law.cex_sub]
  exact norm_sub_le _ _

theorem correlation_le_of_small {y : (ι → Bool) → ℝ} (small : ∀ v, |y v| ≤ ε) : correlation q y ≤ ε :=
  (Law.norm_cex_le _ _).trans (Law.ex_le_const _ fun v => by simpa [wave, Circle.norm_coe] using small v)

/-- Coins do not help. -/
theorem correlation_mean_le {Ω : Type} (coins : Law Ω) {y : Ω → (ι → Bool) → ℝ}
    (each : ∀ ω ∈ coins.support, correlation q (y ω) ≤ ε) : (correlation q fun v => coins.ex (y · v)) ≤ ε := by
  simp only [correlation, ← Law.cex_ofReal, ← Law.cex_const_mul]
  rw [Law.cex_comm]
  exact (Law.norm_cex_le _ _).trans (Law.ex_le_const_support _ each)

/-- Whatever the other bits are, one of the four settings of two bits makes the count divisible by `q`. -/
theorem quarter_le_pr_dvd (hq : q = 2 ∨ q = 3) : 1 / 4 ≤ (unif (ι → Bool)).pr fun v => q ∣ #{i | v i} := by
  classical
  rcases subsingleton_or_nontrivial ι with few | many
  · refine le_trans ?_ (Law.mass_le_pr _ (a := fun _ => false) (by simp))
    have := Fintype.card_le_one_iff_subsingleton.2 few
    rw [mass_unif, Fintype.card_fun, Fintype.card_bool]
    interval_cases Fintype.card ι <;> norm_num
  obtain ⟨i, j, ne⟩ := exists_pair_ne ι
  have count (v : ι → Bool) (a b : Bool) :
      #{k | Function.update (Function.update v i a) j b k} = b.toNat + (a.toNat + #{k ∈ (univ.erase j).erase i | v k}) := by
    rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_erase.2 ⟨ne, mem_univ i⟩)]
    refine congrArg₂ _ (by cases b <;> simp) (congrArg₂ _ (by cases a <;> simp [ne]) (sum_congr rfl fun k hk => ?_))
    simp_all
  rw [unif_fun, Law.pr_eq, Law.ex_pi_update _ j, Law.ex_pi_update _ i]
  refine Law.const_le_ex _ fun v => ?_
  simp only [ex_unif_bool, count, Bool.toNat_true, Bool.toNat_false]
  split_ifs <;> first | (exfalso; rcases hq with rfl | rfl <;> omega) | norm_num

/-- A function that is `y₀` when `q` divides the count, and 0 otherwise, is well correlated with it. -/
theorem abs_le_four_mul_correlation (hq : q = 2 ∨ q = 3) (y₀ : ℝ) :
    |y₀| ≤ 4 * correlation q fun v : ι → Bool => if q ∣ #{i | v i} then y₀ else 0 := by
  have flat (v : ι → Bool) :
      wave q v * (if q ∣ #{i | v i} then y₀ else 0 : ℝ) = (if q ∣ #{i | v i} then y₀ else 0 : ℝ) := by
    split_ifs with dvd
    · obtain ⟨k, eq⟩ := dvd
      have whole : (#{i | v i} / q : ℝ) = (k : ℤ) := by simp [eq, show q ≠ 0 by omega]
      rw [wave, whole, Real.fourierChar_apply', Circle.exp_two_pi_mul_int, Circle.coe_one, one_mul]
    · simp
  rw [correlation, Law.cex_congr _ flat, Law.cex_ofReal, Law.ex_ite, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Law.pr_nonneg _ _)]
  linarith [mul_le_mul_of_nonneg_right (quarter_le_pr_dvd (ι := ι) hq) (abs_nonneg y₀)]

variable [Fact p.Prime]

/-- In a field of `p ^ s` elements, the test whether an affine function equals a constant has degree `s (p - 1)`. It is a product,
over the `s` coordinates, of terms `1 - (affine form) ^ (p - 1)`. -/
theorem degreeModLE_eq_const {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] {f : (ι → Bool) → F}
    (affine : HasCubeDegreeLE f 1) (c : F) : DegreeModLE p (fun v => c = f v) (Module.finrank (ZMod p) F * (p - 1)) := by
  obtain ⟨a, b, eq⟩ := hasDegreeLEIn_one_iff.1 ((HasDegreeLEIn.const c).sub affine)
  let basis := Module.finBasis (ZMod p) F
  have coordinate k : HasCubeDegreeLE (fun v => basis.coord k (c - f v)) 1 := by
    simp only [eq, map_add, map_sum]
    exact .add (.sum fun i _ => hasCubeDegreeLE_comp_apply (fun x => basis.coord k (a i * if x then 1 else 0)) i) (.const _)
  have fermat (z : ZMod p) : 1 - z ^ (p - 1) = if z = 0 then 1 else 0 := by
    rw [ZMod.pow_card_sub_one]
    by_cases zero : z = 0 <;> simp [zero]
  refine ((HasDegreeLEIn.prod (I := univ) fun k _ => (HasDegreeLEIn.const 1).sub ((coordinate k).pow (p - 1))).mono
    (by simp)).congr fun v => ?_
  simp only [fermat, prod_boole, mem_univ, forall_const, basis.forall_coord_eq_zero_iff, sub_eq_zero, decide_eq_true_eq]

/-- The largest correlation with counting `k` bits that a circuit of depth `d` with `2 ^ R` gates can have, on inputs of degree
`e`. -/
def circuitCorrelation (p k e d R : ℕ) : ℝ := p * correlationBound p k (e * (3 * (p - 1) * R) ^ d) / 2 + 1 / 4 ^ R

/-- **A small circuit of AC⁰[p], whose inputs have low degree in `v`, knows almost nothing about `|v|` modulo `q`.** -/
theorem circuit_cannot_count {X : Type} [Bits X] {test : X → Bool} {R d e : ℕ} (pos : 0 < R)
    (small : HasCircuit (.andOrMod p) test (2 ^ R) d) {input : (ι → Bool) → X}
    (degree : ∀ j, DegreeModLE p (fun v => toBits (input v) j) e) :
    (correlation (hardModulus p) fun v => if test (input v) then 1 else 0) ≤ circuitCorrelation p (Fintype.card ι) e d R := by
  obtain ⟨E, circuit, computes⟩ := hasCircuit_bool_iff.1 small
  obtain ⟨polynomials, lowDegree, error⟩ := circuit.razborov_smolensky (t := 3 * R) (by omega)
  let y (f : (Idx X → Bool) → Bool) (v : ι → Bool) : ℝ := if f (toBits (input v)) then 1 else 0
  have uncorrelated : (correlation (hardModulus p) fun v => polynomials.ex (y · v)) ≤
      p * correlationBound p (Fintype.card ι) (e * (3 * (p - 1) * R) ^ d) / 2 := correlation_mean_le _ fun f mem => by
    have := correlation_bound ((lowDegree f mem).comp degree)
    rw [show ((p - 1) * (3 * R)) ^ d * e = e * (3 * (p - 1) * R) ^ d by ring] at this
    simpa only [correlation, y, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using this
  have close v : |polynomials.ex (y · v) - y E v| ≤ 1 / 4 ^ R :=
    calc _ = |polynomials.ex (y · v) - polynomials.ex fun _ => y E v| := by rw [Law.ex_const]
      _ ≤ polynomials.pr fun f => f (toBits (input v)) ≠ E (toBits (input v)) :=
          Law.abs_ex_sub_le _ fun f => by simp only [y]; split_ifs <;> simp_all
      _ ≤ 2 ^ R / p ^ (3 * R) := by simpa using error (toBits (input v))
      _ ≤ 2 ^ R / 2 ^ (3 * R) := by gcongr; exact_mod_cast (Fact.out : p.Prime).two_le
      _ = 1 / 4 ^ R := by rw [pow_mul, ← div_pow, ← one_div_pow]; norm_num
  have := (correlation_sub_le _ _).trans (add_le_add uncorrelated (correlation_le_of_small close))
  simpa only [sub_sub_cancel, y, computes, circuitCorrelation] using this

end ConstantDepthEncryption
