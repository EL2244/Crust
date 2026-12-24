import Shared.Complexity.PolyTime
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Efficient
import Shared.Cryptography.Noise.Sampling
import Shared.Probability.Gaussian.Modular
import Shared.Probability.Sampling
import WhiteBox.Definitions.Lattice

/-!
# Sampling the discrete Gaussian

The compiler has to draw its noise from fair coins. It picks `x` uniformly, and keeps it if `x²` coins of bias
`exp (-1 / 2t²)` all come up heads. That bias is computed from its Taylor series. The shared library's `PApprox` means
samplable to within `2 ^ (-k)` for any `k`.
-/

noncomputable section
namespace WhiteBox.Lattice
open Complexity Cryptography Finset

variable {α : Type} {e : α → Tree}

/-! ## Biased coins -/

/-- A coin can be tossed if its bias can be computed to any precision. -/
theorem papprox_bernoulliBit {p : α → ℝ} (nonneg : ∀ a, 0 ≤ p a) (r : α → ℕ → ℚ)
    (hr : BTime (ext e fun _ => ℕ) fun x => r x.1 x.2) (near : ∀ a k, |p a - r a k| ≤ 1 / 2 ^ (k + 1)) :
    PApprox e fun a => bernoulliBit (p a) := by
  -- The bias that is used is `|r|`, rounded up to `k + 1` binary places.
  obtain ⟨η, samplable, rounded⟩ := exists_samplable_rate hr.ratNum.natAbs hr.ratDen PTime.var.succ fun _ => Rat.den_pos _
  refine ⟨_, samplable, fun ⟨a, k⟩ => (Noise.close_bernoulliBit _ _).mono ?_⟩
  have value : ((r a k).num.natAbs / (r a k).den : ℝ) = |(r a k : ℝ)| := by simp [Rat.cast_def (K := ℝ) (r a k), abs_div]
  have half : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ, div_div]
  obtain ⟨low, high⟩ := rounded ⟨a, k⟩
  obtain ⟨below, above⟩ := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans (near a k))
  rw [abs_of_nonneg (nonneg a)] at below above
  dsimp only [Nat.succ_eq_add_one] at low high ⊢
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem papprox_bernoulliBit_exp {x : α → ℚ} (hx : BTime e x) (low : ∀ a, -(1 / 2) ≤ (x a : ℝ)) (high : ∀ a, (x a : ℝ) ≤ 0) :
    PApprox e fun a => bernoulliBit (Real.exp (x a)) := by
  refine papprox_bernoulliBit (fun _ => Real.exp_nonneg _) (fun a k => ∑ m ∈ range (k + 2), x a ^ m / (m.factorial : ℚ))
    (by ptime) fun a k => ?_
  have small : |(x a : ℝ)| ≤ 1 / 2 := abs_le.2 ⟨low a, by linarith [high a]⟩
  have factor : ((k + 2).succ / ((k + 2).factorial * (k + 2 : ℕ)) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.le_mul_of_pos_left (k + 2) (k + 2).factorial_pos
    exact_mod_cast (by omega : (k + 2).succ ≤ 2 * ((k + 2).factorial * (k + 2)))
  push_cast
  calc _ ≤ _ := Real.exp_bound (small.trans (by norm_num)) (k + 1).succ_pos
    _ ≤ (1 / 2) ^ (k + 2) * 2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) small _) factor (by positivity) (by positivity)
    _ = 1 / 2 ^ (k + 1) := by rw [pow_succ, one_div_pow]; ring

theorem papprox_bernoulliBit_pow {p : α → ℝ} {n : α → ℕ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∀ a, p a ≤ 1)
    (hp : PApprox e fun a => bernoulliBit (p a)) (hn : PTime e n) : PApprox e fun a => bernoulliBit (p a ^ n a) := by
  refine ((hp.iid (.fin hn)).map (f := fun _ c => if ∀ i, c i = 1 then (1 : F2) else 0) (by ptime)).congr fun a => ?_
  have one : (bernoulliBit (p a)).pr (· = 1) = p a := mass_bernoulliBit (h0 a) (h1 a) 1
  rw [Law.map_eq_bernoulliBit, Law.pr_congr _ (F := fun c => ∀ i, c i = 1) fun _ => by simp,
    Law.pr_iid_forall _ (· = 1), one, Fintype.card_fin]

/-! ## Rejection sampling -/

/-- An event of probability at least `1 / m` is unlikely to be missed in `m k` trials. -/
theorem one_sub_pow_mul_le {p : ℝ} {m : ℕ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (likely : 1 ≤ m * p) (k : ℕ) :
    (1 - p) ^ (m * k) ≤ 1 / 2 ^ k := by
  have half : (1 - p) ^ m ≤ 1 / 2 :=
    calc (1 - p) ^ m ≤ 1 / (1 + m * p) := (Real.one_sub_pow_le_inv h0 h1 m).trans_eq (one_div _).symm
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  rw [pow_mul, ← one_div_pow]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 h1) _) half _

/-- One can condition on an event of noticeable probability. -/
theorem papprox_cond {X : Type} [Coded X] [Inhabited X] {μ : α → Law X} {E : X → Prop} [DecidablePred E] {m : α → ℕ}
    (hμ : PApprox e μ) (hE : PDec (ext e fun _ => X) fun x => E x.2) (hm : PTime e m) (likely : ∀ a, 1 ≤ m a * (μ a).pr E) :
    PApprox e fun a => (μ a).cond E := by
  have trials : PApprox (ext e fun _ => ℕ) fun x =>
      ((μ x.1).iid (Fin (m x.1 * (x.2 + 1)))).map fun y => ((List.ofFn y).find? (E ·)).getD default := by ptime
  obtain ⟨ρ, hρ, close⟩ := trials.exists_sample (k := fun x => x.2 + 1) (by ptime)
  refine ⟨ρ, hρ, fun ⟨a, k⟩ => ((close _).trans (Law.close_iid_find? (μ a) E _ default)).mono ?_⟩
  have half : (1 : ℝ) / 2 ^ (k + 1) = 1 / 2 ^ k / 2 := by rw [pow_succ, div_div]
  dsimp only
  linarith [one_sub_pow_mul_le ((μ a).pr_nonneg E) ((μ a).pr_le_one E) (likely a) (k + 1)]

/-! ## The Gaussian -/

/-- A uniform integer between `-B` and `B`, with a bit that says whether to keep it. -/
def gaussianTrial (σ : ℝ) (B : ℕ) : Law (ℤ × F2) :=
  (unif (Fin (2 * B + 1))).bind fun i => (bernoulliBit (gaussianWeight σ (i.val - B : ℤ))).map fun keep => (i.val - B, keep)

theorem gaussianWeight_le_one (σ x : ℝ) : gaussianWeight σ x ≤ 1 :=
  Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity))

theorem ex_gaussianTrial (σ : ℝ) (B : ℕ) (φ : ℤ → ℝ) : ((gaussianTrial σ B).ex fun x => if x.2 = 1 then φ x.1 else 0) =
    (∑ x ∈ Icc (-B : ℤ) B, gaussianWeight σ x * φ x) / (2 * B + 1 : ℕ) := by
  have keep (x : ℝ) := ex_bernoulliBit (gaussianWeight_pos σ x).le (gaussianWeight_le_one σ x)
  simp only [gaussianTrial, Law.ex_bind, Law.ex_map, keep, ex_unif, Fintype.card_fin, ite_true, zero_ne_one, ite_false,
    mul_zero, add_zero]
  rw [Int.Icc_eq_finset_map, sum_map, show (B + 1 - -B : ℤ).toNat = 2 * B + 1 by omega, sum_range]
  simp [neg_add_eq_sub]

theorem pr_gaussianTrial (σ : ℝ) (B : ℕ) :
    (gaussianTrial σ B).pr (·.2 = 1) = (∑ x ∈ Icc (-B : ℤ) B, gaussianWeight σ x) / (2 * B + 1 : ℕ) := by
  simpa only [Law.pr_eq, mul_one] using ex_gaussianTrial σ B fun _ => 1

/-- The trial is kept at least when the integer is 0. -/
theorem gaussianTrial_likely (σ : ℝ) (B : ℕ) : 1 ≤ (2 * B + 1 : ℕ) * (gaussianTrial σ B).pr (·.2 = 1) := by
  rw [pr_gaussianTrial, mul_div_cancel₀ _ (by positivity)]
  simpa using single_le_sum (s := Icc (-B : ℤ) B) (fun x _ => (gaussianWeight_pos σ x).le) (a := 0) (by simp)

/-- The integers that are kept follow the Gaussian. -/
theorem truncatedGaussian_eq (σ : ℝ) (B : ℕ) :
    truncatedGaussian σ B = ((gaussianTrial σ B).cond (·.2 = 1)).map Prod.fst := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_map, Law.ex_cond (pos_of_mul_pos_right (one_pos.trans_le (gaussianTrial_likely σ B)) (by positivity)),
    ex_gaussianTrial, pr_gaussianTrial, div_div_div_cancel_right₀ (by positivity), ex_truncatedGaussian]

theorem papprox_gaussianWeight {t : α → ℕ} {x : α → ℤ} (ht : PTime e t) (hx : PTime e x) :
    PApprox e fun a => bernoulliBit (gaussianWeight (t a) (x a)) := by
  obtain ⟨base, time, value⟩ : ∃ base : α → ℚ, BTime e base ∧ ∀ a, (base a : ℝ) = -((t a ^ 2 : ℕ) : ℝ)⁻¹ / 2 :=
    ⟨_, (ht.powConst 2).btime.natCastRat.invRat.negRat.divRat (.const 2), fun a => by push_cast; rfl⟩
  have high (a : α) : (base a : ℝ) ≤ 0 := by linarith [value a, inv_nonneg.2 ((t a ^ 2).cast_nonneg (α := ℝ))]
  have low (a : α) : -(1 / 2) ≤ (base a : ℝ) := by linarith [value a, Nat.cast_inv_le_one (α := ℝ) (t a ^ 2)]
  refine (papprox_bernoulliBit_pow (fun _ => Real.exp_nonneg _) (fun a => Real.exp_le_one_iff.2 (high a))
    (papprox_bernoulliBit_exp time low high) (hx.natAbs.powConst 2)).congr fun a => congrArg bernoulliBit ?_
  rw [← Real.exp_nat_mul, gaussianWeight, value, Nat.cast_pow, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  exact congrArg Real.exp (by ring)

theorem papprox_truncatedGaussian {t B : α → ℕ} (ht : PTime e t) (hB : PTime e B) :
    PApprox e fun a => truncatedGaussian (t a) (B a) := by
  have trial : PApprox e fun a => gaussianTrial (t a) (B a) := by unfold gaussianTrial; ptime [papprox_gaussianWeight]
  have kept := papprox_cond (E := fun x : ℤ × F2 => x.2 = 1) (m := fun a => 2 * B a + 1) trial (by ptime) (by ptime)
    fun a => gaussianTrial_likely (t a) (B a)
  simp only [truncatedGaussian_eq]
  exact kept.map (f := fun _ => Prod.fst) PTime.var.fst

theorem mem_of_mem_support_truncatedGaussian {σ : ℝ} {B : ℕ} {x : ℤ} (mem : x ∈ (truncatedGaussian σ B).support) :
    x ∈ Icc (-B : ℤ) B := by
  have never : (truncatedGaussian σ B).pr (· ∉ Icc (-B : ℤ) B) = 0 := by
    rw [Law.pr_eq, ex_truncatedGaussian, sum_eq_zero fun x inside => by rw [ite_eq_right (not_not.2 inside), mul_zero], zero_div]
  exact not_not.1 (Law.pr_eq_zero_iff.1 never x mem)

/-- The paper's noise is small and can be sampled. -/
theorem isSmallNoise_gaussian : IsSmallNoise gaussianNoise where
  bounded := ⟨2, fun t x mem => by
    have := mem_Icc.1 (mem_of_mem_support_truncatedGaussian mem)
    omega⟩
  samplable := by
    obtain ⟨χ, hχ, close⟩ := (papprox_truncatedGaussian PTime.self (PTime.self.powConst 2)).exists_sample PTime.self
    exact ⟨χ, samplable_iff.2 hχ, Negligible.inv_two_pow.of_le
      (.of_forall fun t => (abs_of_nonneg (statDist_nonneg ..)).trans_le (close t).symm.statDist_le)⟩

end WhiteBox.Lattice
