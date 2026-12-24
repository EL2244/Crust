import LatticeGap.Statements
import LatticeGap.Gaussian.Floor
import LatticeGap.Scheme.Basic
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Hoeffding
/-!
# Decryption works (Proposition 8.2)

The term `rᵀAs` cancels, and what Alice examines is `μ / 2` plus the error `(⟨e, r⟩ - ⟨s, f⟩) / q + o`. By Chebyshev's
inequality one exchange votes wrongly with probability at most `1/4`, and Hoeffding's inequality does the rest.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Finset Matrix MeasureTheory Real

variable {n q : ℕ}

/-- The inner product of two vectors of noise, over the integers. -/
def intDot (u v : Vec n q) : ℤ := ∑ i, (u i).valMinAbs * (v i).valMinAbs

private theorem integral_le_of_le_quadratic {f : ℝ → ℝ} (a b c : ℝ) (nonneg : ∀ z, 0 ≤ f z)
    (h : ∀ z, f z ≤ a * z ^ 2 + b * z + c) : ∫ z, f z ∂stdNormal ≤ a + c := by
  have h₁ : Integrable (fun z => a * z ^ 2) stdNormal := by integrable_by_growth
  have h₂ : Integrable (fun z => b * z) stdNormal := by integrable_by_growth
  have h₃ : Integrable (fun z => a * z ^ 2 + b * z) stdNormal := h₁.add h₂
  refine (integral_mono_of_nonneg (g := fun z => a * z ^ 2 + b * z + c) (.of_forall nonneg)
    (h₃.add (integrable_const c)) (.of_forall h)).trans_eq ?_
  rw [integral_add h₃ (integrable_const c), integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_sq_stdNormal, integral_id_stdNormal]
  simp

variable [NeZero q]

/-- Taking the integer part hardly increases the second moment of a Gaussian. -/
theorem ex_valMinAbs_sq_le {w : ℝ} (hw : 0 ≤ w) :
    ((floorGaussian q 0 w).ex fun x => (x.valMinAbs : ℝ) ^ 2) ≤ 1.01 * (w / √(2 * π)) ^ 2 + 101 := by
  rw [ex_floorGaussian 0 hw]
  generalize w / √(2 * π) = σ
  refine integral_le_of_le_quadratic _ 0 _ (fun _ => sq_nonneg _) fun z => ?_
  rw [zero_add]
  have smaller : ((⌊σ * z⌋ : ZMod q).valMinAbs : ℝ) ^ 2 ≤ (⌊σ * z⌋ : ℝ) ^ 2 := mod_cast Int.natAbs_le_iff_sq_le.1
    (ZMod.natAbs_min_of_le_div_two q _ ⌊σ * z⌋ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _))
  have fraction : (σ * z - ⌊σ * z⌋) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.2 (Int.floor_le _)) (by linarith [Int.lt_floor_add_one (σ * z)])
  linarith [sq_nonneg (σ * z / 10 + 10 * (σ * z - ⌊σ * z⌋))]

omit [NeZero q] in
/-- The means of the two inner products cancel, and their variances add up. -/
theorem ex_intDot_sub_sq_le (χ : Law (ZMod q)) :
    ((χ.iid (Fin (side n))).ex fun e => (χ.iid _).ex fun s => (χ.iid (Fin (side n))).ex fun f => (χ.iid _).ex fun r =>
      (intDot e r - intDot s f : ℝ) ^ 2) ≤ 2 * side n * (χ.ex fun x => (x.valMinAbs : ℝ) ^ 2) ^ 2 := by
  set ν := χ.iid (Fin (side n))
  have variance : ((ν.prod ν).variance fun p => intDot p.1 p.2) ≤
      side n * (χ.ex fun x => (x.valMinAbs : ℝ) ^ 2) ^ 2 := by
    have sum := Law.variance_pi_sum (fun _ : Fin (side n) => χ.prod χ) univ
      fun _ p => (p.1.valMinAbs * p.2.valMinAbs : ℝ)
    rw [Law.pi_prod, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    simp only [intDot, Int.cast_sum, Int.cast_mul]
    refine sum.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Law.variance_eq]
    refine (sub_le_self _ (sq_nonneg _)).trans_eq ?_
    simp only [Law.ex_prod, mul_pow, Law.ex_const_mul, Law.ex_mul_const]
    exact (sq _).symm
  simp only [Law.variance_eq, Law.ex_prod] at variance
  simp only [sub_sq, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_mul_const]
  linarith

/-- The vote is right if the error is less than `1/4 - 1/512`. -/
theorem votesOne_iff (A : Mat n q) (e s f r : Vec n q) (μ : F2) {o : ℝ}
    (small : |(intDot e r - intDot s f) / q + o| < 127 / 512) :
    votesOne s (f + Aᵀ *ᵥ r) (⌊256 * (((e + A *ᵥ s) ⬝ᵥ r).val / q + μ.val / 2) + 256 * o⌋ : ℤ) ↔ μ = 1 := by
  have hq : (0 : ℝ) < q := mod_cast NeZero.pos q
  obtain ⟨i, cancel⟩ : (q : ℤ) ∣ ((e + A *ᵥ s) ⬝ᵥ r).val - (s ⬝ᵥ (f + Aᵀ *ᵥ r)).val - (intDot e r - intDot s f) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have cast (u v : Vec n q) : (intDot u v : ZMod q) = u ⬝ᵥ v := by simp [intDot, dotProduct]
    simp [cast, add_dotProduct, dotProduct_add, dotProduct_mulVec, vecMul_transpose]
  simp only [votesOne, decide_eq_true_eq]
  generalize ((e + A *ᵥ s) ⬝ᵥ r).val = a, (s ⬝ᵥ (f + Aᵀ *ᵥ r)).val = b at cancel ⊢
  have cancel : (a / q - b / q - (intDot e r - intDot s f) / q : ℝ) = i := by
    rw [← sub_div, ← sub_div, div_eq_iff hq.ne', mul_comm]
    exact_mod_cast cancel
  have lower := Int.floor_le (256 * (a / q + μ.val / 2) + 256 * o)
  have upper := Int.lt_floor_add_one (256 * (a / q + μ.val / 2) + 256 * o)
  generalize ⌊256 * (a / q + μ.val / 2) + 256 * o⌋ = c at lower upper ⊢
  have byte : (((c : ZMod 256).val : ℤ) : ℝ) = c - 256 * (c / 256 : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]
    simp
  generalize (c : ZMod 256).val = v, c / 256 = j at byte ⊢
  -- Up to an integer `m`, the phase is within `1/4` of `μ / 2`.
  generalize hφ : ((v + 1 / 2) / 256 - b / q : ℚ) = φ
  obtain ⟨m, near⟩ : ∃ m : ℤ, |Int.fract φ - μ.val / 2 - m| < 1 / 4 := by
    refine ⟨i - j - ⌊φ⌋, (Rat.cast_lt (K := ℝ)).1 ?_⟩
    have value := congrArg ((↑) : ℚ → ℝ) hφ
    rw [Int.fract]
    generalize μ.val = bit at lower upper
    push_cast at value byte ⊢
    rw [abs_lt] at small ⊢
    constructor <;> linarith [small.1, small.2]
  obtain ⟨_, _⟩ := abs_lt.1 near
  have := Int.fract_nonneg φ
  have := Int.fract_lt_one φ
  have whole : (m : ℚ) ≤ -1 ∨ (m : ℚ) = 0 ∨ 1 ≤ (m : ℚ) := mod_cast (by omega : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m)
  obtain ⟨zero, val⟩ | ⟨one, val⟩ := (by decide : ∀ μ : F2, μ ≠ 1 ∧ μ.val = 0 ∨ μ = 1 ∧ μ.val = 1) μ
  · have val : (μ.val : ℚ) = 0 := mod_cast val
    exact iff_of_false (fun ⟨_, _⟩ => by rcases whole with _ | _ | _ <;> linarith) zero
  · have val : (μ.val : ℚ) = 1 := mod_cast val
    exact iff_of_true (by rcases whole with _ | _ | _ <;> constructor <;> linarith) one

/-- Chebyshev's inequality for the noise on the message. -/
theorem pr_votesOne_wrong_le (A : Mat n q) (e s f r : Vec n q) (μ : F2) {w : ℝ} (hw : 0 ≤ w) :
    ((floorGaussian 256 (256 * (((e + A *ᵥ s) ⬝ᵥ r).val / q + μ.val / 2)) (256 * w)).pr fun c =>
      ¬(votesOne s (f + Aᵀ *ᵥ r) c ↔ μ = 1)) ≤
      (512 / 127) ^ 2 * (w / √(2 * π)) ^ 2 + (512 / 127) ^ 2 * ((intDot e r - intDot s f : ℝ) ^ 2 / q ^ 2) := by
  have right := @votesOne_iff n q _ A e s f r μ
  rw [Law.pr_eq, ex_floorGaussian _ (by positivity), mul_div_assoc, ← div_pow _ (q : ℝ)]
  generalize w / √(2 * π) = β, (intDot e r - intDot s f : ℝ) / q = N at right ⊢
  refine integral_le_of_le_quadratic _ ((512 / 127) ^ 2 * 2 * N * β) _ (fun _ => by positivity) fun z => ?_
  rw [mul_assoc 256 β]
  rcases lt_or_ge |N + β * z| (127 / 512) with small | large
  · rw [ite_eq_right (not_not.2 (right small))]
    linarith [sq_nonneg (N + β * z)]
  · have := (pow_le_pow_left₀ (by norm_num) large 2).trans_eq (sq_abs _)
    split_ifs <;> linarith

/-- One exchange votes wrongly with probability at most `1/4`. -/
theorem pr_exchange_wrong_le : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (A : Mat n q.val) (μ : F2),
    (((alice A).bind fun key => (bob A key.1 μ).map fun c => votesOne key.2 c.1 c.2).pr fun vote => ¬(vote ↔ μ = 1)) ≤
      1 / 4 := by
  have small : ∀ᶠ n : ℕ in atTop, 400 ≤ √(2 * side n : ℝ) := by unfold side; growth
  have large : ∀ᶠ n : ℕ in atTop, 100000 * √(2 * side n : ℝ) ≤ 2 ^ n := by unfold side; growth
  filter_upwards [small, large] with n small large q A μ
  have hq : (0 : ℝ) < q.val := mod_cast NeZero.pos _
  have large : 100000 * √(2 * side n : ℝ) ≤ q.val := large.trans (mod_cast q.lower)
  have hw := width_nonneg n q.val
  have variance : (width n q.val / √(2 * π)) ^ 2 = 0.12 / √(2 * side n : ℝ) * q.val := by
    have := pi_pos
    rw [width, div_pow, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity), sq_sqrt (by positivity),
      ← rpow_natCast, ← rpow_mul (by positivity), show (-1 / 4 * (2 : ℕ) : ℝ) = -(1 / 2) by norm_num,
      rpow_neg (by positivity), ← sqrt_eq_rpow]
    field_simp
  have products := ex_intDot_sub_sq_le (n := n) (floorGaussian q.val 0 (width n q.val))
  have moment := ex_valMinAbs_sq_le (q := q.val) hw
  have nonneg := (floorGaussian q.val 0 (width n q.val)).ex_nonneg _ fun x => sq_nonneg (x.valMinAbs : ℝ)
  rw [← sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * side n)] at products
  generalize √(2 * side n : ℝ) = root at small large variance products
  have pos : 0 < root := by linarith
  have moment : _ ≤ 1.02 * (0.12 / root * q.val) := moment.trans <| by
    rw [variance, div_mul_comm]
    linarith [(le_div_iff₀ pos).2 large]
  have products : _ / (q.val : ℝ) ^ 2 ≤ (1.02 * 0.12) ^ 2 := (div_le_iff₀ (by positivity)).2 <| products.trans <|
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg moment 2) (sq_nonneg _)).trans_eq (by field_simp)
  have message : (width n q.val / √q.val / √(2 * π)) ^ 2 ≤ 0.0003 := by
    rw [div_right_comm, div_pow, variance, sq_sqrt hq.le, mul_div_cancel_right₀ _ hq.ne', div_le_iff₀ pos]
    linarith
  simp only [alice, bob, Law.pr_bind, Law.pr_map, Law.ex_bind, Law.ex_map]
  refine (Law.ex_mono _ fun e => Law.ex_mono _ fun s => Law.ex_mono _ fun f => Law.ex_mono _ fun r =>
    pr_votesOne_wrong_le A e s f r μ (w := width n q.val / √q.val) (by positivity)).trans ?_
  simp only [noise, Law.ex_add, Law.ex_const, Law.ex_const_mul, Law.ex_div_const]
  linarith

/-- **Theorem 1.1, correctness.** -/
theorem scheme_is_correct : SchemeIsCorrect := by
  filter_upwards [pr_exchange_wrong_le] with n exchange P ℓ μ
  simp only [scheme, Encryption.error, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun q => Law.ex_le_const _ fun A => ?_
  have majority := Law.hoeffding_majority (ε := 1 / 4)
    (fun _ : Fin ℓ => (alice A).bind fun key => (bob A key.1 μ).map fun c => votesOne key.2 c.1 c.2)
    (fun _ vote => vote ↔ μ = 1) (fun _ => by linarith [(Law.pr_not _ _).symm.trans_le (exchange q A μ)]) (by norm_num)
  simp only [read_write, Law.pi_bind, Law.pi_map, Law.pr_bind, Law.pr_map, Fintype.card_fin] at majority ⊢
  refine le_trans (Law.ex_mono _ fun keys => Law.pr_mono _ fun text wrong => ?_)
    (majority.trans_eq (congrArg _ (by ring)))
  have total := card_filter_add_card_filter_not (s := univ) fun j => votesOne (keys j).2 (text j).1 (text j).2 = true
  obtain rfl | rfl := (by decide : ∀ μ : F2, μ = 0 ∨ μ = 1) μ <;> simp at wrong total ⊢ <;> omega

end LatticeGap
