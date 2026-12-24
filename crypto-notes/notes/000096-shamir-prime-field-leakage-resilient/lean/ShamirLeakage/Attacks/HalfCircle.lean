import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.Cube
import ShamirLeakage.Attacks.Certain

/-!
# The half-circle attack (Section 2.1)

Each of `t` parties leaks which half of the circle its summand of `∑ λ_i x_i = s` lies in, and the adversary takes the
XOR. A half circle has its centre of mass at distance `2 / π` from the origin, and the means of independent points
multiply. So the bias of the XOR, as a function of the secret, has a Fourier coefficient of size `(2 / π) ^ t`, and it
must vary by twice that much.
-/

namespace ShamirLeakage

open Finset Real ZMod

namespace Attacks

variable {p n : ℕ} [Fact p.Prime]

/-- Whether the element lies in the second half of the circle. Its `bitSign` is `-1` there and `1` in the first half. -/
def secondHalf (y : ZMod p) : Bool := p ≤ 2 * y.val

theorem sum_stdAddChar : ∑ y : ZMod p, stdAddChar y = 0 :=
  AddChar.sum_eq_zero_of_ne_one (AddChar.ne_one_iff.2 ⟨1, by simp [stdAddChar_eq_one_iff]⟩)

/-- The centre of mass of a half circle. -/
theorem le_norm_halfCircle (odd : Odd p) : 2 / π * p ≤ ‖∑ y : ZMod p, bitSign (secondHalf y) * stdAddChar y‖ := by
  obtain ⟨h, hp⟩ := odd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  -- The sum is twice a geometric series, whose ratio is the square of the point `ω` just past the half circle.
  let ω := stdAddChar ((h + 1 : ℕ) : ZMod p)
  let series := ∑ j ∈ range (h + 1), stdAddChar (1 : ZMod p) ^ j
  have power (j : ℕ) : stdAddChar (1 : ZMod p) ^ j = stdAddChar (j : ZMod p) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one]
  have twice : ∑ y : ZMod p, bitSign (secondHalf y) * stdAddChar y = 2 * series := by
    have half : ∑ y : ZMod p with 2 * y.val < p, stdAddChar y = series :=
      sum_nbij' val (↑) (by simp; omega) (fun j hj => by have := Nat.mod_le j p; simp at hj ⊢; omega) (by simp)
        (fun j hj => val_cast_of_lt (by simp at hj; omega)) (by simp [power])
    rw [← sub_zero (2 * series), ← sum_stdAddChar (p := p), ← half, sum_filter, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by by_cases hy : 2 * y.val < p <;> simp [secondHalf, ← not_lt, hy, two_mul (_ : ℂ)]
  have opposite : ω = -Complex.exp ((π / p : ℝ) * Complex.I) := by
    have hp' : (p : ℂ) = 2 * h + 1 := by exact_mod_cast hp
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    rw [← Complex.exp_add_pi_mul_I]
    simp only [ω]
    rw [← Int.cast_natCast, stdAddChar_coe]
    congr 1
    push_cast
    field_simp
    linear_combination -hp'
  have square : ω * ω = stdAddChar (1 : ZMod p) := by
    rw [← AddChar.map_add_eq_mul, ← Nat.cast_add, show h + 1 + (h + 1) = p + 1 by omega]
    simp
  have closed : series * (1 + ω) = 1 := by
    have geometric : series * (ω * ω - 1) = ω - 1 := by rw [square, geom_sum_mul, power]
    refine mul_right_cancel₀ (b := ω - 1) (sub_ne_zero.2 fun one => ?_) (by linear_combination geometric)
    exact one_ne_zero (stdAddChar_eq_one_iff.1 (square.symm.trans (by rw [one, mul_one])))
  -- A chord is no longer than its arc.
  have large : 1 ≤ ‖series‖ * (π / p) := by
    rw [← norm_one (α := ℂ), ← closed, norm_mul, opposite, ← sub_eq_add_neg, norm_sub_rev, mul_comm _ Complex.I]
    gcongr
    exact norm_exp_I_mul_ofReal_sub_one_le.trans_eq (norm_of_nonneg (by positivity))
  calc 2 / π * p ≤ 2 / π * p * (‖series‖ * (π / p)) := le_mul_of_one_le_right (by positivity) large
    _ = _ := by rw [twice, norm_mul, Complex.norm_two]; field_simp

/-- A real function varies by at least twice a nontrivial Fourier coefficient. -/
theorem exists_far_values (B : ZMod p → ℝ) : ∃ s s', 2 * ‖∑ y, B y * stdAddChar y‖ ≤ p * (B s - B s') := by
  obtain ⟨s, highest⟩ := Finite.exists_max B
  obtain ⟨s', lowest⟩ := Finite.exists_min B
  refine ⟨s, s', ?_⟩
  calc _ = ‖∑ y, (2 * B y - (B s + B s') : ℝ) * stdAddChar y‖ := by
        simp [sub_mul, ← mul_sum, mul_assoc, sum_stdAddChar]
    _ ≤ ∑ _y : ZMod p, (B s - B s') := (norm_sum_le _ _).trans <| sum_le_sum fun y _ => by
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, norm_eq_abs, abs_le]
        constructor <;> linarith [highest y, lowest y]
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

variable {z : Fin n → ZMod p} {T : Finset (Fin n)}

/-- If the secret is uniform too, the summands of the linear relation are independent and uniform. -/
theorem summands_bijective (hz : ValidPoints z) {k : ℕ} (hT : #T = k + 1) :
    Function.Bijective fun (c : ZMod p × (Fin k → ZMod p)) (i : T) =>
      weight z T i * (c.1 + ∑ j, c.2 j * z i ^ (j.val + 1)) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, by simp [hT, pow_succ']⟩
  obtain ⟨P, low, values⟩ := Polynomial.exists_mem_degreeLT_eval_eq (s := (univ : Finset T))
    (hz.1.comp Subtype.val_injective).injOn fun i => y i / weight z T i
  rw [card_univ, Fintype.card_coe, hT] at low
  refine ⟨(P.coeff 0, fun j => P.coeff (j + 1)), funext fun i => ?_⟩
  have value := values i (mem_univ i)
  rw [Polynomial.eval_eq_sum_of_mem_degreeLT low, Fin.sum_univ_succ, eq_div_iff (weight_ne_zero hz T i), mul_comm]
    at value
  simpa using value

/-- The means of independent points multiply. -/
theorem fourier_of_product (hz : ValidPoints z) (hT : 1 ≤ #T) (φ : ZMod p → ℝ) :
    ∑ s, ((shamir #T z s).ex fun x => ∏ i ∈ T, φ (weight z T i * x i)) * stdAddChar s =
      (∑ y, φ y * stdAddChar y) ^ #T / p ^ (#T - 1) := by
  have expand : (∑ y, φ y * stdAddChar y) ^ #T = ∑ y : T → ZMod p, ∏ i, φ (y i) * stdAddChar (y i) := by
    rw [← Fintype.prod_sum fun (_ : T) y => φ y * stdAddChar y, prod_const, card_univ, Fintype.card_coe]
  rw [expand, ← (summands_bijective hz (k := #T - 1) (by omega)).sum_comp, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [shamir, ex_law, ex_unif, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rw [div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [prod_coe_sort T fun i => φ (weight z T i * (s + ∑ j, a j * z i ^ (j.val + 1))) *
      stdAddChar (weight z T i * (s + ∑ j, a j * z i ^ (j.val + 1))),
    prod_mul_distrib, ← AddChar.map_sum_eq_prod, sum_weight_mul hz hT (mem_support_law.2 ⟨a, rfl⟩)]

end Attacks

open Attacks in
theorem base_is_sharp : BaseIsSharp := by
  intro n t p prime pos le z hz
  obtain rfl | odd := prime.out.eq_two_or_odd'
  · obtain ⟨L, certain⟩ := binary_fields_fail (ZMod 2) n t pos le z hz (.id _)
    exact ⟨L, 1, 0, certain 1 0 one_ne_zero ▸ pow_le_one₀ (by positivity) ((div_le_one pi_pos).2 two_le_pi)⟩
  obtain ⟨T, rfl⟩ := exists_parties le
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  let L : Leakage (ZMod p) n 1 := fun i x _ => secondHalf (weight z T i * x)
  let leaked (s : ZMod p) := (shamir #T z s).map fun x i => L i (x i)
  let bias (s : ZMod p) := (shamir #T z s).ex fun x => ∏ i ∈ T, bitSign (L i (x i) 0)
  obtain ⟨s, s', far⟩ := exists_far_values bias
  have xor_le (b : Fin n → Fin 1 → Bool) : |∏ i ∈ T, bitSign (b i 0)| ≤ 1 := by simp [abs_prod]
  have test : |bias s - bias s'| ≤ (1 - -1) * (shamir #T z).advantage L s s' :=
    (close_statDist (leaked s) (leaked s')).abs_ex_sub_le_mul
      (fun b => (abs_le.1 (xor_le b)).1) fun b => (abs_le.1 (xor_le b)).2
  have coefficient : p * (2 / π) ^ #T ≤ ‖∑ y, bias y * stdAddChar y‖ := by
    rw [fourier_of_product hz pos fun y => bitSign (secondHalf y), norm_div, norm_pow, norm_pow,
      Complex.norm_natCast, le_div_iff₀ (by positivity), mul_right_comm, ← pow_succ', Nat.sub_add_cancel pos,
      mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_norm_halfCircle odd) _
  exact ⟨L, s, s', le_of_mul_le_mul_left (by nlinarith [le_abs_self (bias s - bias s')]) hp⟩

end ShamirLeakage
