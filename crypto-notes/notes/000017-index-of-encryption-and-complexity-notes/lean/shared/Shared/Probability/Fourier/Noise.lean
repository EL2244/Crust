import Shared.Probability.Fourier.Degree
import Shared.Probability.Bernoulli

/-! # Noise and influences on the cube -/

noncomputable section

open Finset

namespace Cube

variable {ι : Type*} {B : Type} [BitType B] {ρ : ℝ}

/-- A `ρ`-correlated copy of a bit: it is flipped with probability `(1 - ρ) / 2`. -/
def noisyBit (ρ : ℝ) (b : B) : Law B := (coin ((1 - ρ) / 2)).map fun c => if c then BitType.not b else b

theorem ex_noisyBit (h : |ρ| ≤ 1) (b : B) (φ : B → ℝ) :
    (noisyBit ρ b).ex φ = (1 + ρ) / 2 * φ b + (1 - ρ) / 2 * φ (BitType.not b) := by
  obtain ⟨lo, hi⟩ := abs_le.1 h
  rw [noisyBit, Law.ex_map, ex_coin (by linarith) (by linarith), ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  ring

variable [Fintype ι]

/-- A `ρ`-correlated copy of a point of the cube. -/
def noisy (ρ : ℝ) (x : ι → B) : Law (ι → B) := Law.pi fun i => noisyBit ρ (x i)

/-- The mean of a character under independent bits. -/
theorem ex_pi_chi (μ : ι → Law B) (S : Finset ι) :
    ((Law.pi μ).ex fun x => chi S x) = ∏ i ∈ S, (μ i).ex fun b => bitSign b :=
  Law.ex_pi_prod_finset μ S fun _ b => bitSign b
theorem ex_noisy_chi (h : |ρ| ≤ 1) (x : ι → B) (S : Finset ι) : ((noisy ρ x).ex fun y => chi S y) = ρ ^ S.card * chi S x := by
  rw [noisy, ex_pi_chi, chi, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [ex_noisyBit h, bitSign_bitNot]; ring

variable [Finite B] [Nonempty B] {f : (ι → B) → ℝ}

/-! ## The noise operator -/

/-- For `ρ ≥ 0`, the noise keeps a bit with probability `ρ`, and otherwise draws it afresh. -/
theorem noisyBit_eq_resample (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (b : B) :
    noisyBit ρ b = (coin ρ).bind fun keep => if keep then Law.pure b else unif B := Law.ext' fun φ => by
  rw [ex_noisyBit ((abs_of_nonneg h0).trans_le h1), Law.ex_bind, ex_coin h0 h1, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
    Law.ex_pure, BitType.ex_unif φ b]
  ring
/-- The noise operator averages over a noisy copy of its argument. -/
theorem noiseOp_eq_ex (h : |ρ| ≤ 1) (f : (ι → B) → ℝ) (x : ι → B) : noiseOp ρ f x = (noisy ρ x).ex f := by
  rw [ex_eq_sum_coeff]
  exact sum_congr rfl fun S _ => by rw [ex_noisy_chi h]; ring
theorem noiseOp_eq_ex_bernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noiseOp (1 - 2 * p) f x = (bernoulliBits ι p).ex fun e => f (x + e) := by
  have one (b : ZMod 2) : noisyBit (1 - 2 * p) b = (bernoulliBit p).map (b + ·) := by
    rw [noisyBit, show (1 - (1 - 2 * p)) / 2 = p by ring, bernoulliBit, Law.map_map]
    exact Law.map_congr _ fun c => bitSign_injective (by cases c <;> simp [bitSign_add])
  rw [noiseOp_eq_ex (abs_le.2 ⟨by linarith, by linarith⟩)]
  simp only [noisy, one]
  rw [Law.pi_map (fun _ => bernoulliBit p) fun i b => x i + b]
  rfl
theorem coeff_noiseOp (ρ : ℝ) (f : (ι → B) → ℝ) (S : Finset ι) : coeff (noiseOp ρ f) S = ρ ^ S.card * coeff f S :=
  coeff_sum_mul_chi (fun S => ρ ^ S.card * coeff f S) S
@[simp] theorem noiseOp_one (f : (ι → B) → ℝ) : noiseOp 1 f = f := ext_coeff fun S => by simp [coeff_noiseOp]
theorem noiseOp_noiseOp (ρ σ : ℝ) (f : (ι → B) → ℝ) : noiseOp ρ (noiseOp σ f) = noiseOp (ρ * σ) f :=
  ext_coeff fun S => by simp only [coeff_noiseOp, mul_pow, mul_assoc]
theorem ex_noiseOp (ρ : ℝ) (f : (ι → B) → ℝ) : (unif (ι → B)).ex (noiseOp ρ f) = (unif (ι → B)).ex f := by
  simpa using coeff_noiseOp ρ f ∅
/-- Noise stability in terms of Fourier coefficients. -/
theorem ex_mul_noiseOp (ρ : ℝ) (f g : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => f x * noiseOp ρ g x) = ∑ S : Finset ι, ρ ^ S.card * (coeff f S * coeff g S) := by
  simp only [← plancherel f (noiseOp ρ g), coeff_noiseOp, mul_left_comm (coeff f _)]
theorem ex_noiseOp_sq (ρ : ℝ) (f : (ι → B) → ℝ) :
    ((unif (ι → B)).ex fun x => noiseOp ρ f x ^ 2) = ∑ S : Finset ι, (ρ ^ 2) ^ S.card * coeff f S ^ 2 :=
  (parseval _).symm.trans (sum_congr rfl fun S _ => by rw [coeff_noiseOp, mul_pow, pow_right_comm])
theorem DegreeLE.noiseOp {d : ℕ} (h : DegreeLE f d) (ρ : ℝ) : DegreeLE (noiseOp ρ f) d :=
  fun S hS => by rw [coeff_noiseOp, h S hS, mul_zero]

/-! ## Influences -/

variable [DecidableEq ι]

theorem coeff_half_sub_flipAt (f : (ι → B) → ℝ) (i : ι) (S : Finset ι) :
    coeff (fun x => (f x - f (flipAt i x)) / 2) S = if i ∈ S then coeff f S else 0 := by
  simp only [div_eq_inv_mul]
  rw [coeff_const_mul, coeff_sub, coeff_comp_flipAt]
  split_ifs <;> ring
theorem influence_nonneg (f : (ι → B) → ℝ) (i : ι) : 0 ≤ influence f i := Law.ex_nonneg _ _ fun _ => sq_nonneg _
theorem influence_eq_sum (f : (ι → B) → ℝ) (i : ι) : influence f i = ∑ S : Finset ι with i ∈ S, coeff f S ^ 2 := by
  rw [influence, ← parseval, sum_filter]
  exact sum_congr rfl fun S _ => by rw [coeff_half_sub_flipAt]; split_ifs <;> simp
/-- The influence on a Boolean function is the probability that the flip changes its value. -/
theorem influence_bitSign {B' : Type} [BitType B'] (f : (ι → B) → B') (i : ι) :
    influence (fun x => bitSign (f x)) i = (unif (ι → B)).pr fun x => f (flipAt i x) ≠ f x := by
  refine Law.ex_congr _ fun x => ?_
  by_cases h : f (flipAt i x) = f x
  · simp [h]
  · rw [ite_eq_left h]
    simp only [(BitType.eq_or_eq_not _ _).resolve_left h, bitSign_bitNot, sub_neg_eq_add, add_self_div_two, bitSign_sq]
theorem sum_sum_filter_mem (c : Finset ι → ℝ) : ∑ i, ∑ S : Finset ι with i ∈ S, c S = ∑ S : Finset ι, S.card * c S := by
  simp only [sum_filter]
  rw [sum_comm]
  simp
/-- The total influence. -/
theorem sum_influence (f : (ι → B) → ℝ) : ∑ i, influence f i = ∑ S : Finset ι, S.card * coeff f S ^ 2 := by
  simp only [influence_eq_sum, sum_sum_filter_mem]
/-- The Poincaré inequality. -/
theorem variance_le_sum_influence (f : (ι → B) → ℝ) : (unif (ι → B)).variance f ≤ ∑ i, influence f i := by
  rw [variance_eq, sum_influence, ← sum_erase univ (a := ∅) (f := fun S : Finset ι => S.card * coeff f S ^ 2) (by simp)]
  exact sum_le_sum fun S hS => le_mul_of_one_le_left (sq_nonneg _)
    (Nat.one_le_cast.2 (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase hS))))
theorem DegreeLE.sum_influence_le {d : ℕ} (h : DegreeLE f d) : ∑ i, influence f i ≤ d * (unif (ι → B)).variance f := by
  rw [variance_eq, sum_influence, ← sum_erase univ (a := ∅) (f := fun S : Finset ι => S.card * coeff f S ^ 2) (by simp),
    mul_sum]
  exact sum_le_sum fun S _ => (le_or_gt S.card d).elim
    (fun le => mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (sq_nonneg _)) fun lt => by simp [h S lt]
theorem influence_le_variance (f : (ι → B) → ℝ) (i : ι) : influence f i ≤ (unif (ι → B)).variance f := by
  rw [variance_eq, influence_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun S hS => mem_erase.2 ⟨ne_empty_of_mem (mem_filter.1 hS).2, mem_univ S⟩)
    fun _ _ _ => sq_nonneg _

end Cube
