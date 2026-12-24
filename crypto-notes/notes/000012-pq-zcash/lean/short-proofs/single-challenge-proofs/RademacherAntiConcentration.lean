import Mathlib
open Finset Real
namespace SignSumBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sum_cos (c : ℝ) (θ : ι → ℝ) :
    ∑ ε : ι → Bool, cos (c + ∑ j, sg (ε j) * θ j) = 2 ^ Fintype.card ι * (cos c * ∏ j, cos (θ j)) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool))
    (fun j b => Complex.exp (((sg b * θ j : ℝ) : ℂ) * Complex.I))
  rw [Fintype.piFinset_univ] at h
  have h2 : ∀ j, ∑ b : Bool, Complex.exp (((sg b * θ j : ℝ) : ℂ) * Complex.I) = ((2 * cos (θ j) : ℝ) : ℂ) := by
    intro j; simp [sg, Complex.two_cos]
  simp only [h2] at h
  have h3 : ∀ ε : ι → Bool, cos (c + ∑ j, sg (ε j) * θ j) =
      (Complex.exp (c * Complex.I) * ∏ j, Complex.exp (((sg (ε j) * θ j : ℝ) : ℂ) * Complex.I)).re := by
    intro ε
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re, ← sum_mul, ← add_mul]
    push_cast; rfl
  simp only [h3]
  rw [← Complex.re_sum, ← mul_sum, ← h, ← Complex.ofReal_prod, Complex.re_mul_ofReal,
    Complex.exp_ofReal_mul_I_re, prod_mul_distrib]
  simp; ring

lemma cos_le_exp {x : ℝ} (h : |x| ≤ 1) : cos x ≤ exp (-(x^2/2)) := by
  have h1 := (abs_le.1 (cos_bound h)).2
  have h4 : |x|^4 = x^4 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have hx : x^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h2 := add_one_le_exp (-(x^2/4))
  have h3 : exp (-(x^2/2)) = exp (-(x^2/4))^2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h5 : (-(x^2/4) + 1)^2 ≤ exp (-(x^2/4))^2 := by gcongr; linarith
  rw [h4] at h1
  have : 0 ≤ x^4 := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Anti-concentration.**  |a_j| ≤ B, |a|_2 ≥ 4B (a = u/2), q ≥ 70 B:
a Rademacher sum lands within B of c modulo q with probability ≤ 1/2. -/
theorem anticonc (a : ι → ℝ) (B q c : ℝ) (hB : 0 < B) (hq : 70 * B ≤ q) (ha : ∀ j, |a j| ≤ B)
    (h2 : 16 * B^2 ≤ ∑ j, a j ^ 2) :
    ((univ.filter fun ε : ι → Bool => ∃ n : ℤ, |c + ∑ j, sg (ε j) * a j - n * q| ≤ B).card : ℝ)
      ≤ 2 ^ Fintype.card ι / 2 := by
  have q0 : 0 < q := by linarith
  have p3 := pi_gt_three
  have p4 := pi_lt_d2
  set w := 2 * π * B / q with hw
  have w0 : 0 < w := by positivity
  have w1 : w ≤ 0.09 := by rw [hw, div_le_iff₀ q0]; nlinarith
  set k : ℤ := ⌈0.55 / w⌉
  have k1 : 0.55 ≤ k * w := by have := Int.le_ceil (0.55 / w); rwa [div_le_iff₀ w0] at this
  have k2 : k * w ≤ 0.64 := by
    have := (Int.ceil_lt_add_one (0.55 / w)).le
    have h := mul_le_mul_of_nonneg_right this w0.le
    rw [add_mul, div_mul_cancel₀ _ w0.ne'] at h
    exact h.trans (by linarith)
  set t := k * (2 * π / q) with ht
  have tB : t * B = k * w := by rw [ht, hw]; ring
  set τ := k * w
  have t0 : 0 < t := by by_contra h; nlinarith [not_lt.1 h]
  have ta : ∀ j, |t * a j| ≤ τ := fun j => by
    rw [abs_mul, abs_of_pos t0, ← tB]; gcongr; exact ha j
  set p := exp (-(8 * τ^2)) with hp
  have c0 : ∀ j, 0 ≤ cos (t * a j) := fun j =>
    cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (ta j)).1], by linarith [(abs_le.1 (ta j)).2]⟩
  have c20 : ∀ j, 0 ≤ cos (2 * (t * a j)) := fun j =>
    cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 (ta j)).1], by linarith [(abs_le.1 (ta j)).2]⟩
  set P1 := ∏ j, cos (t * a j)
  set P2 := ∏ j, cos (2 * (t * a j))
  have P10 : 0 ≤ P1 := prod_nonneg fun j _ => c0 j
  have P20 : 0 ≤ P2 := prod_nonneg fun j _ => c20 j
  have P1p : P1 ≤ p := by
    calc P1 ≤ ∏ j, exp (-((t * a j)^2/2)) :=
          prod_le_prod₀ (fun j _ => c0 j) fun j _ => cos_le_exp ((ta j).trans (by linarith))
      _ = exp (-(t^2 / 2 * ∑ j, a j ^ 2)) := by
          rw [← exp_sum, mul_sum, ← sum_neg_distrib]; congr 1; exact sum_congr rfl fun _ _ => by ring
      _ ≤ p := by
          rw [hp, ← tB]; refine exp_le_exp.2 ?_; nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  have P2p : P2 ≤ P1^4 := by
    rw [← prod_pow]
    refine prod_le_prod₀ (fun j _ => c20 j) fun j _ => ?_
    rw [cos_two_mul]; nlinarith [sq_nonneg (cos (t * a j)^2 - 1)]
  set x := τ^2 with hx
  have x1 : 0.3 ≤ x := by nlinarith
  have x2 : x ≤ 0.41 := by nlinarith
  have pb : p * (10.8 * (1 + 8 * (x - 0.3))) ≤ 1 := by
    have e1 : (10.8:ℝ) ≤ exp 2.4 := by
      have := Real.sum_le_exp_of_nonneg (x := 2.4) (by norm_num) 8
      simp only [sum_range_succ, Nat.factorial] at this
      norm_num at this ⊢; linarith
    have e2 := add_one_le_exp (8 * (x - 0.3))
    calc _ ≤ p * (exp 2.4 * exp (8 * (x - 0.3))) := by gcongr <;> linarith
      _ = 1 := by rw [hp, ← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
  have p0 : 0 < p := exp_pos _
  have p1 : p ≤ 0.1 := by nlinarith
  have P24 : P2 ≤ 0.0001 := P2p.trans (le_trans (pow_le_pow_left₀ P10 (P1p.trans p1) 4) (by norm_num))
  have pl : p ≤ 0.0935 - 0.39 * (x - 0.3) := by
    by_contra h; nlinarith [not_le.1 h, mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2)]
  have num : 3/2 + 2 * p + P2 / 2 ≤ (2 - x/2)^2 / 2 := by nlinarith
  have tot : ∑ ε : ι → Bool, (1 + cos (t * c + ∑ j, sg (ε j) * (t * a j)))^2 ≤
      2 ^ Fintype.card ι * ((2 - x/2)^2 / 2) := by
    have e : ∀ ε : ι → Bool, (1 + cos (t * c + ∑ j, sg (ε j) * (t * a j)))^2 = 3/2 +
        2 * cos (t * c + ∑ j, sg (ε j) * (t * a j)) +
        cos (2 * (t * c) + ∑ j, sg (ε j) * (2 * (t * a j))) / 2 := by
      intro ε
      have : 2 * (t * c) + ∑ j, sg (ε j) * (2 * (t * a j)) = 2 * (t * c + ∑ j, sg (ε j) * (t * a j)) := by
        rw [mul_add, mul_sum]; congr 1; exact sum_congr rfl fun _ _ => by ring
      rw [this, cos_two_mul]; ring
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_div, sum_cos]
    have b1 : cos (t * c) * P1 ≤ p := by nlinarith [cos_le_one (t * c)]
    have b2 : cos (2 * (t * c)) * P2 ≤ P2 := by nlinarith [cos_le_one (2 * (t * c))]
    have : (0:ℝ) < 2 ^ Fintype.card ι := by positivity
    simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, nsmul_eq_mul]
    push_cast
    change _ + 2 * (_ * (_ * P1)) + _ * (_ * P2) / 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left b1 this.le, mul_le_mul_of_nonneg_left b2 this.le,
      mul_le_mul_of_nonneg_left num this.le]
  have d0 : 0 < (2 - x/2)^2 := by nlinarith
  refine le_of_mul_le_mul_right (le_trans ?_ (tot.trans (le_of_eq (by ring)))) d0
  rw [← nsmul_eq_mul]
  refine le_trans (card_nsmul_le_sum _ _ _ fun ε hε => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
  obtain ⟨n, hn⟩ := (mem_filter.1 hε).2
  set d := c + ∑ j, sg (ε j) * a j - n * q with hd
  have e : t * c + ∑ j, sg (ε j) * (t * a j) = t * d + ((k * n : ℤ) : ℝ) * (2 * π) := by
    have : ∑ j, sg (ε j) * (t * a j) = t * ∑ j, sg (ε j) * a j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, hd, ht]; push_cast; field_simp; ring
  rw [e, cos_add_int_mul_two_pi]
  have l1 := one_sub_sq_div_two_le_cos (x := t * d)
  have l2 : (t * d)^2 ≤ x := by
    rw [hx, ← tB, ← sq_abs (t * d), abs_mul, abs_of_pos t0]; gcongr
  gcongr <;> linarith
end SignSumBounds
#print axioms SignSumBounds.anticonc
