import RingLPN.Noise.Basic
import Shared.Algebra.Codes.Volume

/-!
# Errors of exact weight

`exactWeight n w` is the paper's `W_w`. Adding a random monomial to an error of weight `w` cancels one of its ones with
probability `w / n`, and otherwise adds a new one. Everything that we need about `W_w` follows from this.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Finset

variable {n w : ℕ} [NeZero n]

theorem card_weight (w : ℕ) : #{x : R n | x.weight = w} = n.choose w := by
  have count : #{x : ZMod n → F2 | hammingNorm x = w} = n.choose w := by
    simpa using Code.card_hammingNorm_eq (ι := ZMod n) (A := F2) w
  rw [← count, card_filter, card_filter]
  exact Equiv.sum_comp R.ofTable.symm fun x : ZMod n → F2 => if hammingNorm x = w then 1 else 0

theorem weight_nonempty (le : w ≤ n) : (univ.filter fun x : R n => x.weight = w).Nonempty :=
  card_pos.1 (card_weight (n := n) w ▸ Nat.choose_pos le)

theorem exactWeight_eq (le : w ≤ n) : exactWeight n w = unifOn _ (weight_nonempty le) := unif_cond _ _

theorem mem_support_exactWeight (le : w ≤ n) {e : R n} : e ∈ (exactWeight n w).support ↔ e.weight = w := by
  simp [exactWeight_eq le]

/-- An exact weight fixes the parity. -/
theorem parity_of_exactWeight (le : w ≤ n) {e : R n} (h : e ∈ (exactWeight n w).support) : e.parity = w := by
  rw [← R.cast_weight, (mem_support_exactWeight le).1 h]

theorem sum_weight_eq (le : w ≤ n) (g : R n → ℝ) :
    ∑ x, (if x.weight = w then g x else 0) = n.choose w * (exactWeight n w).ex g := by
  have pos : (0 : ℝ) < n.choose w := Nat.cast_pos.2 (Nat.choose_pos le)
  rw [exactWeight_eq le, ex_unifOn, card_weight, sum_filter]
  field_simp

theorem exactWeight_zero : exactWeight n 0 = .pure 0 := Law.ext' fun g =>
  (Law.ex_congr_support _ fun _ h =>
    congrArg g (R.ext (y := 0) (congrFun (hammingNorm_eq_zero.1 ((mem_support_exactWeight n.zero_le).1 h))))).trans
      (Law.ex_const _ _)

theorem weight_add_mono {x : R n} {j : ZMod n} (h : x.coeff j = 0) : (x + mono j).weight = x.weight + 1 := by
  have term (i : ZMod n) : (if (x + mono j).coeff i = 1 then 1 else 0) =
      (if x.coeff i = 1 then 1 else 0) + if i = j then 1 else 0 := by
    by_cases eq : i = j <;> simp [R.coeff_mono, eq, h]
  simp only [R.weight_eq_sum, term, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- Each one of `x` gives a neighbour of lower weight, and each zero a neighbour of higher weight. -/
theorem sum_neighbours (x : R n) (φ : ℕ → ℝ) :
    ∑ j, φ (x + mono j).weight = x.weight * φ (x.weight - 1) + (n - x.weight) * φ (x.weight + 1) := by
  have term (j : ZMod n) : φ (x + mono j).weight =
      ((if x.coeff j = 1 then 1 else 0 : ℕ) : ℝ) * (φ (x.weight - 1) - φ (x.weight + 1)) + φ (x.weight + 1) := by
    rcases F2.eq_zero_or_one (x.coeff j) with h | h
    · simp [weight_add_mono h, h]
    · have back := weight_add_mono (x := x + mono j) (j := j) (by simp [h, R.coeff_mono])
      rw [CharTwo.add_cancel_right] at back
      simp [h, back]
  rw [sum_congr rfl fun j _ => term j, sum_add_distrib, ← sum_mul, ← Nat.cast_sum, ← R.weight_eq_sum]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

/-- `W_w * M_1 = (1 - p) W_{w+1} + p W_{w-1}`, where `p = w / n`. -/
theorem ex_add_monomial (lt : w < n) (g : R n → ℝ) : (exactWeight n w ⋆ monomials n 1).ex g =
    (1 - w / n) * (exactWeight n (w + 1)).ex g + w / n * (exactWeight n (w - 1)).ex g := by
  have pos : (0 : ℝ) < n.choose w := Nat.cast_pos.2 (Nat.choose_pos lt.le)
  have hn := cast_pos (n := n)
  -- count the pairs of an element of weight `w` and a neighbour in two ways
  have pairs : n * (n.choose w * (exactWeight n w ⋆ monomials n 1).ex g) =
      (w + 1) * (n.choose (w + 1) * (exactWeight n (w + 1)).ex g) +
        (if w = 0 then 0 else n - (w - 1 : ℕ) : ℝ) * (n.choose (w - 1) * (exactWeight n (w - 1)).ex g) :=
    calc _ = ∑ j, ∑ x : R n, if x.weight = w then g (x + mono j) else 0 := by
          simp only [sum_weight_eq lt.le, ex_conv, monomials_one, ex_law, ex_unif, ZMod.card, Law.ex_div_const, Law.ex_sum,
            ← mul_sum]
          field_simp
      _ = ∑ y : R n, ∑ j, if (y + mono j).weight = w then g y else 0 := by
          rw [sum_comm (s := (univ : Finset (R n)))]
          exact sum_congr rfl fun j _ => by rw [← Equiv.sum_comp (Equiv.addRight (mono j))]; simp
      _ = _ := by
          rw [← sum_weight_eq lt, ← sum_weight_eq (by omega), mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => (sum_neighbours y fun k => if k = w then g y else 0).trans ?_
          generalize y.weight = k
          congr 1
          · rcases k with _ | k <;> [simp; by_cases h : k = w <;> simp [h]]
          · rcases w with _ | w <;> [simp; by_cases h : k = w <;> simp [h]]
  have up (k : ℕ) (le : k ≤ n) : (k + 1 : ℝ) * n.choose (k + 1) = (n - k) * n.choose k := by
    rw [← Nat.cast_sub le, mul_comm, mul_comm (_ : ℝ) (n.choose k)]
    exact_mod_cast Nat.choose_succ_right_eq n k
  have down : (if w = 0 then 0 else n - (w - 1 : ℕ) : ℝ) * n.choose (w - 1) = w * n.choose w := by
    rcases w with _ | w
    exacts [by simp, by simpa using (up w (by omega)).symm]
  rw [← mul_assoc (w + 1 : ℝ), up w lt.le, ← mul_assoc (ite ..), down] at pairs
  refine mul_left_cancel₀ pos.ne' (mul_left_cancel₀ hn.ne' (pairs.trans ?_))
  field_simp

/-- While `(v + t) ^ 2` is small beside `n`, adding `t` random monomials raises the weight by exactly `t`. -/
theorem close_add_monomials (v t : ℕ) (le : v + t ≤ n) :
    Close ((v + t : ℕ) ^ 2 / n : ℝ) (exactWeight n v ⋆ monomials n t) (exactWeight n (v + t)) := by
  have hn := cast_pos (n := n)
  induction t with
  | zero => exact .of_eq (by simp) (by positivity)
  | succ t ih =>
    have step : Close ((v + t : ℕ) / n : ℝ) (exactWeight n (v + t) ⋆ monomials n 1) (exactWeight n (v + t + 1)) :=
      close_of_pr_le fun E => by
        have mix : (exactWeight n (v + t) ⋆ monomials n 1).pr E =
          _ * (exactWeight n (v + t + 1)).pr E + _ * (exactWeight n (v + t - 1)).pr E := ex_add_monomial (w := v + t) le _
        have p : (0 : ℝ) ≤ (v + t : ℕ) / n := by positivity
        linarith [mul_nonneg p ((exactWeight n (v + t + 1)).pr_nonneg E),
          mul_le_mul_of_nonneg_left ((exactWeight n (v + t - 1)).pr_le_one E) p]
    rw [monomials_add, ← conv_assoc]
    refine (((ih (by omega)).bind_left _).trans step).mono ?_
    rw [← add_div]
    gcongr
    exact_mod_cast (by nlinarith : (v + t) ^ 2 + (v + t) ≤ (v + (t + 1)) ^ 2)

end RingLPN.Exact
