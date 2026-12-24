import FiveNGates.Background.Azuma
import FiveNGates.Gates.AndCode

/-!
# Compressing the wires of the AND gates (second half of Lemma 9.4)

The weight of a child counts once for it and once against its parent. So the code saves `log κ` bits for each external
argument and `log λ` for each fresh one, plus the balances of the gates. Each balance has nonnegative mean given the
earlier ones, and their sum is rarely far below zero.
-/

noncomputable section

namespace FiveNGates

open Finset Real Classical

/-- A lower bound on a logarithm, from a comparison of integers. -/
theorem le_mul_logb_of_pow_le (p q a : ℕ) (h : 2 ^ p * 1000 ^ q ≤ a ^ q) : (p : ℝ) ≤ q * logb 2 (a / 1000) := by
  have le : (2 : ℝ) ^ p ≤ (a / 1000) ^ q := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  simpa [logb_pow, logb_self_eq_one one_lt_two] using logb_le_logb_of_le one_lt_two (by positivity) le

/-- An external argument saves about a twentieth of a bit. -/
theorem le_logb_kappa : (0.0496 : ℝ) ≤ logb 2 1.035 := by
  have := le_mul_logb_of_pow_le 13 262 1035 (by decide +kernel)
  norm_num at this ⊢
  linarith

/-- A fresh argument saves a further thirty-seventh. -/
theorem le_logb_lambda : (1 / 37 : ℝ) ≤ logb 2 1.019 := by
  have := le_mul_logb_of_pow_le 1 37 1019 (by decide +kernel)
  norm_num at this ⊢
  linarith

namespace Circuit

variable {n : ℕ} {D : Drawing n} (C : Circuit D) {g : D.Gate}

/-! ## The weights cancel -/

/-- The balance of an AND gate, in bits. -/
def balance (g : D.Gate) (t : BitString n) : ℝ := logb 2 ((C.shape g).balance (C.factor t g false, C.factor t g true))

/-- The weight on a wire, in bits. -/
def logWeight (t : BitString n) (w : D.Wire) : ℝ := logb 2 (C.weight (C.val t w) w)

/-- What the code saves on an argument of an AND gate, beyond its weight and, if it is fresh, `log λ`. -/
def surplus (t : BitString n) (w : D.Wire) : ℝ :=
  1 - C.code.bits t w - C.logWeight t w - logb 2 1.019 * ind (C.IsFresh w)

/-- The saving on a wire consists of the two fixed amounts, and of a part for the AND gate at each of its ends. -/
theorem saving_eq (t : BitString n) (w : D.Wire) : 1 - C.code.bits t w =
    logb 2 1.035 * ind (C.IsAnd (D.head w) ∧ ¬C.IsAnd (D.tail w)) + logb 2 1.019 * ind (C.IsFresh w) +
      (ind (C.IsAnd (D.head w)) * C.surplus t w + ind (C.IsAnd (D.tail w)) * C.logWeight t w) := by
  by_cases head : C.IsAnd (D.head w) <;> by_cases tail : C.IsAnd (D.tail w)
  · -- From a child to its parent.
    simp only [surplus, head, tail, ind_true, not_true, and_false, ind_false]
    ring
  · -- An external argument.
    have external : C.logWeight t w = logb 2 1.035 := by
      rw [logWeight, C.weight_external tail]
      norm_num
    simp only [surplus, head, tail, ind_true, not_false_eq_true, and_true, ind_false, external]
    ring
  · -- The output of a top gate.
    simp [IsFresh, head, tail, bits_code, chance, logWeight, logb_div (C.weight_pos _ w).ne' two_ne_zero,
      logb_self_eq_one one_lt_two, -IsAnd]
  · simp [IsFresh, head, tail, C.isModest_code.away t w head tail, -IsAnd]

/-- The parts of the three wires at an AND gate add up to its balance, or more. -/
theorem balance_le (and : C.IsAnd (.gate g)) (t : BitString n) :
    C.balance g t ≤ C.surplus t (D.arg g true) + C.surplus t (D.arg g false) + C.logWeight t (.gate g) := by
  -- The table's formula for the balance, in terms of the wires.
  let p (w : D.Wire) := C.chance w t (C.val t w)
  let q (w : D.Wire) := C.weight (C.val t w) w
  have expand : (C.shape g).balance (C.factor t g false, C.factor t g true) =
      2 * p (D.arg g false) * (2 * p (D.arg g true)) * q (.gate g) /
        (q (D.arg g false) * q (D.arg g true) * 1.019 ^ (C.shape g).rank) := by
    have receives (i) := C.weight_source (w := D.arg g i) (by rwa [D.head_arg]) (C.val t (D.arg g i)) (C.negation g i)
    simp only [p, q, C.chance_arg and, C.weight_gate and, C.val_add_offset and, ← receives]
    rfl
  -- Take logarithms.
  have cast : ((1.019 : ℚ) : ℝ) = 1.019 := by norm_num
  have ne : (1.019 : ℝ) ≠ 0 := by norm_num
  simp only [balance, expand, p, q, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, cast]
  simp only [logb_div, logb_mul, logb_pow, ne_eq, mul_eq_zero, pow_ne_zero _ ne, (C.weight_pos _ _).ne',
    (C.chance_pos _ t _).ne', two_ne_zero, or_self, not_false_eq_true, logb_self_eq_one one_lt_two, surplus, logWeight,
    bits_code, Shape.rank, Nat.cast_add]
  -- The rank counts the fresh arguments.
  have fair (i) : ind (C.IsFresh (D.arg g i)) ≤ ((C.shape g).fair i).toNat := by
    by_cases fresh : C.IsFresh (D.arg g i)
    · simp [fresh, fresh.fair]
    · simp [fresh]
  linarith [mul_le_mul_of_nonneg_left (add_le_add (fair false) (fair true))
    (logb_nonneg one_lt_two (by norm_num) : 0 ≤ logb 2 1.019)]

theorem sum_into_and (φ : D.Wire → ℝ) :
    ∑ w, ind (C.IsAnd (D.head w)) * φ w = ∑ g with C.IsAnd (.gate g), (φ (D.arg g true) + φ (D.arg g false)) := by
  rw [D.sum_port, ← sum_ind_mul]
  simp only [D.head_arg, D.head_stem, mul_add]
  simp [Drawing.head, Port.vertex]

theorem sum_from_and (φ : D.Wire → ℝ) :
    ∑ w, ind (C.IsAnd (D.tail w)) * φ w = ∑ g with C.IsAnd (.gate g), φ (.gate g) := by
  rw [D.sum_wire, ← sum_ind_mul]
  simp

/-- The code saves at least `W log κ + F log λ + Δ` bits, where `Δ` is the sum of the balances. -/
theorem le_saving (t : BitString n) :
    logb 2 1.035 * C.externalCount + logb 2 1.019 * C.freshCount + ∑ g with C.IsAnd (.gate g), C.balance g t ≤
      ∑ w, (1 - C.code.bits t w) := by
  simp only [C.saving_eq, sum_add_distrib, ← mul_sum]
  rw [C.sum_into_and, C.sum_from_and, ← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun g hg => C.balance_le (mem_filter.1 hg).2 t)

/-! ## The balances form a submartingale with small steps -/

theorem balance_shape_pos (g : D.Gate) (p : F2 × F2) : (0 : ℝ) < (C.shape g).balance p :=
  Rat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (Shape.balance_mem _ (C.valid g) p).1)

/-- A gate gains or loses at most one bit. -/
theorem abs_balance_le (g : D.Gate) (t : BitString n) : |C.balance g t| ≤ 1 := by
  obtain ⟨lower, upper⟩ := Shape.balance_mem _ (C.valid g) (C.factor t g false, C.factor t g true)
  rw [balance, abs_le, le_logb_iff_rpow_le one_lt_two (C.balance_shape_pos ..),
    logb_le_iff_le_rpow one_lt_two (C.balance_shape_pos ..), rpow_neg_one, rpow_one]
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).2 lower, by exact_mod_cast upper⟩

/-- On average over the changes `δ d` of the input that flip its arguments, a gate makes no loss. -/
theorem sum_balance_nonneg {δ : F2 × F2 → BitString n} (flip : ∀ d ∈ C.flips g, C.IsFlip g (δ d) d) (t : BitString n) :
    0 ≤ ∑ d ∈ C.flips g, C.balance g (t + δ d) := by
  have shifted (d) (hd : d ∈ C.flips g) :
      C.balance g (t + δ d) = logb 2 ((C.shape g).balance ((C.factor t g false, C.factor t g true) + d)) := by
    simp only [balance, factor, (flip d hd t).2, cond, add_right_comm _ d.1, add_right_comm _ d.2]
    rfl
  rw [sum_congr rfl shifted, ← logb_prod _ _ fun _ _ => (C.balance_shape_pos ..).ne']
  exact logb_nonneg one_lt_two (by exact_mod_cast Shape.one_le_prod_balance _ (C.valid g) _)

/-- By the Azuma–Hoeffding inequality, the sum of the balances is rarely far below zero. -/
theorem pr_sum_balance_le {d m : ℝ} (hd : 0 ≤ d) (size : D.size ≤ m) :
    ((unif (BitString n)).pr fun t => ∑ g with C.IsAnd (.gate g), C.balance g t ≤ -d) ≤ exp (-(d ^ 2 / (2 * m))) := by
  refine pr_sum_le_of_shifts (order := fun g => D.place (.gate g)) (fun _ _ h => Vertex.gate.inj (D.place_injective h))
    (fun g _ => C.abs_balance_le g) (fun g _ => ?_) hd ((Nat.cast_le.2 (card_le_univ _)).trans size)
  -- A random flip of the gate `g` leaves the earlier balances alone.
  choose! δ flip using fun d => (C.mem_flips (g := g) (d := d)).1
  have nonempty : (C.flips g).Nonempty := ⟨0, C.zero_mem_flips⟩
  refine ⟨(unifOn (C.flips g) nonempty).map δ, fun t => ?_, fun _ h c hc earlier t => ?_⟩
  · rw [Law.ex_map, ex_unifOn]
    exact div_nonneg (C.sum_balance_nonneg flip t) (Nat.cast_nonneg _)
  · obtain ⟨d, hd, rfl⟩ := Law.mem_support_map.1 h
    rw [support_unifOn] at hd
    simp only [balance, factor, (flip d hd).val_earlier (mem_filter.1 hc).2 earlier]

/-- **Lemma 9.4.** If nearly `n` arguments are fresh, then on all but a fraction `exp (-3 ε n)` of the inputs the code
saves `0.126 n + 0.0496 (W - 2 n)` bits. -/
theorem pr_saving_lt (hn : 0 < n) (size : D.size ≤ 5.23 * (n : ℝ)) (fresh : n - n / 10 ^ 6 ≤ C.freshCount) :
    ((unif (BitString n)).pr fun t => ∑ w, (1 - C.code.bits t w) < 0.126 * n + 0.0496 * (C.externalCount - 2 * n)) ≤
      exp (-(3 * n / 10 ^ 9)) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have W : 0 ≤ C.externalCount := sum_ind_nonneg _ _
  have F : 0 ≤ C.freshCount := sum_ind_nonneg _ _
  calc
    _ ≤ (unif (BitString n)).pr fun t => ∑ g with C.IsAnd (.gate g), C.balance g t ≤ -(n / 5000) :=
      Law.pr_mono _ fun t lt => by
        linarith [C.le_saving t, mul_le_mul_of_nonneg_right le_logb_kappa W,
          mul_le_mul_of_nonneg_right le_logb_lambda F]
    _ ≤ exp (-((n / 5000) ^ 2 / (2 * (5.23 * n)))) := C.pr_sum_balance_le (by positivity) size
    _ ≤ _ := by
      rw [exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith [sq_nonneg (n : ℝ)]

end Circuit

end FiveNGates
