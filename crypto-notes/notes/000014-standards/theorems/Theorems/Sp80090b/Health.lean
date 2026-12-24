import Theorems.Sp80090b.Entropy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff

/-! What the health tests detect, and how often they signal on a source whose samples are independent. -/
namespace Standards.Sp80090b
open Real Finset
variable {A : Type} [DecidableEq A]

/-- The probability that `n` independent samples with the distribution `p` have the property `E`. -/
noncomputable def Pr [Fintype A] (p : A → ℝ) (n : ℕ) (E : (Fin n → A) → Prop) [DecidablePred E] : ℝ :=
  ∑ s with E s, ∏ i, p (s i)

/-! ## 4.4.1 Repetition count test -/

namespace RepetitionCount

/-- `B` is the length of the run that ends at sample `i`. -/
theorem le_count (C : ℕ) (next : ℕ → A) (i n : ℕ) : (state C next i).1 = next i ∧
    (n + 1 ≤ (state C next i).2.1 ↔ n ≤ i ∧ ∀ j ≤ n, next (i - j) = next i) := by
  induction i generalizing n with
  | zero => simp [state]
  | succ i ih =>
    have := (ih 0).1
    simp only [state, this]
    cases n with
    | zero => split <;> simp_all
    | succ n =>
      split <;> rename_i e
      · simp only [e, true_and, Nat.add_le_add_iff_right, (ih n).2, and_congr_right_iff]
        refine fun _ => ⟨fun h j hj => ?_, fun h j hj => by simpa using h (j + 1) (by omega)⟩
        cases j with
        | zero => exact e
        | succ j => simpa using h j (by omega)
      · exact ⟨rfl, by simp, fun h => absurd (by simpa using (h.2 1 (by omega)).symm) e⟩

/-- The test signals where `C` consecutive samples are identical. -/
theorem test_iff {C : ℕ} (hC : 1 ≤ C) (next : ℕ → A) (i : ℕ) :
    test (C + 1) next i ↔ C ≤ i ∧ ∀ j ≤ C, next (i - j) = next i := by
  rw [← (le_count (C + 1) next i C).2]
  cases i <;> simp only [test, state]
  · simp; omega
  · split <;> simp; omega

variable {α H : ℝ} (h : ((0 : ℕ) : ℝ) < α ∧ α < (1 : ℕ) ∧ ((0 : ℕ) : ℝ) < H)

theorem cutoff_isLeast : IsLeast {C : ℕ | α ≥ 2 ^ (-H * (C - 1))} (cutoff α H h) := by
  have ⟨a, b, c⟩ : 0 < α ∧ α < 1 ∧ 0 < H := by simpa using h
  have key (C : ℕ) : α ≥ 2 ^ (-H * (C - 1)) ↔ 1 + ⌈-logb 2 α / H⌉₊ ≤ C := by
    have : 0 < ⌈-logb 2 α / H⌉₊ := Nat.ceil_pos.2 (div_pos (neg_pos.2 (logb_neg one_lt_two a b)) c)
    rw [ge_iff_le, ← le_logb_iff_rpow_le one_lt_two a]
    cases C with
    | zero => simp; linarith [logb_neg one_lt_two a b]
    | succ C => rw [add_comm 1, Nat.add_le_add_iff_right, Nat.ceil_le, div_le_iff₀ c]; simp [neg_le, mul_comm]
  exact ⟨(key _).2 le_rfl, fun C hC => (key C).1 hC⟩

theorem cutoff_examples : (∃ h, cutoff (2 ^ (-20 : ℝ) : ℝ) 2 h = 11) ∧ ∃ h, cutoff (2 ^ (-40 : ℝ) : ℝ) 8 h = 6 := by
  simp only [cutoff, exists_prop, numeral_zero, numeral_one, Functions.ceil, Functions.log2,
    logb_rpow two_pos (show (2 : ℝ) ≠ 1 by simp)]
  norm_num

/-- Footnote 9: with the cutoff, the test signals on the `C`-th sample with probability at most `α`. -/
theorem false_positive [Fintype A] {p : A → ℝ} (sum : ∑ a, p a = 1) (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 2 ^ (-H)) {C : ℕ}
    (hC : cutoff α H h = C + 1) : Pr p (C + 1) (fun s => test (C + 1) (s <| .ofNat _ ·) C) ≤ α := by
  have ⟨a, b, c⟩ : 0 < α ∧ α < 1 ∧ 0 < H := by simpa using h
  have least : α ≥ 2 ^ (-H * ((C + 1 : ℕ) - 1)) := (hC ▸ cutoff_isLeast h).1
  have C1 : 1 ≤ C := Nat.pos_of_ne_zero fun e => by simp [e] at least; linarith
  have : Pr p (C + 1) (fun s => test (C + 1) (s <| .ofNat _ ·) C) ≤ ∑ a, p a ^ (C + 1) := by
    refine (sum_le_sum_of_subset_of_nonneg (t := univ.image fun a _ => a) (fun s hs => ?_) fun s _ _ => ?_).trans_eq ?_
    · refine mem_image.2 ⟨s (.ofNat _ C), mem_univ _, funext fun i => ?_⟩
      have := ((test_iff C1 ..).1 (mem_filter.1 hs).2).2 (C - i) (by omega)
      rw [← this, Nat.sub_sub_self (by omega), Fin.ofNat_val_eq_self]
    · exact prod_nonneg fun _ _ => (hp _).1
    · rw [sum_image fun a _ b _ e => congrFun e 0]; simp
  refine this.trans (le_trans ?_ least)
  rw [Nat.cast_succ, add_sub_cancel_right, rpow_mul_natCast two_pos.le, ← one_mul (_ ^ C), ← sum, sum_mul]
  exact sum_le_sum fun a _ => by rw [pow_succ']; gcongr <;> simp [hp]

/-- 4.5, criterion a: the test meets it with certainty if `α ≥ 2⁻¹⁰⁰`. -/
theorem criterion_a (hα : 2 ^ (-100 : ℝ) ≤ α) (next : ℕ → A) (i : ℕ) (hi : ⌈100 / H⌉₊ ≤ i)
    (run : ∀ j ≤ ⌈100 / H⌉₊, next (i - j) = next i) : test (cutoff α H h) next i := by
  have ⟨a, b, c⟩ : 0 < α ∧ α < 1 ∧ 0 < H := by simpa using h
  have : ⌈-logb 2 α / H⌉₊ ≤ ⌈100 / H⌉₊ := by
    gcongr; rwa [neg_le, le_logb_iff_rpow_le one_lt_two a]
  rw [show cutoff α H h = ⌈-logb 2 α / H⌉₊ + 1 from add_comm ..,
    test_iff (Nat.ceil_pos.2 (div_pos (neg_pos.2 (logb_neg one_lt_two a b)) c))]
  exact ⟨by omega, fun j _ => run j (by omega)⟩

end RepetitionCount

/-! ## 4.4.2 Adaptive proportion test -/

namespace AdaptiveProportion

/-- `B` counts the samples of the window so far that equal the first. -/
theorem state_eq (C : ℕ) (next : ℕ → A) (i : ℕ) : state C next i =
    let B := #{j ∈ range (i + 1) | next j = next 0}
    (next 0, B, decide (i ≠ 0 ∧ C ≤ B)) := by
  induction i with
  | zero => simp [state, filter_singleton]
  | succ i ih =>
    simp only [state, ih, range_add_one (n := i + 1), filter_insert, eq_comm (a := next 0)]
    split <;> simp

theorem test_iff (C W : ℕ) [NeZero W] (next : ℕ → A) (w : ℕ) (i : Fin W) : test C W next (W * w + i) ↔
    i.val ≠ 0 ∧ C ≤ #{j ∈ range (i + 1) | next (W * w + j) = next (W * w)} := by
  have : ((W * w + i.val : ℕ) mod W).val = i := by
    simp only [Standards.mod]; norm_cast; simp [Nat.mod_eq_of_lt]
  simp only [test, current, state_eq, this, Nat.mul_add_div (NeZero.pos W), Nat.div_eq_of_lt i.isLt]
  simp

/-- The extended test catches either value in the window in which it occurs `C` times. -/
theorem extendedTest_iff (C W : ℕ) (hW : 1 ≤ W) (next : ℕ → Bool) (w : ℕ) :
    extendedTest C (W + 1) next ((W + 1) * w + W) ↔ ∃ b, C ≤ #{j ∈ range (W + 1) | next ((W + 1) * w + j) = b} := by
  have : (((W + 1) * w + W : ℕ) mod (W + 1)).val = W := by
    simp only [Standards.mod]; norm_cast; simp
  simp only [extendedTest, current, state_eq, this, Nat.mul_add_div W.succ_pos, Nat.div_eq_of_lt W.lt_succ_self]
  have := card_filter_add_card_filter_not (s := range (W + 1)) fun j => next ((W + 1) * w + j) = true
  cases next ((W + 1) * w + 0) <;> simp at this ⊢ <;> omega

/-- The cumulative binomial distribution. -/
noncomputable def cumulative (n : ℕ) (p : ℝ) (x : ℕ) : ℝ := ∑ j ∈ range (x + 1), n.choose j * p ^ j * (1 - p) ^ (n - j)

theorem cumulative_add_tail {n x : ℕ} (p : ℝ) (h : x ≤ n) : cumulative n p x + tail n p (x + 1) = 1 := by
  rw [tail_eq, cumulative, range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_consecutive _ (by omega) (by omega),
    ← range_eq_Ico]
  exact (sum_congr rfl fun _ _ => by ring).trans ((add_pow p (1 - p) n).symm.trans (by simp))

theorem CRITBINOM_isLeast (n : ℕ) (p c : ℝ) (h) : IsLeast {x | x ≤ n ∧ c ≤ cumulative n p x} (CRITBINOM n p c h) := by
  have loop (m k : ℕ) (e : k + m = n) : IsLeast {x | k ≤ x ∧ x ≤ n ∧ c ≤ cumulative n p x}
      ((forIn (m := Id) (List.range' k m) (none, ∑ j ∈ range k, n.choose j * p ^ j * (1 - p) ^ (n - j)) fun x s =>
        if s.2 + binomial n p x ≥ c then pure (.done (some x, s.2 + binomial n p x))
        else pure (.yield (none, s.2 + binomial n p x))).run.1.getD n) := by
    induction m generalizing k with
    | zero =>
      have := cumulative_add_tail p (le_refl n)
      exact ⟨⟨e.le, le_rfl, by simp [tail_eq] at this h ⊢; linarith⟩, fun x hx => e ▸ hx.1⟩
    | succ m ih =>
      rw [List.range'_succ, List.forIn_cons, binomial_eq (by omega), ← sum_range_succ
        (fun j => n.choose j * p ^ j * (1 - p) ^ (n - j))]
      split <;> rename_i hc
      · exact ⟨⟨le_rfl, by simp; omega, hc⟩, fun x hx => hx.1⟩
      · have ⟨a, b⟩ := ih (k + 1) (by omega)
        exact ⟨⟨Nat.le_of_succ_le a.1, a.2⟩, fun x hx => b ⟨hx.1.lt_of_ne fun e => hc (e ▸ hx.2.2), hx.2⟩⟩
  have := loop n 0 (by simp)
  simp only [Nat.zero_le, true_and, sum_range_zero, ← List.range_eq_range'] at this
  convert this using 1
  simp only [CRITBINOM, numeral_zero, Id.run, bind, ← List.map_coe_finRange_eq_range, List.forIn_map]
  split <;> simp_all [pure]

/-- The cutoff is the least `C` such that a symbol of probability `2⁻ᴴ` occurs `C` times or more among `W` samples with
probability at most `α`. -/
theorem cutoff_isLeast (W : ℕ) {α : ℝ} (H : ℝ) (h) :
    IsLeast {C | 1 ≤ C ∧ C ≤ W + 1 ∧ tail W (2 ^ (-H)) C ≤ α} (cutoff W α H h) := by
  have ⟨a, b⟩ := CRITBINOM_isLeast W (2 ^ (-H)) _ h
  have key x (hx : x ≤ W) := cumulative_add_tail (2 ^ (-H) : ℝ) hx
  rw [show cutoff W α H h = CRITBINOM W (2 ^ (-H)) _ h + 1 from add_comm ..]
  generalize CRITBINOM W _ _ h = x at *
  rw [numeral_one] at a b
  refine ⟨⟨by simp, by simpa using a.1, by linarith [key _ a.1, a.2]⟩, ?_⟩
  rintro (_ | C) ⟨_, c, d⟩; · omega
  exact Nat.succ_le_succ (b ⟨by omega, by linarith [key C (by omega)]⟩)

/-- The number of occurrences of a symbol has the binomial distribution. -/
theorem Pr_count [Fintype A] {p : A → ℝ} (sum : ∑ a, p a = 1) (n x : ℕ) (a : A) :
    Pr p n (fun s => x ≤ #{i | s i = a}) = tail n (p a) x := by
  open Polynomial in
  have poly : ∑ s : Fin n → A, C (∏ i, p (s i)) * X ^ #{i | s i = a} = (C (p a) * X + C (1 - p a)) ^ n := by
    have : ∑ b, C (p b) * X ^ (if b = a then 1 else 0) = C (p a) * X + C (1 - p a) := by
      rw [← sum, ← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ p (mem_univ a), add_sub_cancel_left, map_sum]
      exact congrArg₂ _ (by simp) (sum_congr rfl fun b hb => by simp [ne_of_mem_erase hb])
    rw [← this, ← Fin.prod_const, prod_univ_sum]
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, card_filter, map_prod, Fintype.piFinset_univ]
  have one (j : ℕ) (hj : j ≤ n) : ∑ s : Fin n → A with #{i | s i = a} = j, ∏ i, p (s i) =
      n.choose j * p a ^ j * (1 - p a) ^ (n - j) := by
    have := congrArg (·.coeff j) poly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, add_pow, mul_pow, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, ite_mul, zero_mul, sum_ite_eq, mem_range] at this
    simp only [sum_filter, eq_comm (b := j), this, Nat.lt_succ_of_le hj, ite_true]
    ring
  rw [tail_eq, Pr, ← sum_fiberwise_of_maps_to (t := Icc x n) (g := fun s => #{i | s i = a})]
  · refine sum_congr rfl fun j hj => ?_
    rw [← one j (mem_Icc.1 hj).2, filter_filter]
    exact sum_congr (filter_congr fun s _ => by have := mem_Icc.1 hj; omega) fun _ _ => rfl
  · exact fun s hs => mem_Icc.2 ⟨(mem_filter.1 hs).2, (card_le_univ _).trans_eq (by simp)⟩

/-- The probability that the test signals at the end of a window of `W + 1` samples. -/
theorem Pr_test [Fintype A] {p : A → ℝ} (sum : ∑ a, p a = 1) (C W : ℕ) (hW : W ≠ 0) :
    Pr p (W + 1) (fun s => test (C + 1) (W + 1) (s <| .ofNat _ ·) W) = ∑ a, p a * tail W (p a) C := by
  have (s : Fin (W + 1) → A) : test (C + 1) (W + 1) (s <| .ofNat _ ·) W ↔ C ≤ #{i : Fin W | s i.succ = s 0} := by
    refine (Iff.trans (by simp) (test_iff (C + 1) (W + 1) (s <| .ofNat _ ·) 0 (.last W))).trans ?_
    simp only [card_filter, ← Fin.sum_univ_eq_sum_range fun j => if s (.ofNat _ _) = _ then 1 else 0]
    simp [Fin.sum_univ_succ, hW, add_comm 1, -sum_boole]
  simp only [← Pr_count sum, Pr, this, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ => A).sum_comp, Fintype.sum_prod_type]
  simp [Fin.prod_univ_succ]

end AdaptiveProportion

/-! ## 6.4 Ranking -/

theorem exists_ranking {n : ℕ} (c : Fin n → ℝ) : ∃ ranked, IsRanking c ranked := by
  let l := (List.finRange n).mergeSort (c · ≥ c ·)
  have := List.pairwise_mergeSort (le := (c · ≥ c ·)) (by grind) (by grind) (List.finRange n)
  exact ⟨⟨l.toArray, by simp [l]⟩, List.mergeSort_perm .., by simpa using this⟩

end Standards.Sp80090b
