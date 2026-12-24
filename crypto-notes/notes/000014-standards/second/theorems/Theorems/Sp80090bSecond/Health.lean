import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Bernstein
import Theorems.Sp80090bSecond.Entropy

/-! # SP 800-90B, second text: the binomial distribution, the sanity check and the health tests -/
namespace Standards.Sp80090bSecond
open Finset Real
variable {A : Type} [DecidableEq A] {n j : ℕ}

/-! ## The binomial distribution -/

theorem mem_interval {a b i : ℕ} : i ∈ interval a b ↔ a ≤ i ∧ i ≤ b := by simp [interval]; omega

theorem sum_interval {R : Type} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R) :
    ((interval a b).map f).sum = ∑ i ∈ Icc a b, f i := by
  rw [← List.sum_toFinset _ (by exact List.nodup_range')]; congr 1; ext; simp [mem_interval]

theorem countP_interval (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (interval a b).countP (P ·) = #{i ∈ Icc a b | P i} := by
  rw [List.countP_eq_length_filter, interval, ← List.toFinset_card_of_nodup (.filter _ List.nodup_range')]
  congr 1; ext; simp [← mem_interval, interval]

theorem factorial_eq (n : ℕ) : factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [factorial, interval, Nat.add_sub_cancel] at *
    rw [List.range'_concat, List.prod_append, ih]; simp [Nat.factorial_succ]; ring

theorem choose_eq (h : j ≤ n) : choose n j = n.choose j := by
  simp [choose, factorial_eq, Nat.choose_eq_factorial_div_factorial h]

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {p α : R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem exactly_eq (h : j ≤ n) : exactly n p j = (bernsteinPolynomial R n j).eval p := by
  simp [exactly, bernsteinPolynomial, choose_eq h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem atLeast_eq : atLeast n p j = ∑ i ∈ Icc j n, n.choose i * p ^ i * (1 - p) ^ (n - i) := by
  rw [atLeast, sum_interval]; exact sum_congr rfl fun i hi => by rw [exactly, choose_eq (mem_Icc.1 hi).2]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem atLeast_zero : atLeast n p 0 = 1 := by
  have := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at this
  rw [atLeast_eq, ← Nat.range_succ_eq_Icc_zero]; exact (sum_congr rfl fun _ _ => by ring).trans this.symm

theorem atLeast_antitone (h : p ∈ Set.Icc 0 1) : Antitone (atLeast n p) := fun i j hij => by
  have := h.1; have := sub_nonneg.2 h.2
  rw [atLeast_eq, atLeast_eq]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left hij) fun _ _ _ => by positivity

/-- Footnote 10 gives the least `C` with `P(X ≥ C) ≤ α`, for `W` trials. -/
theorem AdaptiveProportion.cutoff_isLeast (W : ℕ) (hα : 0 ≤ α) :
    IsLeast {C | 1 ≤ C ∧ atLeast W p C ≤ α} (cutoff W p α) := by
  set L := (((interval 0 W).map (exactly W p)).scanl (· + ·) 0).tail with hL
  have len : L.length = W + 1 := by simp [hL, interval]
  have get (k) (hk : k < L.length) : L[k] = 1 - atLeast W p (k + 1) := by
    have : ∑ i ∈ Icc 0 W, exactly W p i = ∑ i ∈ range (k + 1), exactly W p i + ∑ i ∈ Icc (k + 1) W, exactly W p i := by
      rw [← sum_union (by simp [disjoint_left]; omega)]; congr 1; ext; simp; omega
    rw [← atLeast_zero (n := W) (p := p), atLeast, atLeast, sum_interval, sum_interval, this, add_sub_cancel_right]
    simp only [hL, List.getElem_tail, List.getElem_scanl, ← List.map_take, ← List.sum_eq_foldl, interval,
      ← List.range_eq_range']
    rw [List.take_range, min_eq_left (by omega), ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have ex : ∃ x ∈ L, decide (1 - α ≤ x) := ⟨L[W], by simp, by simp [get, atLeast_eq, hα]⟩
  have lt := List.findIdx_lt_length_of_exists ex
  refine ⟨⟨Nat.le_add_right .., ?_⟩, fun C hC => ?_⟩
  · have := List.findIdx_getElem (w := lt)
    rw [get, decide_eq_true_eq, sub_le_sub_iff_left] at this
    rwa [cutoff, CRITBINOM, add_comm]
  · by_contra! h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hC.1
    have := List.not_of_lt_findIdx (p := fun x => decide (1 - α ≤ x)) (xs := L) (i := k)
      (by simp only [cutoff, CRITBINOM, ← hL] at h; omega)
    rw [get, decide_eq_false_iff_not, sub_le_sub_iff_left] at this
    exact this hC.2

/-! ## 3.1.4.3 It is sufficient to test the experiment with the highest count -/

theorem X_max_isGreatest {r c : ℕ} (M : Matrix A r c) :
    IsGreatest {k | k = 0 ∨ ∃ trials ∈ experiments M, ∃ x, k = trials.count x} (X_max M) := by
  have (l : List ℕ) : (l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l) ∧ ∀ k ∈ l, k ≤ l.foldr max 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨(max_choice a _).elim (by simp [·]) fun e => e.symm ▸ ih.1.imp id .inr, le_max_left ..,
        fun k hk => le_max_of_le_right (ih.2 k hk)⟩
  refine ⟨(this _).1.imp id fun h => ?_, fun k hk => ?_⟩
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨t, ht, x, -, e⟩ := h; exact ⟨t, ht, x, e.symm⟩
  · obtain rfl | ⟨t, ht, x, rfl⟩ := hk
    · omega
    · by_cases hx : x ∈ t
      · exact (this _).2 _ (List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, List.mem_eraseDups.2 hx, rfl⟩⟩)
      · simp [List.count_eq_zero.2 hx]

theorem SanityCheck.fails_iff (h : p ∈ Set.Icc 0 1) (M : Matrix A 1000 1000) :
    Fails p M ↔ ∃ trials ∈ experiments M, ∃ x, atLeast 1000 p (trials.count x) < 0.01 / 2000 := by
  rw [Fails, show ((5 : ℕ) / (1000000 : ℕ) : R) = 0.01 / 2000 by norm_num]
  refine ⟨fun f => ?_, fun ⟨t, ht, x, f⟩ =>
    (atLeast_antitone h ((X_max_isGreatest M).2 (.inr ⟨t, ht, x, rfl⟩))).trans_lt f⟩
  obtain e | ⟨t, ht, x, e⟩ := (X_max_isGreatest M).1
  · rw [e, atLeast_zero] at f; norm_num at f
  · exact ⟨t, ht, x, e ▸ f⟩

/-! ## Probabilities for independent samples -/

section
variable [Fintype A] [Inhabited A] {q : A → ℝ}

open Classical in
/-- The probability of an event `E` that depends on `L` independent samples with the distribution `q`. -/
noncomputable def Pr (q : A → ℝ) (L : ℕ) (E : Samples A → Prop) : ℝ :=
  ∑ s : Fin L → A with E fun t => if h : t < L then s ⟨t, h⟩ else default, ∏ i, q (s i)

omit [DecidableEq A] in
theorem Pr_succ (L : ℕ) (E : Samples A → Prop) :
    Pr q (L + 1) E = ∑ x, q x * Pr q L fun s => E (Nat.casesOn · x s) := by
  classical
  simp only [Pr, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ => A).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  rw [mul_ite, mul_zero]
  refine if_congr (iff_of_eq (congrArg E (funext fun t => ?_))) (by simp [Fin.prod_univ_succ]) rfl
  cases t <;> simp [Fin.consEquiv]
  split
  · exact Fin.cons_succ (α := fun _ => A) x s ⟨_, _⟩
  · rfl

omit [Fintype A] [Inhabited A] [DecidableEq A] [LinearOrder R] [IsStrictOrderedRing R] in
theorem atLeast_succ : atLeast (n + 1) p (j + 1) = p * atLeast n p j + (1 - p) * atLeast n p (j + 1) := by
  have shift (f : ℕ → R) (a b) : ∑ i ∈ Icc (a + 1) (b + 1), f i = ∑ i ∈ Icc a b, f (i + 1) := by
    rw [← map_add_right_Icc, sum_map]; rfl
  have : ∑ i ∈ Icc (j + 1) n, (n.choose i : R) * p ^ i * (1 - p) ^ (n + 1 - i) =
      ∑ i ∈ Icc (j + 1) (n + 1), (n.choose i : R) * p ^ i * (1 - p) ^ (n + 1 - i) :=
    sum_subset (Icc_subset_Icc_right (by omega)) fun i a b => by
      simp at a b; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  simp only [atLeast_eq, mul_sum]
  rw [sum_congr rfl (g := fun i => (n.choose i : R) * p ^ i * (1 - p) ^ (n + 1 - i)) (s₂ := Icc (j + 1) n) fun i hi => by
    rw [Nat.succ_sub (mem_Icc.1 hi).2, pow_succ]; ring, this, shift, shift, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [Nat.choose_succ_succ]; ring

/-- The number of samples equal to `x` has the binomial distribution. -/
theorem Pr_count (hq : IsDistribution q) (x : A) (L j : ℕ) :
    Pr q L (fun s => j ≤ #{i ∈ range L | s i = x}) = atLeast L (q x) j := by
  induction L generalizing j with
  | zero => cases j <;> simp [Pr, atLeast_eq]
  | succ L ih =>
    have step (y : A) (s : Samples A) : #{i ∈ range (L + 1) | (Nat.casesOn i y s : A) = x} =
        #{i ∈ range L | s i = x} + if y = x then 1 else 0 := by
      simp only [card_filter, sum_range_succ']; rfl
    simp only [Pr_succ, step]
    rw [← add_sum_erase _ _ (mem_univ x), sum_congr rfl (g := fun y => q y * atLeast L (q x) j) fun y hy => by
      simp [(mem_erase.1 hy).1, ih], ← sum_mul, sum_erase_eq_sub (mem_univ x), hq.2]
    cases j with
    | zero => have := ih 0; simp [atLeast_zero] at this ⊢; simp [this]
    | succ j => simp [ih, atLeast_succ]

/-! ## 4.4.1 Repetition Count Test -/

omit [DecidableEq A] in
theorem Pr_equal (q : A → ℝ) (x : A) (L : ℕ) : Pr q L (fun s => ∀ i < L, s i = x) = q x ^ L := by
  induction L with
  | zero => simp [Pr]
  | succ L ih =>
    simp only [Pr_succ, Nat.forall_lt_succ_left]
    rw [sum_eq_single x (fun y _ hy => by simp [hy, Pr]) (by simp)]
    simp [ih, pow_succ']

omit [DecidableEq A] in
/-- Footnote 9. -/
theorem Pr_repetition (hq : IsDistribution q) (C : ℕ) :
    Pr q (C + 1) (fun s => ∀ i < C + 1, s i = s 0) = ∑ x, q x ^ (C + 1) ∧
      ∑ x, q x ^ (C + 1) ≤ 2 ^ (-minEntropy q * C) := by
  refine ⟨by simp only [Pr_succ, Nat.forall_lt_succ_left]; simp [Pr_equal, pow_succ'], ?_⟩
  rw [rpow_mul_natCast (by norm_num), ← mul_one (_ ^ C), ← hq.2, mul_sum]
  exact sum_le_sum fun x _ => by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hq.1 x) (le_two_rpow hq x) C) (hq.1 x)

end

noncomputable def RepetitionCount.realCutoff (α H : ℝ) : ℤ := 1 + ⌈-logb 2 α / H⌉

theorem RepetitionCount.realCutoff_isLeast {α H : ℝ} (hα : 0 < α) (hH : 0 < H) :
    IsLeast {C : ℤ | α ≥ 2 ^ (-H * (C - 1))} (realCutoff α H) := by
  have (C : ℤ) : α ≥ 2 ^ (-H * (C - 1)) ↔ realCutoff α H ≤ C := by
    rw [ge_iff_le, ← le_logb_iff_rpow_le (by norm_num) hα, realCutoff, ← le_sub_iff_add_le', Int.ceil_le, div_le_iff₀ hH]
    push_cast; constructor <;> intro <;> linarith
  exact ⟨(this _).2 le_rfl, fun C => (this C).1⟩

theorem ceil_eq (x : ℚ) : x.ceil = ⌈(x : ℝ)⌉ := by
  rw [Rat.ceil_cast, Rat.ceil_eq_neg_floor_neg, ← neg_neg ⌈x⌉, ← Int.floor_neg]; rfl

theorem RepetitionCount.cutoff_eq (a H : ℚ) (h) : cutoff a H h = realCutoff (2 ^ (-a : ℝ)) H := by
  rw [cutoff, realCutoff, logb_rpow (by norm_num) (by norm_num), neg_neg, ceil_eq, Rat.cast_div]

omit [DecidableEq A] in
/-- For `C ≥ 2`: the last `C` samples are equal. -/
theorem RepetitionCount.signals_iff {C t : ℕ} {s : Samples A} (h : 2 ≤ C) :
    Signals C s t ↔ C ≤ t + 1 ∧ ∀ i < C, s (t - i) = s t := by
  refine ⟨fun ⟨a, _, _, e⟩ => ⟨by omega, fun i hi => ?_⟩, fun ⟨_, e⟩ => ⟨t + 1 - C, by omega, by omega, fun i _ _ => ?_⟩⟩
  · cases i; rfl; exact e _ (by omega) (by omega)
  · simpa [show t - (t - i) = i by omega] using e (t - i) (by omega)

/-! ## 4.4.2 Adaptive Proportion Test -/

namespace AdaptiveProportion
variable {W C m : ℕ} {s : Samples A}

theorem B_eq (i : ℕ) : B W s m i = #{j ∈ Icc 0 i | s (W * m + j) = s (W * m)} := countP_interval ..

theorem B_succ (i : ℕ) : B W s m (i + 1) = B W s m i + if s (W * m + (i + 1)) = s (W * m) then 1 else 0 := by
  simp only [B_eq, ← Nat.range_succ_eq_Icc_zero, card_filter, sum_range_succ _ (i + 1)]

theorem B_zero : B W s m 0 = 1 := by simp [B, interval]

theorem B_monotone : Monotone (B W s m) := monotone_nat_of_le_succ fun i => by rw [B_succ]; omega

/-- The three places of the comparison fail the same windows. -/
theorem windowFails_iff (h : 2 ≤ W) : WindowFails W C s m ↔ ∃ i < W, Signals W C s (W * m + i) := by
  have at_ {i} (hi : i < W) : Signals W C s (W * m + i) ↔ i ≠ 0 ∧ C ≤ B W s m i := by
    rw [Signals, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  exact ⟨fun f => ⟨W - 1, by omega, (at_ (by omega)).2 ⟨by omega, f⟩⟩,
    fun ⟨i, hi, f⟩ => ((at_ hi).1 f).2.trans (B_monotone (by omega))⟩

theorem windowFails_iff_match (h : 2 ≤ C) (hW : 0 < W) :
    WindowFails W C s m ↔ ∃ i < W, SignalsOnMatch W C s (W * m + i) := by
  have at_ {i} (hi : i < W) :
      SignalsOnMatch W C s (W * m + i) ↔ (i ≠ 0 ∧ C ≤ B W s m i) ∧ s (W * m + i) = s (W * m) := by
    rw [SignalsOnMatch, Signals, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div hW, Nat.div_eq_of_lt hi, add_zero]
  refine ⟨fun f => ?_, fun ⟨i, hi, f⟩ => ((at_ hi).1 f).1.2.trans (B_monotone (by omega))⟩
  have (k) (hk : k < W) (f : C ≤ B W s m k) : ∃ i < W, SignalsOnMatch W C s (W * m + i) := by
    induction k with
    | zero => rw [B_zero] at f; omega
    | succ k ih =>
      by_cases e : s (W * m + (k + 1)) = s (W * m)
      · exact ⟨_, hk, (at_ hk).2 ⟨⟨by omega, f⟩, e⟩⟩
      · exact ih (by omega) (by simpa [B_succ, e] using f)
  exact this _ (by omega) f

/-- The prose asks for one more sample than the steps. -/
theorem inProse_iff : WindowFailsInProse W C s m ↔ WindowFails W (C + 1) s m := by
  rw [WindowFailsInProse, WindowFails, B, interval, interval, Nat.sub_zero, List.range'_succ]; simp

/-- The extension catches either value of a binary source. -/
theorem extended_iff {s : Samples Bool} (h : 0 < W) :
    WindowFailsExtended W C s m ↔ ∃ x, C ≤ #{j ∈ range W | s (W * m + j) = x} := by
  obtain ⟨W, rfl⟩ := Nat.exists_eq_add_one.2 h
  have := card_filter_add_card_filter_not (s := range (W + 1)) fun j => s ((W + 1) * m + j) = s ((W + 1) * m)
  simp only [WindowFailsExtended, WindowFails, B_eq, ← Nat.range_succ_eq_Icc_zero, Nat.add_sub_cancel, Bool.exists_bool]
  cases e : s ((W + 1) * m) <;> simp [e] at this ⊢ <;> omega

/-- `Pr(B ≥ C)` for `B` as in the steps: the first sample chooses the value, and `W - 1` trials follow. -/
theorem Pr_windowFails [Fintype A] [Inhabited A] {q : A → ℝ} (hq : IsDistribution q) (W C : ℕ) :
    Pr q (W + 1) (WindowFails (W + 1) (C + 1) · 0) = ∑ x, q x * atLeast W (q x) C := by
  simp only [Pr_succ, ← Pr_count hq, WindowFails, B_eq, ← Nat.range_succ_eq_Icc_zero, Nat.add_sub_cancel, card_filter,
    sum_range_succ']
  simp

theorem atLeast_mono {p' : R} (h : p ∈ Set.Icc 0 1) (h' : p' ∈ Set.Icc p 1) (n j : ℕ) :
    atLeast n p j ≤ atLeast n p' j := by
  induction n generalizing j with
  | zero => cases j <;> simp [atLeast_eq]
  | succ n ih =>
    cases j with
    | zero => simp [atLeast_zero]
    | succ j =>
      rw [atLeast_succ, atLeast_succ]
      nlinarith [mul_nonneg h.1 (sub_nonneg.2 (ih j)), mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 (ih (j + 1))),
        mul_nonneg (sub_nonneg.2 h'.1) (sub_nonneg.2 (atLeast_antitone (n := n) ⟨h.1.trans h'.1, h'.2⟩ j.le_succ))]

/-- A binomial coefficient and the numerator of `atLeast n (a / (a + b)) (n - m)`, for the kernel to compute. -/
private def tail (n a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, a ^ n)
  | m + 1 => let (c, s) := tail n a b m; let c := c * (n - m) / (m + 1); (c, s + c * a ^ (n - (m + 1)) * b ^ (m + 1))

private theorem tail_eq (n a d j : ℕ) (h : j ≤ n ∧ a ≤ d ∧ 0 < d) :
    atLeast n (a / d : ℝ) j = (tail n a (d - a) (n - j)).2 / d ^ n := by
  have eq (m) : tail n a (d - a) m = (n.choose m, ∑ i ∈ range (m + 1), n.choose i * a ^ (n - i) * (d - a) ^ i) := by
    induction m with
    | zero => simp [tail]
    | succ m ih => rw [tail, ih, sum_range_succ _ (m + 1)]; simp [← Nat.choose_succ_right_eq]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast h.2.2.ne'
  rw [eq, atLeast_eq, Nat.cast_sum, sum_div]
  refine sum_nbij' (n - ·) (n - ·) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) fun i hi => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.1 hi).2
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub h.2.1, one_sub_div this, div_pow, pow_add]
  rw [Nat.choose_symm_add]; field_simp

/-- With `B` as in the steps, a uniform source exceeds `α = 2^(-20)` at four cutoffs of Table 2. -/
theorem table2_steps {W H C : ℕ} (h : (W, H, C) ∈ [(1024, 1, 589), (512, 2, 177), (512, 4, 62), (512, 8, 13)]) :
    1 / 2 ^ 20 < Pr (fun _ : Fin (2 ^ H) => 1 / 2 ^ H) W (WindowFails W C · 0) := by
  have (W H C : ℕ) (h : C ≤ W ∧ (2 ^ H) ^ W < (tail W 1 (2 ^ H - 1) (W - C)).2 * 2 ^ 20) :
      1 / 2 ^ 20 < Pr (fun _ : Fin (2 ^ H) => 1 / 2 ^ H) (W + 1) (WindowFails (W + 1) (C + 1) · 0) := by
    have e := tail_eq W 1 (2 ^ H) C ⟨h.1, Nat.one_le_two_pow, by positivity⟩
    push_cast at e
    rw [Pr_windowFails ⟨fun _ => by positivity, by simp⟩, ← sum_mul, e, div_lt_iff₀ (by positivity)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; exact_mod_cast h.2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h <;>
    exact this _ _ _ (by decide +kernel)

/-- Table 2 follows footnote 10. The proof encloses `2^(-H)` between `k / 2^24` and `(k + 1) / 2^24`. -/
theorem table2 {W C : ℕ} {H : ℚ} (h : (W, H, C) ∈ Table2) : cutoff W ((2 : ℝ) ^ (-H : ℝ)) (1 / 2 ^ 20) = C := by
  have (k W C : ℕ) (H : ℚ) (h : 0 ≤ H.num ∧ k < 2 ^ 24 ∧ C < W ∧
      k ^ H.den * 2 ^ H.num.toNat ≤ (2 ^ 24) ^ H.den ∧ (2 ^ 24) ^ H.den ≤ (k + 1) ^ H.den * 2 ^ H.num.toNat ∧
      (tail W (k + 1) (2 ^ 24 - (k + 1)) (W - (C + 1))).2 * 2 ^ 20 ≤ (2 ^ 24) ^ W ∧
      (2 ^ 24) ^ W < (tail W k (2 ^ 24 - k) (W - C)).2 * 2 ^ 20) :
      cutoff W ((2 : ℝ) ^ (-H : ℝ)) (1 / 2 ^ 20) = C + 1 := by
    obtain ⟨h0, hk, hC, lo, hi, yes, no⟩ := h
    generalize hd : 2 ^ 24 = d at *
    have pos : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
    have pow : ((2 : ℝ) ^ (-H : ℝ)) ^ H.den * 2 ^ H.num.toNat = 1 := by
      rw [← rpow_mul_natCast (by norm_num), ← rpow_natCast, ← rpow_add (by norm_num), ← Int.cast_natCast H.num.toNat,
        Int.toNat_of_nonneg h0, neg_mul, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.mul_den_eq_num]
      simp
    have lo : (k / d : ℝ) ≤ 2 ^ (-H : ℝ) := by
      refine le_of_pow_le_pow_left₀ H.den_nz (by positivity) (le_of_mul_le_mul_right ?_ (pow_pos two_pos H.num.toNat))
      rw [pow, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]; exact_mod_cast lo
    have hi : 2 ^ (-H : ℝ) ≤ ((k + 1 : ℕ) / d : ℝ) := by
      refine le_of_pow_le_pow_left₀ H.den_nz (by positivity) (le_of_mul_le_mul_right ?_ (pow_pos two_pos H.num.toNat))
      rw [pow, div_pow, div_mul_eq_mul_div, one_le_div (by positivity)]; exact_mod_cast hi
    have one : 2 ^ (-H : ℝ) ≤ (1 : ℝ) ∧ ((k + 1 : ℕ) / d : ℝ) ≤ 1 :=
      have := (div_le_one pos).2 (by exact_mod_cast hk : ((k + 1 : ℕ) : ℝ) ≤ d); ⟨hi.trans this, this⟩
    have yes : atLeast W ((k + 1 : ℕ) / d : ℝ) (C + 1) ≤ 1 / 2 ^ 20 := by
      rw [tail_eq _ _ _ _ (by omega), div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast yes
    have no : 1 / 2 ^ 20 < atLeast W (k / d : ℝ) C := by
      rw [tail_eq _ _ _ _ (by omega), div_lt_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast no
    refine (cutoff_isLeast W (by positivity)).unique
      ⟨⟨by omega, (atLeast_mono ⟨by positivity, one.1⟩ ⟨hi, one.2⟩ ..).trans yes⟩, fun C' h => ?_⟩
    by_contra! lt
    exact absurd (no.trans_le ((atLeast_mono ⟨by positivity, lo.trans one.1⟩ ⟨lo, one.1⟩ ..).trans
      ((atLeast_antitone ⟨by positivity, one.1⟩ (by omega)).trans h.2))) (lt_irrefl _)
  simp only [Table2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h
  · exact this 14605414 _ _ _ (by decide +kernel)
  · exact this 12714752 _ _ _ (by decide +kernel)
  · exact this 11068834 _ _ _ (by decide +kernel)
  · exact this 9635980 _ _ _ (by decide +kernel)
  · exact this 8388608 _ _ _ (by decide +kernel)
  · exact this 11863283 _ _ _ (by decide +kernel)
  · exact this 8388608 _ _ _ (by decide +kernel)
  · exact this 4194304 _ _ _ (by decide +kernel)
  · exact this 1048576 _ _ _ (by decide +kernel)
  · exact this 65536 _ _ _ (by decide +kernel)

end AdaptiveProportion

/-! ## 4.5 Criteria for other tests. `T s t` says that the test signals when it has read sample `t`. -/

/-- Criterion a, for a test that signals on every such sequence. -/
def DetectsStuck (H : ℝ) (T : Samples A → ℕ → Prop) : Prop :=
  ∀ s start, (∀ i ≤ ⌈100 / H⌉₊, s (start + i) = s start) → ∃ t ≤ start + ⌈100 / H⌉₊, T s t

/-- Criterion b, for a degraded source with independent samples. -/
def DetectsBias [Fintype A] [Inhabited A] (H : ℝ) (T : Samples A → ℕ → Prop) : Prop :=
  ∀ q, IsDistribution q → (∃ x, 2 ^ (-H / 2) ≤ q x) → 1 / 2 ≤ Pr q 50000 fun s => ∃ t < 50000, T s t

theorem stuckLength_eq (H : ℚ) (h) : stuckLength H h = ⌈(100 / H : ℝ)⌉₊ := by
  have : (0 : ℝ) < H := by exact_mod_cast h
  rw [Int.natCast_ceil_eq_ceil (by positivity), stuckLength, ceil_eq]; simp

omit [DecidableEq A] in
/-- The Repetition Count Test meets criterion a if `α ≥ 2^(-100)`. -/
theorem RepetitionCount.detectsStuck {α H : ℝ} {C : ℕ} (hα : 2 ^ (-100 : ℝ) ≤ α) (hH : 0 < H)
    (hC : C = realCutoff α H) : DetectsStuck H (Signals (A := A) C) := fun s start e => by
  have pos : 0 < ⌈100 / H⌉₊ := Nat.ceil_pos.2 (by positivity)
  have : (C : ℤ) ≤ 1 + ⌈100 / H⌉₊ := by
    rw [hC, Int.natCast_ceil_eq_ceil (by positivity), realCutoff]
    gcongr
    rw [neg_le, le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) hα)]; exact hα
  refine ⟨_, le_rfl, start, by omega, by omega, fun i _ hi => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [e k (by omega), e _ le_rfl]

end Standards.Sp80090bSecond
