import ShannonKEM.DecryptionFailures.NotCovered.Sums
/-! This file bounds the probability that `j` lengths, drawn independently according to the tail
values tabulated in `N`, are over the budget for test patterns in the sense of `Over`. Its main
result, `over_le`, shows that if the table has `most + 1` entries and is nonincreasing, then this
probability, multiplied by `(2 ^ N.s) ^ j`, is at most the natural number
`overN N e eta most c j`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting NoiseLaw ShannonKEM.Tables.Metrics
variable {N : Nums} {most l : ℕ}
theorem sc_mul (a s : ℕ) : (a : ℚ) / (2 ^ s : ℕ) * (2 ^ s : ℕ) = a := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.2 (Nat.two_pow_pos s)))
theorem win_zero : ∀ k lo, win N l k lo 0 = 0
  | 0, lo => by show cond (_ && false) 1 0 = 0; rw [Bool.and_false]; rfl
  | k + 1, lo => by cases lo <;> rfl
/-- The recursion for `win`, by the first length of the sequence. -/
theorem win_succ (k lo hi : ℕ) : (win N l (k + 1) lo hi : ℚ) = ∑ i ∈ Finset.range l, (N.tn i - N.tn (i + 1) : ℕ) * (win N l k (lo - (i + 1)) (hi - (i + 1)) : ℚ) := by
  cases hi with
  | zero => rw [win_zero, sum_range_congr (g := fun _ => 0) _ fun i _ => by rw [Nat.zero_sub, win_zero]; exact Rat.mul_zero _, sum_range_const, Rat.mul_zero]; rfl
  | succ hi =>
    have : win N l (k + 1) lo (hi + 1) = ns (fun i => (N.tn i - N.tn (i + 1)) * win N l k (lo - (i + 1)) (hi + 1 - (i + 1))) l := by cases lo <;> rfl
    rw [this, ns_eq]; exact sum_range_congr _ fun i _ => Rat.natCast_mul ..
theorem tele (f : ℕ → ℚ) (c : ℚ) (d : ℕ) :
    ∑ i ∈ Finset.range d, (f i - f (i + 1)) * c = (f 0 - f d) * c := by
  rw [← Finset.sum_mul, Finset.sum_range_sub']
/-- The sum of those lengths in `r` that are at most `l`. -/
def sm (l : ℕ) (r : List ℕ) : ℕ := (r.map fun x => if l + 1 ≤ x then 0 else x).sum
/-- Cut off at `l` or `l + 1`, the short lengths count in full and each long one counts as the
cutoff. -/
theorem sum_min {v : ℕ} (h : l ≤ v ∧ v ≤ l + 1) : ∀ r : List ℕ, (r.map (min v)).sum = sm l r + r.countP (l + 1 ≤ ·) * v
  | [] => by simp [sm]
  | x :: r => by
    have := sum_min h r
    unfold sm at *
    by_cases q : l + 1 ≤ x <;> simp only [List.map_cons, List.sum_cons, List.countP_cons, q, this, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, Nat.add_mul] <;> omega
/-- If `l + 1` is the least cutoff at which the lengths are over the budget, then the sum of the
short ones lies between `lo` and `hi`. -/
theorem over_split {e eta c : ℕ} {r : List ℕ} (h : Over e eta most c r) : ∃ l, l ≤ most ∧ lo e eta most c l (r.countP (l + 1 ≤ ·)) ≤ sm l r ∧ sm l r < hi e eta c l (r.countP (l + 1 ≤ ·)) := by
  obtain ⟨⟨a, b, d, f⟩, g⟩ := And.intro (Nat.find_spec h) fun l => Nat.find_min' h (m := l)
  generalize Nat.find h = v at a b d f g
  obtain ⟨l, rfl⟩ : ∃ l, v = l + 1 := ⟨v - 1, by omega⟩
  have u := sum_min (l := l) (v := l) (by omega) r
  have w : (r.map (min l)).sum + eta * l ≤ c + e * l := by
    cases l with
    | zero => have : (r.map (min 0)).sum = 0 := by clear u d f g h; induction r <;> simp [*]
              omega
    | succ l => exact Nat.le_of_not_lt fun q => absurd (g (l + 1) ⟨by omega, by omega, Nat.lt_of_lt_of_le d (List.countP_mono_left fun x _ => by simp only [decide_eq_true_eq]; omega), .inr q⟩) (by simp)
  rw [sum_min (l := l) (by omega)] at f
  obtain ⟨y, k⟩ := Nat.le.dest (Nat.le_of_lt d)
  refine ⟨l, by omega, ?_, ?_⟩
  · unfold lo
    cases q : l.beq most
    · have := Nat.ne_of_beq_eq_false q
      rw [← k] at f ⊢; simp only [Bool.cond_false, Nat.add_sub_cancel_left, Nat.add_mul] at f ⊢; omega
    · exact Nat.zero_le _
  · rw [hi, Nat.blt_eq.mpr d]; rw [← k] at u ⊢; simp only [Bool.cond_true, Nat.add_sub_cancel_left, Nat.add_mul] at u ⊢; omega
variable (hl : N.T.length = most + 1) (ht : ∀ l, N.tn (l + 1) ≤ N.tn l)
theorem draw_sum : ∀ (j K : ℕ) (f : ℕ → List ℕ → ℚ), draw N most j (fun r => ∑ i ∈ Finset.range K, f i r) = ∑ i ∈ Finset.range K, draw N most j (f i)
  | 0, _, _ => rfl
  | j + 1, K, f => by
    simp only [draw, draw_sum j, Finset.mul_sum]; exact Finset.sum_comm
include ht
/-- The weight of the length `i + 1`, as a natural number. -/
theorem tmass (i : ℕ) : (N.t (i + 1) - N.t (i + 2)) * (2 ^ N.s : ℕ) = (N.tn i - N.tn (i + 1) : ℕ) := by
  rw [Nat.cast_sub (ht i), ← sc_mul (N.tn i) N.s, ← sc_mul (N.tn (i + 1)) N.s]; show _ = N.t (i + 1) * _ - N.t (i + 2) * _; lin
theorem draw_le : ∀ (j : ℕ) {f g : List ℕ → ℚ}, (∀ r, f r ≤ g r) → draw N most j f ≤ draw N most j g
  | 0, _, _, h => h _
  | j + 1, _, _, h => sum_range_le _ fun i _ => mul_le_mul_of_nonneg_left (draw_le j fun _ => h _) (Rat.le_of_mul_le_mul_right (by rw [tmass ht, Rat.zero_mul]; exact Rat.natCast_nonneg) (Rat.natCast_pos.2 (Nat.two_pow_pos N.s)))
include hl
/-- The weight of this event is a binomial sum over the number `a` of long lengths. -/
theorem draw_win (q : l ≤ most) : ∀ (j : ℕ) (lo hi : ℕ → ℕ), (draw N most j fun r => ind (lo (r.countP (l + 1 ≤ ·)) ≤ sm l r ∧ sm l r < hi (r.countP (l + 1 ≤ ·)))) * ((2 ^ N.s : ℕ) : ℚ) ^ j =
    Bn (N.tn l) 1 j fun a => win N l (j - a) (lo a) (hi a) := by
  intro j
  induction j with
  | zero =>
    intro lo hi
    rw [pow_zero, Rat.mul_one]; show ind (lo 0 ≤ 0 ∧ 0 < hi 0) = (cond ((lo 0).beq 0 && Nat.blt 0 (hi 0)) 1 0 : ℕ)
    cases lo 0 <;> cases hi 0 <;> simp [ind, Nat.blt] <;> rfl
  | succ j ih =>
    intro lo hi
    obtain ⟨d, rfl⟩ := Nat.le.dest q
    rw [draw, Rat.mul_comm, Finset.mul_sum, Nat.add_assoc, Finset.sum_range_add, Bn, Rat.one_mul, Rat.add_comm, Bn_congr (f := fun a => win N l (j + 1 - a) (lo a) (hi a)) j fun a w => by rw [Nat.succ_sub w, win_succ], Bn_sum]
    congr 1
    · rw [sum_range_congr (g := fun i => ((N.tn (l + i) : ℚ) - N.tn (l + (i + 1))) * Bn (N.tn l) 1 j fun a => win N l (j - a) (lo (a + 1)) (hi (a + 1))) _ fun i _ => ?_, tele fun i => N.tn (l + i),
        show N.tn (l + (d + 1)) = 0 by rw [Nums.tn, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl]
      · simp only [Nat.add_sub_add_right, Nat.add_zero]; congr 1; show _ - (0 : ℚ) = _; lin
      · rw [← ih, ← Nat.add_assoc l, ← Nat.cast_sub (ht _), ← tmass ht, pow_succ]
        simp only [List.countP_cons, sm, List.map_cons, List.sum_cons, show l + 1 ≤ l + i + 1 by omega, decide_true, ite_true, Nat.zero_add]; lin
    · refine sum_range_congr _ fun i w => ?_
      rw [Bn_mul, ← ih (fun a => lo a - (i + 1)) fun a => hi a - (i + 1), ← tmass ht, pow_succ]
      simp only [List.countP_cons, sm, List.map_cons, List.sum_cons, show ¬ l + 1 ≤ i + 1 by omega, decide_false, ite_false, Bool.false_eq_true, Nat.add_zero, Nat.sub_le_iff_le_add', Nat.lt_sub_iff_add_lt']; lin
/-- `overN` bounds the paper's G_j(c), after scaling. -/
theorem over_le (e eta c j : ℕ) : (draw N most j fun r => ind (Over e eta most c r)) * ((2 ^ N.s : ℕ) : ℚ) ^ j ≤ overN N e eta most c j := by
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (draw_le ht j (g := fun r => ∑ l ∈ Finset.range (most + 1), ind (lo e eta most c l (r.countP (l + 1 ≤ ·)) ≤ sm l r ∧ sm l r < hi e eta c l (r.countP (l + 1 ≤ ·)))) fun r => ?_)
    (pow_nonneg Rat.natCast_nonneg _)) (le_of_eq ?_)
  · by_cases o : Over e eta most c r
    · obtain ⟨l, q, w⟩ := over_split o
      exact Rat.le_trans (ind_le fun _ => w) (Evaluation.term_le (fun _ => ind_nonneg _) _ (Nat.lt_succ_of_le q))
    · exact Rat.le_trans (ind_le fun w => absurd w o) (Evaluation.term_le (fun _ => ind_nonneg _) _ (Nat.succ_pos _))
  · rw [draw_sum, overN, ns_eq, Rat.mul_comm, Finset.mul_sum]
    refine sum_range_congr _ fun l q => ?_
    rw [Rat.mul_comm, draw_win hl ht (by omega), ns_eq, Bn_congr (g := fun a => if a < j + 1 then _ else 0) j fun a w => (ite_eq_left (Nat.lt_succ_of_le w)).symm, Bn_head]
    exact sum_range_congr _ fun a _ => by rw [pm, one_pow, Rat.mul_one, chF_eq, Rat.natCast_mul, Rat.natCast_mul, Nat.cast_pow]
end ShannonKEM.ReedSolomon
