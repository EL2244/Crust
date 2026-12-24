import Vrf.Hash.Lottery.Proof.Fresh
/-! # The wins that are forfeited -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Finset Quantum.Textbook
open scoped ENNReal
/-- The mean of φ under the binomial law. -/
def binom (p : ℝ) (k : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ j ∈ range (k + 1), k.choose j * (p ^ j * (1 - p) ^ (k - j) * φ j)
variable {p : ℝ}
theorem binom_succ (k φ) : binom p (k + 1) φ = p * binom p k (fun j => φ (j + 1)) + (1 - p) * binom p k φ := by
  unfold binom
  rw [sum_choose_succ_mul (fun i j => p ^ i * (1 - p) ^ j * φ i), add_comm, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun j hj => ?_
  · ring
  · rw [Nat.succ_sub (by simpa [Nat.lt_succ_iff] using hj), pow_succ]; ring
theorem binom_add (k φ ψ) : binom p k (fun j => φ j + ψ j) = binom p k φ + binom p k ψ := by
  simp only [binom, mul_add, sum_add_distrib]
theorem binom_const (k) (c : ℝ) : binom p k (fun _ => c) = c := by
  induction k with
  | zero => simp [binom]
  | succ k ih => rw [binom_succ, ih]; ring
theorem binom_id (k : ℕ) : binom p k (fun j => j) = k * p := by
  induction k with
  | zero => simp [binom]
  | succ k ih => rw [binom_succ]; simp only [Nat.cast_succ, binom_add, binom_const, ih]; ring
theorem binom_low {k r : ℕ} (h : r ≤ k + 1) (c : ℕ → ℕ) (hc : ∀ j, r ≤ j → c j = 0) :
    binom p k (c ·) = ∑ j ∈ range r, k.choose j * (p ^ j * (1 - p) ^ (k - j) * c j) :=
  (sum_subset (range_mono h) fun j _ hj => by simp [hc j (by simpa using hj)]).symm
theorem binom_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (k) {φ : ℕ → ℝ} (h : ∀ j, 0 ≤ φ j) : 0 ≤ binom p k φ :=
  sum_nonneg fun j _ => by have := h j; have := sub_nonneg.2 h1; positivity
/-- The binomial coefficient and the weighted sum of the first terms, by Horner's rule. -/
def horner (k : ℕ) (c : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | r + 1 => match horner k c r with | (b, s) => (b * (k - r) / (r + 1), (s + c r * b) * 999)
theorem horner_eq (k c r) : horner k c r = (k.choose r, ∑ j ∈ range r, c j * k.choose j * 999 ^ (r - j)) := by
  induction r with
  | zero => simp [horner]
  | succ r ih =>
    rw [horner, ih]; dsimp only
    rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ r.succ_pos, sum_range_succ, add_mul, sum_mul]
    congr 2
    · exact sum_congr rfl fun j hj => by rw [Nat.succ_sub (mem_range.1 hj).le, pow_succ]; ring
    · simp
theorem binom_horner {k r : ℕ} (h : r ≤ k) (c : ℕ → ℕ) (hc : ∀ j, r ≤ j → c j = 0) :
    binom (1 / 1000) k (c ·) = ((horner k c r).2 * 999 ^ (k - r) : ℕ) / (1000 ^ k : ℕ) := by
  rw [binom_low (by omega) c hc, horner_eq]; push_cast
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le this.le
  rw [show j + b + a - j = b + a by omega, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show (1 - 1 / 1000 : ℝ) = 999 / 1000 by norm_num]
  simp only [div_pow, pow_add, one_pow]; field_simp
theorem binom_over (k r : ℕ) : binom p k (fun j => (j - r : ℕ)) = k * p - r + binom p k (fun j => (r - j : ℕ)) := by
  rw [← binom_id, sub_eq_add_neg, ← binom_const (p := p) k (-r : ℝ), ← binom_add, ← binom_add]
  congr 1; funext j
  rcases le_total j r with h | h <;> simp [Nat.sub_eq_zero_of_le h, Nat.cast_sub h] <;> ring
theorem binom_tail (k m : ℕ) : binom p k (fun j => if m < j then 1 else 0) = 1 - binom p k (fun j => (if j < m + 1 then 1 else 0 : ℕ)) := by
  rw [eq_sub_iff_add_eq, ← binom_add]
  refine Eq.trans ?_ (binom_const (p := p) k 1)
  congr 1; funext j; split_ifs <;> first | omega | simp
namespace Terms
variable (T : Terms)
theorem p_le : T.cap.real ≤ 1 := by have := T.q_pos; unfold q at this; linarith
theorem mean_trials (k) (φ : List (Option Node) → ℝ≥0∞) : mean (T.trials (k + 1)) φ = .ofReal T.cap.real *
    mean (unif Node) (fun y => mean (T.trials k) fun l => φ (some y :: l)) + .ofReal T.q * mean (T.trials k) fun l => φ (none :: l) := by
  simp only [trials_succ, mean_bind, mean_map, mean_trial]
theorem mean_length (k) (φ : ℕ → ℝ) (h : ∀ j, 0 ≤ φ j) :
    mean (T.trials k) (fun l => .ofReal (φ l.reduceOption.length)) = .ofReal (binom T.cap.real k φ) := by
  induction k generalizing φ with
  | zero => rw [show T.trials 0 = .pure [] from rfl, mean_pure]; simp [binom]
  | succ k ih =>
    have p0 := T.p_pos.le; have q0 := T.q_pos.le
    have a := binom_nonneg p0 T.p_le k h; have b := binom_nonneg p0 T.p_le k fun j => h (j + 1)
    rw [mean_trials, binom_succ, ← q, ENNReal.ofReal_add (by positivity) (mul_nonneg q0 a), ENNReal.ofReal_mul p0, ENNReal.ofReal_mul q0,
      ← ih φ h, ← ih _ fun j => h (j + 1)]
    simp only [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none, List.length_cons, mean_const]
/-- A test takes the same share of the dropped outputs as of all. -/
theorem mean_drop (test : Node → Bool) (k r) : mean (T.trials k) (fun l => ((l.reduceOption.drop r).countP test : ℕ)) =
    mean (unif Node) (fun y => ind (test y)) * mean (T.trials k) fun l => (l.reduceOption.length - r : ℕ) := by
  induction k generalizing r with
  | zero => rw [show T.trials 0 = .pure [] from rfl]; simp
  | succ k ih =>
    rw [mean_trials, mean_trials]
    simp only [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none, List.length_cons, mean_const, ih]
    cases r with
    | zero =>
      have e (y) (l : List Node) : (((y :: l).countP test : ℕ) : ℝ≥0∞) = ((l.drop 0).countP test : ℕ) + ind (test y) := by
        rw [List.countP_cons]; by_cases c : test y <;> simp [ind, c]
      simp only [List.drop_zero (l := _ :: _), e, mean_add, ih, mean_const, Nat.sub_zero, Nat.cast_succ]; ring
    | succ r => simp only [List.drop_succ_cons, ih, mean_const, Nat.add_sub_add_right]; ring
theorem pick_count (test : Node → Bool) (t n l) (h : n ≤ T.m) :
    (T.pick t n l).countP (test ·.output) = (l.reduceOption.take (T.m - n)).countP test := by
  induction l generalizing t n with
  | nil => simp [pick]
  | cons a l ih =>
    cases a with
    | none => simp [pick, ih _ _ h]
    | some y =>
      rw [pick]; split_ifs with c
      · rw [show T.m - n = T.m - (n + 1) + 1 by omega]; simp [List.countP_cons, ih _ _ c]
      · simp [show T.m - n = 0 by omega]
theorem forfeits_iff {ε : ℝ} (h : 0 ≤ ε) :
    T.Forfeits ε ↔ binom T.cap.real T.window (fun j => (j - T.m : ℕ)) ≤ ε * (T.window * T.cap.real) := by
  have e (test) (l : List (Option Node)) : l.reduceOption.countP test - (T.pick 0 0 l).countP (test ·.output) =
      (l.reduceOption.drop T.m).countP test := by
    rw [T.pick_count _ _ _ _ (Nat.zero_le _)]
    conv_lhs => rw [← List.take_append_drop T.m l.reduceOption, List.countP_append]
    simp
  have a (r) : mean (T.trials T.window) (fun l => (l.reduceOption.length - r : ℕ)) =
      .ofReal (binom T.cap.real T.window fun j => (j - r : ℕ)) := by
    simpa only [ENNReal.ofReal_natCast] using T.mean_length T.window (fun j => (j - r : ℕ)) fun _ => Nat.cast_nonneg _
  have b (test) := T.mean_drop test T.window 0
  have p0 := T.p_pos.le
  simp only [a] at b
  simp only [List.drop_zero, Nat.sub_zero, binom_id] at b
  unfold Forfeits
  simp only [e, mean_drop, a, b]
  refine ⟨fun k => ?_, fun k test => ?_⟩
  · have := k fun _ => true
    simp only [ind_true, mean_const, one_mul, ← ENNReal.ofReal_mul h] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
  · rw [mul_left_comm, ← ENNReal.ofReal_mul h]; gcongr
theorem pr_over (k m : ℕ) : pr (T.trials k) (m < ·.reduceOption.length) = binom T.cap.real k fun j => if m < j then 1 else 0 := by
  have := T.mean_length k (fun j => if m < j then 1 else 0) fun j => by split_ifs <;> simp
  rw [Bias.pr_mean, ← ENNReal.toReal_ofReal (binom_nonneg T.p_pos.le T.p_le k fun j => by split_ifs <;> simp), ← this]
  congr 2; funext l; unfold ind; split_ifs <;> simp_all
end Terms
/-- The share in whole numbers. -/
def share (W m a : ℕ) : Bool :=
  (W * 1000 ^ W + 1000 * ((horner W (m - ·) m).2 * 999 ^ (W - m))) * 2 ^ a ≤ W * 1000 ^ W + 1000 * m * 1000 ^ W * 2 ^ a
theorem share_iff {W m : ℕ} (h : m ≤ W) (a : ℕ) :
    binom (1 / 1000) W (fun j => (j - m : ℕ)) ≤ 2 ^ (-a : ℤ) * (W * (1 / 1000)) ↔ share W m a := by
  rw [binom_over, binom_horner h (m - ·) fun j hj => by omega, share, decide_eq_true_iff, ← Nat.cast_le (α := ℝ)]
  generalize (horner W (m - ·) m).2 * 999 ^ (W - m) = S
  push_cast
  have : (0 : ℝ) < 1000 ^ W := by positivity
  have : (0 : ℝ) < 2 ^ a := by positivity
  rw [zpow_neg, zpow_natCast, ← sub_nonneg, ← sub_nonneg (b := _ * _),
    show (W : ℝ) * 1000 ^ W + 1000 * m * 1000 ^ W * 2 ^ a - (W * 1000 ^ W + 1000 * S) * 2 ^ a =
      (1000 * 1000 ^ W * 2 ^ a) * ((2 ^ a)⁻¹ * (W * (1 / 1000)) - (W * (1 / 1000) - m + S / 1000 ^ W)) by field_simp; ring,
    mul_nonneg_iff_of_pos_left (by positivity)]
theorem row_iff (W E m h c k) (a : ℕ) : (row W E m h c k).Forfeits (2 ^ (-a : ℤ)) ↔ share W m a := by
  rw [Terms.forfeits_iff _ (by positivity), ← share_iff k.2]
  simp [row, thousandth, Rate.real]
/-- The chance of at most m successes, times 1000^W. -/
def head (W m : ℕ) : ℕ := (horner W (fun j => if j < m + 1 then 1 else 0) (m + 1)).2 * 999 ^ (W - (m + 1))
theorem over_eq {W m : ℕ} (h : m < W) : pr (oneBeacon.trials W) (m < ·.reduceOption.length) = 1 - head W m / (1000 ^ W : ℕ) := by
  rw [Terms.pr_over, binom_tail, show oneBeacon.cap.real = 1 / 1000 by simp [oneBeacon, row, thousandth, Rate.real],
    binom_horner h _ fun j hj => if_neg (by omega), head]
theorem over_lt {W m : ℕ} (h : m < W) (a : ℕ) (k : 1000 ^ W * 2 ^ a < 1000 ^ W + head W m * 2 ^ a) :
    pr (oneBeacon.trials W) (m < ·.reduceOption.length) < 2 ^ (-a : ℤ) := by
  have k : ((1000 ^ W : ℕ) : ℝ) * 2 ^ a < (1000 ^ W : ℕ) + head W m * 2 ^ a := by exact_mod_cast k
  have : (0 : ℝ) < (1000 ^ W : ℕ) := by positivity
  rw [over_eq h, zpow_neg, zpow_natCast, sub_lt_iff_lt_add]; field_simp; linarith
theorem lt_over {W m : ℕ} (h : m < W) (a : ℕ) (k : 1000 ^ W + head W m * 2 ^ a < 1000 ^ W * 2 ^ a) :
    2 ^ (-a : ℤ) < pr (oneBeacon.trials W) (m < ·.reduceOption.length) := by
  have k : ((1000 ^ W : ℕ) : ℝ) + head W m * 2 ^ a < (1000 ^ W : ℕ) * 2 ^ a := by exact_mod_cast k
  have : (0 : ℝ) < (1000 ^ W : ℕ) := by positivity
  rw [over_eq h, zpow_neg, zpow_natCast, lt_sub_iff_add_lt]; field_simp; linarith
theorem shares : Shares := ⟨(row_iff _ _ _ _ _ _ 128).2 (by decide +kernel), (row_iff _ _ _ _ _ _ 21).2 (by decide +kernel),
  (row_iff _ _ _ _ _ _ 21).2 (by decide +kernel), (row_iff _ _ _ _ _ _ 24).2 (by decide +kernel),
  over_lt (by norm_num) 128 (by decide +kernel), lt_over (by norm_num) 128 (by decide +kernel),
  mt (row_iff _ _ _ _ _ _ 21).1 (by decide +kernel), mt (row_iff _ _ _ _ _ _ 21).1 (by decide +kernel),
  mt (row_iff _ _ _ _ _ _ 24).1 (by decide +kernel)⟩
end Vrf.Hash.Lottery
