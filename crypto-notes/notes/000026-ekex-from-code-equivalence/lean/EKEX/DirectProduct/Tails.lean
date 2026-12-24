import Shared.Probability.Computing.Binomial

/-! # Binomial tails -/

namespace EKEX.Tails
open Finset Function

/-- The next `m` terms of the expansion of (X + Y)ⁿ, from the term number `k`, whose binomial coefficient is `c`. -/
def terms (n X Y : ℕ) : (m k c : ℕ) → ℕ
  | 0, _, _ => 0
  | m + 1, k, c => c * (X ^ k * Y ^ (n - k)) + terms n X Y m (k + 1) (c * (n - k) / (k + 1))

theorem terms_eq (n X Y m k : ℕ) :
    terms n X Y m k (n.choose k) = ∑ i ∈ range m, n.choose (k + i) * (X ^ (k + i) * Y ^ (n - (k + i))) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [terms, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ k.succ_pos, ih, sum_range_succ', add_comm]
    simp only [add_zero, add_right_comm k 1, add_assoc]

/-- The probability of fewer than `K` successes in `n` trials, each with the chance `X` in a million. -/
def below (n X K : ℕ) : ℚ := terms n X (10 ^ 6 - X) K 0 1 / ((10 ^ 6) ^ n : ℕ)

theorem pr_lt {n X K : ℕ} (chance : X ≤ 10 ^ 6) (le : K ≤ n + 1) : (binomial n (X / 10 ^ 6)).pr (· < K) = below n X K := by
  have one : (X : ℝ) ≤ 10 ^ 6 := by exact_mod_cast chance
  have all := terms_eq n X (10 ^ 6 - X) K 0
  rw [Nat.choose_zero_right] at all
  rw [Law.pr_eq, ex_binomial (by positivity) ((div_le_one (by positivity)).mpr one), below, all, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, Nat.cast_sum, sum_div, ← sum_subset (s₁ := range K) (fun k => by simp only [mem_range]; omega)
      fun k _ h => by rw [ite_eq_right (mt mem_range.mpr h), mul_zero]]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [ite_eq_left hk, one_sub_div (by positivity), div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' (by omega), zero_add]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub chance, Nat.cast_ofNat, mul_one, mul_div_assoc]

theorem pr_ge {n X K : ℕ} (chance : X ≤ 10 ^ 6) (le : K ≤ n + 1) : (binomial n (X / 10 ^ 6)).pr (K ≤ ·) = (1 - below n X K : ℚ) := by
  rw [Rat.cast_sub, ← pr_lt chance le, Rat.cast_one, ← Law.pr_not]
  simp only [not_lt]

variable {ι α : Type} [Fintype ι] (μ : Law α) (E : α → Prop) [DecidablePred E] {S : Finset ι} {n : ℕ}

theorem pr_count_lt_le (size : #S = n) (X K : ℕ) (ε : ℚ) (likely : X / 10 ^ 6 ≤ μ.pr E)
    (computed : X ≤ 10 ^ 6 ∧ K ≤ n + 1 ∧ below n X K ≤ ε) : ((μ.iid ι).pr fun x => #{i ∈ S | E (x i)} < K) ≤ ε := by
  refine le_trans ?_ ((pr_lt computed.1 computed.2.1).trans_le (Rat.cast_le.mpr computed.2.2))
  rw [Law.pr_eq, Law.pr_eq, ← size]
  refine Law.ex_count_le_ex_binomial (fun _ => μ) (fun _ => E) (by positivity) (likely.trans (μ.pr_le_one E)) S
    (φ := fun m => if m < K then 1 else 0) fun _ m => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr likely) ?_
  split_ifs <;> first | omega | norm_num

theorem pr_count_ge_le (size : #S = n) (X K : ℕ) (ε : ℚ) (rare : μ.pr E ≤ X / 10 ^ 6)
    (computed : X ≤ 10 ^ 6 ∧ K ≤ n + 1 ∧ 1 - below n X K ≤ ε) : ((μ.iid ι).pr fun x => K ≤ #{i ∈ S | E (x i)}) ≤ ε := by
  refine le_trans ?_ ((pr_ge computed.1 computed.2.1).trans_le (Rat.cast_le.mpr computed.2.2))
  rw [Law.pr_eq, Law.pr_eq, ← size]
  refine Law.ex_count_le_ex_binomial (fun _ => μ) (fun _ => E) (by positivity)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast computed.1)) S
    (φ := fun m => if K ≤ m then 1 else 0) fun _ m => mul_nonneg (sub_nonneg.mpr rare) ?_
  split_ifs <;> first | omega | norm_num

/-- A product of weights, on the event that many samples lie in `E`, is bounded by the tail of a tilted binomial law. -/
theorem ex_prod_le [DecidableEq ι] {w : α → ℝ} {Z p : ℝ} (nonneg : ∀ a, 0 ≤ w a) (h0 : 0 ≤ p) (h1 : p ≤ 1) (total : μ.ex w ≤ Z)
    (inside : (μ.ex fun a => if E a then w a else 0) ≤ Z * p) (S : Finset ι) (K : ℕ) :
    ((μ.iid ι).ex fun x => if K ≤ #{i ∈ S | E (x i)} then ∏ i ∈ S, w (x i) else 0) ≤ Z ^ #S * (binomial #S p).pr (K ≤ ·) := by
  induction S using Finset.induction_on generalizing K with
  | empty => simp [Law.pr_eq]
  | insert j S new ih =>
    have power := pow_nonneg ((μ.ex_nonneg w nonneg).trans total) #S
    have step (a : α) : ((μ.iid ι).ex fun x =>
        if K ≤ #{i ∈ insert j S | E (update x j a i)} then ∏ i ∈ insert j S, w (update x j a i) else 0) ≤
          w a * (Z ^ #S * (binomial #S p).pr (K - (if E a then 1 else 0) ≤ ·)) := by
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (ih _) (nonneg a))
      rw [← Law.ex_const_mul]
      refine Law.ex_congr _ fun x => ?_
      have old (i) (hi : i ∈ S) : update x j a i = x i := update_of_ne (ne_of_mem_of_not_mem hi new) ..
      rw [prod_insert new, card_filter, sum_insert new, update_self, prod_congr rfl fun i hi => congrArg w (old i hi),
        sum_congr rfl fun i hi => by rw [old i hi], ← card_filter, mul_ite, mul_zero]
      exact if_congr (by omega) rfl rfl
    have more : (binomial #S p).pr (K ≤ ·) ≤ (binomial #S p).pr (K - 1 ≤ ·) := Law.pr_mono _ fun _ _ => by omega
    have next : (binomial (#S + 1) p).pr (K ≤ ·) = p * (binomial #S p).pr (K - 1 ≤ ·) + (1 - p) * (binomial #S p).pr (K ≤ ·) := by
      simp [binomial_succ, ex_coin h0 h1, add_comm 1]
    have least := (binomial #S p).pr_nonneg (K ≤ ·)
    rw [Law.ex_pi_update _ j, Law.ex_comm, card_insert_of_notMem new, next, pow_succ]
    refine (μ.ex_mono (ψ := fun a => w a * (Z ^ #S * (binomial #S p).pr (K ≤ ·)) + (if E a then w a else 0) *
      (Z ^ #S * ((binomial #S p).pr (K - 1 ≤ ·) - (binomial #S p).pr (K ≤ ·)))) fun a => (step a).trans_eq ?_).trans ?_
    · by_cases h : E a <;> simp only [h, ite_true, ite_false, Nat.sub_zero] <;> ring
    rw [Law.ex_add, Law.ex_mul_const, Law.ex_mul_const]
    linarith [mul_le_mul_of_nonneg_right total (mul_nonneg power least),
      mul_le_mul_of_nonneg_right inside (mul_nonneg power (sub_nonneg.mpr more))]

end EKEX.Tails
