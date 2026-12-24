import Mathlib
import Shared.Algebra.Primes.Factorization

/-! There are many primes between `n` and `2n`, by Erdős's proof of Bertrand's postulate. -/

open Finset

namespace Nat

private theorem prod_primes_pow_eq_choose (n k : ℕ) (hk : k ≤ n) :
    ∏ p ∈ range (n + 1) with p.Prime, p ^ (choose n k).factorization p = choose n k := by
  rw [prod_filter_of_ne fun p _ h => by_contra fun hp => h (by simp [hp]), prod_pow_factorization_choose n k hk]

/-- Chebyshev's lower bound: there are at least about `n / log₂ n` primes up to `n`. -/
theorem two_pow_le_mul_pow_card_primes {n : ℕ} (hn : 0 < n) :
    2 ^ n ≤ (n + 1) * n ^ #{p ∈ range (n + 1) | p.Prime} := by
  rw [← sum_range_choose]
  refine (sum_le_card_nsmul _ _ (n ^ #{p ∈ range (n + 1) | p.Prime}) fun k hk => ?_).trans (by simp)
  rw [← prod_primes_pow_eq_choose n k (mem_range_succ_iff.1 hk)]
  exact prod_le_pow_card _ _ _ fun _ _ => pow_factorization_choose_le hn

/-- The primes up to `√(2n)` and those above `n` each contribute at most `2n` to the central binomial coefficient,
those between `2n/3` and `n` contribute nothing, and the others occur at most once. -/
theorem centralBinom_le_of_card_primes {n : ℕ} (hn : 0 < n) :
    centralBinom n ≤ (2 * n) ^ (sqrt (2 * n) + #{p ∈ Ioc n (2 * n) | p.Prime}) * 4 ^ (2 * n / 3) := by
  rw [centralBinom, ← prod_primes_pow_eq_choose (2 * n) n (by omega),
    ← prod_filter_mul_prod_filter_not _ fun p => p ≤ sqrt (2 * n) ∨ n < p]
  refine Nat.mul_le_mul ((prod_le_pow_card _ _ _ fun _ _ => pow_factorization_choose_le (by omega)).trans
    (Nat.pow_le_pow_right (by omega) ?_)) (le_trans ?_ (primorial_le_four_pow _))
  · refine (card_le_card (t := Ioc 0 (sqrt (2 * n)) ∪ {p ∈ Ioc n (2 * n) | p.Prime}) fun p hp => ?_).trans
      ((card_union_le _ _).trans (by simp))
    simp only [mem_filter, mem_range, mem_union, mem_Ioc] at hp ⊢
    exact hp.2.imp (⟨hp.1.2.pos, ·⟩) fun h => ⟨⟨h, by omega⟩, hp.1.2⟩
  · refine (prod_le_prod (g := fun p => if p ≤ 2 * n / 3 then p else 1) fun p h => ?_).trans ?_
    · simp only [mem_filter, mem_range, not_or, not_le, not_lt] at h
      obtain ⟨⟨-, hp⟩, h1, h2⟩ := h
      have hl := sqrt_lt'.1 h1
      split
      · exact (Nat.pow_le_pow_right hp.pos (factorization_choose_le_one hl)).trans (pow_one p).le
      · rw [← centralBinom, factorization_centralBinom_of_two_mul_self_lt_three_mul (by nlinarith) h2 (by omega),
          pow_zero]
    · rw [← prod_filter]
      refine prod_le_prod_of_subset_of_one_le (fun p h => ?_) fun p h _ => (mem_filter.1 h).2.pos
      simp only [mem_filter, mem_range] at h ⊢
      exact ⟨by omega, h.1.1.2⟩

private theorem four_pow_le {n : ℕ} (hn : 0 < n) :
    4 ^ n ≤ (2 * n) ^ (3 * (sqrt (2 * n) + 1)) * (2 * n) ^ (3 * #{p ∈ Ioc n (2 * n) | p.Prime}) := by
  have h := (four_pow_le_two_mul_self_mul_centralBinom n hn).trans
    (Nat.mul_le_mul_left _ (centralBinom_le_of_card_primes hn))
  rw [← pow_sub_mul_pow 4 (show 2 * n / 3 ≤ n by omega), ← mul_assoc, ← _root_.pow_succ'] at h
  have h3 := Nat.pow_le_pow_left (Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))) 3
  rw [← pow_mul, ← pow_mul] at h3
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (h3.trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- If `(s + 1) ^ (2 * e) ≤ 2 ^ (s - 1)` from some point on, then `N ^ (e * (√N + 1)) < 2 ^ N` from its square on. -/
private theorem pow_sqrt_lt {e t N : ℕ} (h0 : (t + 2) ^ (2 * e) ≤ 2 ^ t)
    (h1 : (t + 3) ^ (2 * e) ≤ (t + 2) ^ (2 * e) * 2) (hN : (t + 1) * (t + 1) ≤ N) :
    N ^ (e * (sqrt N + 1)) < 2 ^ N := by
  have key (s : ℕ) (hs : t ≤ s) : (s + 2) ^ (2 * e) ≤ 2 ^ s := by
    induction s, hs using Nat.le_induction with
    | base => exact h0
    | succ s hs ih =>
      have h := Nat.pow_le_pow_left (show (t + 2) * (s + 1 + 2) ≤ (t + 3) * (s + 2) by nlinarith) (2 * e)
      rw [mul_pow, mul_pow] at h
      rw [_root_.pow_succ' 2]
      exact Nat.le_of_mul_le_mul_left (h.trans ((Nat.mul_le_mul h1 ih).trans (mul_assoc _ _ _).le))
        (Nat.pow_pos (by omega))
  have ht := le_sqrt.2 hN
  obtain ⟨s, hs⟩ : ∃ s, sqrt N = s + 1 := ⟨sqrt N - 1, by omega⟩
  have lo := sqrt_le N
  have hi := lt_succ_sqrt' N
  rw [hs] at lo hi ⊢
  calc N ^ (e * (s + 2)) ≤ ((s + 2) ^ 2) ^ (e * (s + 2)) := Nat.pow_le_pow_left hi.le _
    _ = ((s + 2) ^ (2 * e)) ^ (s + 2) := by rw [← pow_mul, ← pow_mul, mul_assoc]
    _ ≤ (2 ^ s) ^ (s + 2) := Nat.pow_le_pow_left (key s (by omega)) _
    _ < 2 ^ N := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- For large `n` there are at least `n / (3 log₂ (2n))` primes between `n` and `2n`. -/
theorem two_pow_le_pow_card_primes_Ioc {n : ℕ} (hn : 3200 ≤ n) :
    2 ^ n ≤ (2 * n) ^ (3 * #{p ∈ Ioc n (2 * n) | p.Prime}) := by
  have h1 := four_pow_le (n := n) (by omega)
  have h2 := pow_sqrt_lt (e := 6) (t := 79) (N := 2 * n) (by decide) (by decide) (by omega)
  rw [show 6 * (sqrt (2 * n) + 1) = 3 * (sqrt (2 * n) + 1) * 2 by omega, pow_mul, pow_mul' 2] at h2
  rw [show 4 = 2 * 2 from rfl, mul_pow] at h1
  exact Nat.le_of_mul_le_mul_left (h1.trans (Nat.mul_le_mul_right _
    ((Nat.pow_lt_pow_iff_left (by decide)).1 h2).le)) (Nat.pow_pos (by decide))

/-- Chebyshev's estimate: there are `Ω(n / log n)` primes between `n` and `2n`. -/
theorem le_card_primes_Ioc_mul_log (n : ℕ) :
    (n : ℝ) ≤ 3200 * #{p ∈ Ioc n (2 * n) | p.Prime} * (Real.log (2 * n) / Real.log 2) := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have h : 2 ^ n ≤ (2 * n) ^ (3200 * #{p ∈ Ioc n (2 * n) | p.Prime}) := by
    obtain h | h := le_or_gt 3200 n
    · exact (two_pow_le_pow_card_primes_Ioc h).trans (Nat.pow_le_pow_right (by omega) (by omega))
    · obtain ⟨p, a, b⟩ := exists_prime_lt_and_le_two_mul n hn
      have : 0 < #{p ∈ Ioc n (2 * n) | p.Prime} := Finset.card_pos.2 ⟨p, mem_filter.2 ⟨mem_Ioc.2 b, a⟩⟩
      exact (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h := Real.log_le_log (by positivity) (Nat.cast_le.2 h)
  push_cast at h
  rw [Real.log_pow, Real.log_pow] at h
  rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num))]
  simpa using h

end Nat
