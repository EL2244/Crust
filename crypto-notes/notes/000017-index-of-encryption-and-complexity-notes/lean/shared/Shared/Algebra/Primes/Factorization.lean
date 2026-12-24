import Mathlib

/-! A number has few large prime factors. -/

open Finset

/-- At most `log n / log Q` primes from `Q` on divide `n`. -/
theorem Nat.pow_card_le_of_primes_dvd {n : ℕ} {s : Finset ℕ} {Q : ℕ} (hn : n ≠ 0)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) (hQ : ∀ p ∈ s, Q ≤ p) : Q ^ #s ≤ n :=
  (pow_card_le_prod s _ Q hQ).trans (le_of_dvd (Nat.pos_of_ne_zero hn)
    (prod_primes_dvd n (fun p h => (hs p h).1.prime) fun p h => (hs p h).2))
