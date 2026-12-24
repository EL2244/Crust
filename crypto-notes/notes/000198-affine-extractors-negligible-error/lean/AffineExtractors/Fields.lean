import AffineExtractors.Fields.Shoup
import AffineExtractors.Time

/-!
# The fields in which the extractors compute

The polynomial `P` needs a field whose degree has no small prime factor. Bertrand's postulate gives a prime from `n` to
`2n`, and Shoup's algorithm (`Fields/Shoup.lean`) gives an irreducible polynomial of that degree. Here the two are put
together, as one family of fields whose arithmetic takes polynomial time, with no advice.
-/

noncomputable section

namespace AffineExtractors

open Complexity Fields

variable {α : Type*} {e : α → Tree}

/-- The least prime that is at least `n`. -/
def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

theorem prime_nextPrime (n : ℕ) : (nextPrime n).Prime := (Nat.find_spec (Nat.exists_infinite_primes n)).2

theorem le_nextPrime (n : ℕ) : n ≤ nextPrime n := (Nat.find_spec (Nat.exists_infinite_primes n)).1

theorem nextPrime_le {n : ℕ} (pos : 0 < n) : nextPrime n ≤ 2 * n :=
  have ⟨_, prime, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul n pos.ne'
  (Nat.find_min' _ ⟨lt.le, prime⟩).trans le

@[ptime] theorem ptime_nextPrime {n : α → ℕ} (hn : PTime e n) : PTime e fun a => nextPrime (n a) :=
  .find _ (by polytime) <| (show PTime e fun a => 2 * (n a + 1) by polytime).pbound.of_le fun a =>
    (Nat.find_min' _ ⟨(Nat.le_succ _).trans (le_nextPrime _), prime_nextPrime _⟩).trans (nextPrime_le (Nat.succ_pos _))

/-- There are fields of all prime degrees whose operations take polynomial time, given only the degree. -/
theorem exists_computed_fields {N : α → ℕ} (prime : ∀ a, (N a).Prime) (hN : PTime e N) :
    ∃ 𝕃 : ∀ a, BinaryField (N a), PField e fun a => 𝕃 a := by
  obtain ⟨f, hf, spec⟩ := shoup prime hN
  obtain ⟨F⟩ := ComputedExtension.of_irreducible (e := e) (c := fun a (i : Fin (N a)) => (f a).coeff i) (.const 𝔽₂)
    (by polytime) fun a => (monicWith_coeff (monic_of_ne_zero (spec a).1.ne_zero) (spec a).2).symm ▸ (spec a).1
  exact exists_binaryField F

/-- A field of prime degree from `n` to `2n`, whose arithmetic takes time polynomial in `n`. -/
def primeField : ∀ n : ℕ, BinaryField (nextPrime n) :=
  (exists_computed_fields prime_nextPrime (ptime_nextPrime .self)).choose

theorem pfield_primeField {n : α → ℕ} (hn : PTime e n) : PField e fun a => primeField (n a) :=
  (exists_computed_fields prime_nextPrime (ptime_nextPrime .self)).choose_spec.pull n hn

attribute [irreducible] nextPrime primeField

end AffineExtractors
