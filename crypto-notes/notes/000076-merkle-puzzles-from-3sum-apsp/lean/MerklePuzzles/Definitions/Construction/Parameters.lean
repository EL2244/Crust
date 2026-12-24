import Mathlib

/-! # The arithmetic from which the protocol's parameters are made -/

noncomputable section
namespace MerklePuzzles

/-- The number of digits of `n > 0` in base `b`. So `b ^ digitCount b n` is the least power of `b` above `n`. -/
def digitCount (b n : ℕ) : ℕ := Nat.log b n + 1

/-- A power of two that is within a constant factor of `n ^ σ`. -/
def approxPow (n : ℕ) (σ : ℚ) : ℕ := 2 ^ (⌊(σ * digitCount 2 n : ℝ)⌋₊ + 1)

/-- A power of two between `2 √n` and `4 √n`. -/
def approxSqrt (n : ℕ) : ℕ := 2 ^ (digitCount 4 n + 1)

/-- The least prime that is at least `n`. -/
def leastPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes n)

instance (b n : ℕ) : NeZero (digitCount b n) := ⟨Nat.succ_ne_zero _⟩
instance (n : ℕ) (σ : ℚ) : NeZero (approxPow n σ) := ⟨(Nat.two_pow_pos _).ne'⟩
instance (n : ℕ) : NeZero (approxSqrt n) := ⟨(Nat.two_pow_pos _).ne'⟩
instance (n : ℕ) : Fact (leastPrime n).Prime := ⟨(Nat.find_spec (Nat.exists_infinite_primes n)).2⟩

end MerklePuzzles
