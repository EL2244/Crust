import LatticeGap.Sampling.PrimalityTest
import LatticeGap.Sampling.Rejection
import LatticeGap.Statements
import Shared.Algebra.Primes.Bertrand
/-!
# Choosing a random prime

Draw numbers between `2 ^ n` and `2 ^ (n + 1)` until one is prime. By Chebyshev's bound this takes `O(n)` tries.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Finset

/-- The numbers in the range of the modulus. -/
private def candidates (n : ℕ) : Finset ℕ := Icc (2 ^ n) (2 * 2 ^ n)

/-- The primes among them. -/
private def primes (n : ℕ) : Finset ℕ := (candidates n).filter Nat.Prime

private theorem mem_primes {n p : ℕ} : p ∈ primes n ↔ ∃ q : Modulus n, q.val = p := by
  rw [primes, candidates, mem_filter, mem_Icc, ← pow_succ']
  exact ⟨fun h => ⟨⟨p, h.2, h.1.1, h.1.2⟩, rfl⟩, fun ⟨q, eq⟩ => eq ▸ ⟨⟨q.lower, q.upper⟩, q.prime⟩⟩

private theorem primes_nonempty (n : ℕ) : (primes n).Nonempty :=
  let ⟨p, prime, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
  ⟨p, mem_filter.2 ⟨mem_Icc.2 ⟨low.le, high⟩, prime⟩⟩

private theorem candidates_nonempty (n : ℕ) : (candidates n).Nonempty := (primes_nonempty n).mono (filter_subset _ _)

private theorem card_candidates_le (n : ℕ) : ((candidates n).card : ℝ) ≤ (6400 * (n + 1) : ℕ) * (primes n).card := by
  have chebyshev := Nat.le_card_primes_Ioc_mul_log (2 ^ n)
  have subset : (((Ioc (2 ^ n) (2 * 2 ^ n)).filter Nat.Prime).card : ℝ) ≤ (primes n).card :=
    Nat.cast_le.2 (card_le_card (filter_subset_filter _ Ioc_subset_Icc_self))
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ' (2 : ℝ), Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at chebyshev
  rw [show (candidates n).card = 2 ^ n + 1 by rw [candidates, Nat.card_Icc]; omega]
  have := mul_le_mul_of_nonneg_right subset (Nat.cast_nonneg (n + 1))
  push_cast at chebyshev this ⊢
  linarith [one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two]

private theorem papprox_candidate : PApprox enc fun n => (unifOn _ (candidates_nonempty n)).map Binary.mk := by
  refine ((papprox_unif_zmod (e := enc) (q := fun n : ℕ => 2 ^ n + 1) (by polytime)).map
    (f := fun n u => Binary.mk (2 ^ n + u.val.val)) (by polytime)).congr fun n => ?_
  rw [← law_eq_unifOn_of_injective (X := fun u : ZMod (2 ^ n + 1) => 2 ^ n + u.val)
    (fun _ _ h => ZMod.val_injective _ (Nat.add_left_cancel h)) _ fun x => ?_]
  · rfl
  rw [candidates, mem_Icc]
  exact ⟨fun h => ⟨(x - 2 ^ n : ℕ), by rw [ZMod.val_cast_of_lt (by omega)]; omega⟩,
    fun ⟨u, h⟩ => by have := u.val_lt; omega⟩

private theorem papprox_uniformPrime : PApprox enc fun n => (unifOn _ (primes_nonempty n)).map Binary.mk := by
  refine papprox_by_rejection (T := fun n => 6400 * (n + 1)) (fun _ N => if N.val.Prime then 1 else 0) papprox_candidate
    ((papprox_prime (N := fun p : Σ _ : ℕ, Binary ℕ => p.2.val) (by polytime)).congr fun p => ?_) (by polytime)
    (fun _ _ => by split_ifs <;> norm_num) (fun n => (primes n).card / (candidates n).card) (fun n φ => ?_) fun n => ?_
  · split_ifs with prime <;> simp [prime]
  · rw [Law.ex_map, Law.ex_map, ex_unifOn, ex_unifOn, mul_comm (_ / _),
      div_mul_div_cancel₀ (Nat.cast_ne_zero.2 (primes_nonempty n).card_pos.ne'), primes, sum_filter]
    simp only [ite_mul, one_mul, zero_mul]
  · rw [← mul_div_assoc, one_le_div (Nat.cast_pos.2 (candidates_nonempty n).card_pos)]
    exact card_candidates_le n

theorem random_primes : RandomPrimes := by
  have injective (n : ℕ) : Function.Injective (Modulus.val (n := n)) :=
    fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
  have finite (n : ℕ) : Finite (Modulus n) :=
    .of_injective (fun q => (⟨q.val, mem_primes.2 ⟨q, rfl⟩⟩ : primes n)) fun _ _ h => injective n (Subtype.mk.inj h)
  have nonempty (n : ℕ) : Nonempty (Modulus n) := (mem_primes.1 (primes_nonempty n).choose_spec).nonempty
  refine ⟨⟨fun n => unif (Modulus n), nearlySamplable_iff.2 (papprox_uniformPrime.congr fun n => ?_)⟩,
    fun n q q' => (mass_unif' q).trans (mass_unif' q').symm⟩
  have := Fintype.ofFinite (Modulus n)
  rw [← law_eq_unifOn_of_injective (injective n) _ fun _ => mem_primes]
  rfl

end LatticeGap
