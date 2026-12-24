import NumberPartitioning.Scheme.Basic
import NumberPartitioning.Background.Machines.Primality
import Shared.Algebra.Primes.Bertrand

/-!
# Drawing the prime

By Chebyshev's estimate, at least one string of `m` bits in `6 m` is a prime above `2 ^ (m - 1)`. So we can draw strings
until one passes a primality test.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

theorem primes_are_dense {m : ℕ} (large : 13 ≤ m) : 2 ^ m ≤ 6 * m * Nat.card (Modulus m) := by
  have double : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have many : 3200 ≤ 2 ^ (m - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (by omega : 12 ≤ m - 1))
  have chebyshev := Nat.two_pow_le_pow_card_primes_Ioc many
  rw [double, ← pow_mul, Nat.pow_le_pow_iff_right one_lt_two] at chebyshev
  generalize hS : (Finset.Ioc (2 ^ (m - 1)) (2 ^ m)).filter Nat.Prime = primes at chebyshev
  have mem (q : ℕ) : q ∈ primes ↔ q.Prime ∧ 2 ^ (m - 1) < q ∧ q < 2 ^ m := by
    rw [← hS, Finset.mem_filter, Finset.mem_Ioc, and_comm]
    exact and_congr_right fun prime => by have := prime.eq_two_or_odd; omega
  calc 2 ^ m ≤ 2 * (m * (3 * primes.card)) := by omega
    _ = 6 * m * Nat.card (Modulus m) := by rw [Nat.subtype_card primes mem]; ring

theorem exists_modulus_iff {m : ℕ} (x : Str m) :
    (∃ q : Modulus m, bin m q = x) ↔ (num x).Prime ∧ 2 ^ (m - 1) < num x := by
  refine ⟨fun ⟨q, eq⟩ => ?_, fun h => ⟨⟨num x, h.1, h.2, num_lt x⟩, bin_num x⟩⟩
  rw [← eq, num_bin q.lt]
  exact ⟨q.2.1, q.2.2.1⟩

variable {α : Type*} {code : α → Tree} {m : α → ℕ}

/-- Whether a string is a prime of `m` bits is decided in polynomial time, with exponentially small error. -/
theorem papprox_is_modulus {x : ∀ a, Str (m a)} (hm : PTime code m) (hx : PTime code x) :
    PApprox code fun a => Law.pure (decide ((num (x a)).Prime ∧ 2 ^ (m a - 1) < num (x a))) := by
  have value := Noise.btime_num hm hx
  have long : PDec code fun a => 2 ^ (m a - 1) < num (x a) := .ltBinary ((BTime.const 2).powNat (by ptime)) value
  refine (PApprox.ite long (papprox_prime value) (.pure (.const false))).congr fun a => ?_
  split_ifs with h <;> simp only [h, and_true, and_false, decide_false]

/-- A uniform prime of `m` bits is drawn to any precision in polynomial time. -/
theorem papprox_modulus [∀ a, Nonempty (Modulus (m a))] (hm : PTime code m) (large : ∀ a, 13 ≤ m a) :
    PApprox code fun a => law fun q : Modulus (m a) => bin (m a) q :=
  papprox_of_dense (write := fun a (q : Modulus (m a)) => bin (m a) q)
    (member := fun a x => decide ((num x).Prime ∧ 2 ^ (m a - 1) < num x)) hm ((PTime.const 6).mulNat hm)
    (fun _ q q' eq => Subtype.ext (bin_injOn (Modulus.lt q) (Modulus.lt q') eq))
    (papprox_is_modulus (code := ext code fun a => Str (m a)) (m := fun p => m p.1) (x := fun p => p.2) hm.weaken .var)
    (fun _ x => decide_eq_true_iff.trans (exists_modulus_iff x).symm) fun a => primes_are_dense (large a)

end NumberPartitioning
