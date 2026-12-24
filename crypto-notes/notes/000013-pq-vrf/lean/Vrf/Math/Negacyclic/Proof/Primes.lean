import Mathlib
/-! # The two primes, by Lucas's test -/
namespace Vrf.Math.Negacyclic

theorem prime_q1 : Nat.Prime 281474305622017 := by
  refine lucas_primality _ 5 (by reduce_mod_char) fun r hr h => ?_
  rw [show 281474305622017 - 1 = 2 ^ 27 * 3 * 13 * 53773 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); reduce_mod_char; decide
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h; reduce_mod_char; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h; reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h; reduce_mod_char; decide
theorem prime_q3 : Nat.Prime 4503591574306817 := by
  refine lucas_primality _ 3 (by reduce_mod_char) fun r hr h => ?_
  rw [show 4503591574306817 - 1 = 2 ^ 29 * 8388593 by norm_num] at h
  rcases (Nat.Prime.dvd_mul hr).1 h with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h; reduce_mod_char; decide
end Vrf.Math.Negacyclic
