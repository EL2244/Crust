import Standards.Rfc3526
import Theorems.Rfc3526Second

/-! The two texts of RFC 3526 define the same groups. -/
namespace Standards.Rfc3526Second.Agree
set_option synthInstance.maxSize 1024

/-- The computed primes are the printed ones. -/
theorem estimates : estimates.map (fun (G, s, t) => (G.id, G.b, G.prime, generator, s, exponentSize s, t, exponentSize t)) =
    Rfc3526.estimates.map fun (G, s, t) =>
      (G.id, G.bits, G.prime.toNat, G.generator, s.strength, s.exponent, t.strength, t.exponent) := by
  rw [List.map_congr_left (g := fun (G, s, t) => (G.id, G.b, (2 ^ (G.k + 130) - 2 ^ (G.k + 66) - 1 + 2 ^ 64 *
    (piSum 12 (2 ^ (G.k + 64)) / 2 ^ 64 + G.offset) : ℤ).natAbs, generator, s, exponentSize s, t, exponentSize t))]
  · decide +kernel
  · exact fun r hr => by simp only [Group.prime, floorPi, piTimes_eq (enough (List.mem_map_of_mem hr))]

end Standards.Rfc3526Second.Agree
