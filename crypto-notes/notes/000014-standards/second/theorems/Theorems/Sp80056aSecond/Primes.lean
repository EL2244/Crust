import Theorems.Rfc3526Second.Primes
import Theorems.Rfc7919Second.Primes
import Theorems.Sp80056aSecond.Groups

namespace Standards.Sp80056aSecond

/-- Appendix D: the approved safe-prime groups are valid domain parameters. -/
theorem FFC.valid (D : FFC) (h : (ffc D).Listed) : D.Valid := by
  refine D.valid_of_listed h ?_
  simp only [safeStrength] at h
  split at h <;> [skip; cases h]
  obtain ⟨⟨p, _⟩, mem, eq⟩ := List.lookup_isSome_iff.1 h
  obtain rfl : D.p = p := eq_of_beq eq
  rw [show D.q = D.p / 2 by omega]
  simp only [safePrimes, List.mem_append, List.mem_map, Prod.mk.injEq] at mem
  rcases mem with ⟨G, hG, e, -⟩ | ⟨G, hG, e, -⟩ <;> rw [← e]
  · exact Rfc3526Second.half_prime _ ((by decide : ∀ G ∈ ikeGroups, G.1 ∈ Rfc3526Second.groups) G hG)
  · exact Rfc7919Second.q_prime _ ((by decide : ∀ G ∈ tlsGroups, G.1 ∈ Rfc7919Second.groups) G hG)

end Standards.Sp80056aSecond
