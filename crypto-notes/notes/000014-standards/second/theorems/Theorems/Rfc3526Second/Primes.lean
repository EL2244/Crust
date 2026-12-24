import Theorems.Rfc3526
import Theorems.Rfc3526Second.Agree

/-! The certificates for the printed primes serve the computed ones. -/
namespace Standards.Rfc3526Second
open Rfc3526

theorem half_prime : ∀ G ∈ groups, (G.prime / 2).Prime := by
  have e := congrArg (List.map (·.2.2.1)) Agree.estimates
  simp only [Rfc3526Second.estimates, Rfc3526.estimates, List.map_cons, List.map_nil, List.cons.injEq] at e
  simp only [groups, Rfc3526Second.estimates, List.map_cons, List.map_nil, List.forall_mem_cons, e]
  exact ⟨MODP1536.q_prime, MODP2048.q_prime, MODP3072.q_prime, MODP4096.q_prime, MODP6144.q_prime, MODP8192.q_prime, nofun⟩

theorem generates : ∀ G ∈ groups, Generates generator G.prime := fun G h => prime_of_prime_half h (half_prime G h)

end Standards.Rfc3526Second
