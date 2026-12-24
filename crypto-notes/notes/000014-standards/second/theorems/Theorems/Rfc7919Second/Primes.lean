import Theorems.Rfc7919
import Theorems.Rfc7919Second.Agree

/-! The certificates for the printed primes serve the computed ones. -/
namespace Standards.Rfc7919Second

theorem q_prime : ∀ G ∈ groups, G.q.Prime := by
  have e := congrArg (List.map (·.2.2.2.2.1)) Agree.groups
  simp only [groups, Rfc7919.groups, List.map_cons, List.map_nil, List.cons.injEq, Agree.numbers, Agree.numbers'] at e
  simp only [groups, List.forall_mem_cons, e]
  exact ⟨Rfc7919.ffdhe2048.q_prime, Rfc7919.ffdhe3072.q_prime, Rfc7919.ffdhe4096.q_prime, Rfc7919.ffdhe6144.q_prime,
    Rfc7919.ffdhe8192.q_prime, nofun⟩

theorem safe : ∀ G ∈ groups, SafePrime G.p ∧ Rfc3526Second.Generates g G.p := fun G h => safePrime h (q_prime G h)

end Standards.Rfc7919Second
