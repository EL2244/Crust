import EitherKEM.Companions.Statements
import ShannonKEM.MainTheorems.Quantum
/-!
# From ShannonKEM: security against quantum attackers
-/
namespace EitherKEM.Companions
open ShannonKEM.KEM QuantumLevel

theorem main_case {L : QuantumLevel} {most margin : ℕ} (resists : L.ResistsGeneralAttackers most margin)
    (X : L.params.Implementation) (J : ℕ) (few : J ≤ most) (B : L.Attacker J) (hard : L.Assumption margin (D' B))
    (cheap : γ' B ≤ 1) : X.advantage B.accepts ≤ √(γ' B) := by
  have bound := resists X J few B 0 hard
  rw [pow_zero, one_mul] at bound
  exact (bound cheap).trans (min_le_right ..)

/-- Theorem 6.1(a) of the paper on ShannonKEM. -/
theorem quantum_bound : QuantumBound := by
  obtain ⟨one₁, many₁, one₃, many₃, one₅, many₅⟩ := general_quantum_attackers
  intro L listed W assumed
  simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> rcases List.mem_pair.1 assumed with rfl | rfl
  exacts [main_case one₁, main_case many₁, main_case one₃, main_case many₃, main_case one₅, main_case many₅]

end EitherKEM.Companions
