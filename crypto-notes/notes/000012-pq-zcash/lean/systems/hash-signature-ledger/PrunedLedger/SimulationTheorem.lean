import PrunedLedger.BaseSimulation
namespace PrunedLedger.LedgerResults
open Hide
/-- **The simulation theorem.** Real game (Plan, Prove, Accept on a uniform ω) against Sim with Leak. -/
theorem simulation_game {P : Params} {S : Scheme Nat} {U : Nat} (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat}
    (hN : 0 < N) (A : Adv U) (hb : Bounded N Q Z (ideal (play P S A) .init) fun _ => none) :
    ∃ s₀, ∀ s, s₀ ⊆ s →
      |Ex N s (fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0)
        - pr N true (ideal (play P S A) .init) (fun _ => none)| ≤ Q * Z / N :=
  PrunedLedger.simulation_bound hP hS hN A hb
end PrunedLedger.LedgerResults
