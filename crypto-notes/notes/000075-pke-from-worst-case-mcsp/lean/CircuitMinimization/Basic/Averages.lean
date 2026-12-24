import Foundations.Prob.Uniform

/-! # Changing the coins -/

namespace CircuitMinimization
open Pke

/-- A map that keeps the coins uniform keeps all probabilities. -/
theorem pr_of_law_eq {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) :
    ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E := by
  rw [← h, pr_law]

end CircuitMinimization
