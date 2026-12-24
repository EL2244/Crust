import Spec.Game

/-!
# The retry loop as a program

Definitions only. A question is one try, so that tries and coins are counted like questions.
-/
namespace HashToGroup.Game

/-- Tries until one succeeds, at most k times. -/
def tries {α : Type} : ℕ → Prog Unit (fun _ => Option α) (Option α)
  | 0 => .ret none
  | k + 1 => .ask () fun
    | some a => .ret (some a)
    | none => tries k

/-- One try draws one uniform coin in Ω. The state counts the tries. -/
noncomputable def tryOracle {α Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) :
    Oracle Unit (fun _ => Option α) ℕ := fun _ n =>
  (PMF.uniformOfFintype Ω).map fun ω => (attempt ω, n + 1)

/-- The mean number of tries. -/
noncomputable def meanTries {α Ω : Type} [Fintype Ω] [Nonempty Ω] (attempt : Ω → Option α) (k : ℕ) : ENNReal :=
  ∑' r, (tries k).run (tryOracle attempt) 0 r * r.2

end HashToGroup.Game
