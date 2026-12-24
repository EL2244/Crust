import Shared.Complexity.Timed.Powers
import Shared.Complexity.Machines.Universal

/-! The diagonal argument, in the coarse form that needs no more than a universal machine with a polynomial overhead. -/

namespace Complexity

/-- One polynomial-time function agrees somewhere with each function that takes time `O(n ^ k)`. It reads its input as the
description of a machine, and runs that machine on the same input for `n ^ (k + 1) + n` steps. -/
theorem exists_diagonal (k : ℕ) : ∃ U : List Bool → List Bool, PolyTime U ∧
    ∀ f : List Bool → List Bool, (InTime (fun x => x) f fun x => x.length ^ k) → ∃ x, U x = f x := by
  refine ⟨fun x => ((TuringMachine.ofString x).result x (x.length * x.length ^ k + x.length)).getD [],
    PTime.polyTime (by ptime), fun f ⟨M, c, out⟩ => ?_⟩
  obtain ⟨x, describes, long⟩ : ∃ x, TuringMachine.ofString x = M ∧ c ≤ x.length :=
    let ⟨d, describes⟩ := M.exists_description
    ⟨d ++ List.replicate c false, describes _, by simp⟩
  have halts := (out x).mono (Nat.add_le_add (Nat.mul_le_mul_right (x.length ^ k) long) long)
  exact ⟨x, by simp only [describes, TuringMachine.result_eq_some.2 halts, Option.getD_some]⟩

end Complexity
