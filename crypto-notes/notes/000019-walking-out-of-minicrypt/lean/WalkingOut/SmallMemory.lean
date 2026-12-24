import WalkingOut.Statements
import WalkingOut.SmallMemory.Circuits
import WalkingOut.SmallMemory.Sequence

/-!
# The parties keep only `O(log (q n λ))` secret bits (Proposition 8.7)

Carry out the runs one after another, and draw each coin in the turn that first uses it. Then Bob has to keep only his
key bit, his plan and one index, and Alice only her bit and the number of finished runs that voted for 1
(`SmallMemory/Turns`). The proof has three steps.

1. These parties send the transcript of the walk in another fixed order, and end with its keys (`parties_implement`).
2. They have polynomially many states, and circuits of polynomial size (`parties_sized`).
3. Any such parties can make do with logarithmically many bits (`Parties.Sized.exists_forgetful`).
-/

namespace WalkingOut
open InSequence

/-- **Proposition 8.7 (small memory),** with `16 log₂ (q n λ)` bits and at most `1024 λ n³` messages. -/
theorem small_memory : Statements.SmallMemory := by
  obtain ⟨d, sized⟩ := parties_sized.exists
  obtain ⟨c, large, total⟩ :=
    ((Filter.eventually_ge_atTop 1024).and (Parameters.le_pow fun p => 7 * (p.size ^ d) ^ 2)).exists
  refine ⟨c, fun F _ _ _ _ n k lam lt steps some_runs => ?_⟩
  let p : Parameters := { F, n, k, lam }
  obtain ⟨P, messages, size, on_strings⟩ :=
    (sized p steps some_runs).exists_forgetful (total p) (numRuns k lam * (k + 2))
  have implements : Implements P.run (walk F n k lam) 0 :=
    (on_strings.trans (parties_implement (by unfold numRuns; positivity))).mono (add_zero 0).le
  refine ⟨_, _, P, Nat.mul_le_mul_right _ (by omega), ?messages, size, implements, ?error, ?security⟩
  case messages =>
    have := lt.out
    calc P.messages
      _ = 2 * (256 * lam * (k + 1) ^ 2 * (k + 2)) := messages
      _ ≤ 2 * (256 * lam * n ^ 2 * (2 * n)) := by gcongr <;> omega
      _ = 1024 * lam * n ^ 3 := by ring
      _ ≤ c * lam * n ^ 3 := by gcongr
  case error => exact eq_of_abs_sub_nonpos implements.abs_error_sub_le
  case security => exact fun S ε secure => add_zero ε ▸ implements.secure secure

end WalkingOut
