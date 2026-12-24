import WalkingOut.Oracle.Eve.Coupling.Merging
import WalkingOut.Oracle.Eve.Coupling.SameSession
import WalkingOut.Oracle.Eve.Shortfall

/-!
# Eve succeeds on average over the oracle (Section 10.5)

The five steps are put together here. In the ideal experiment Eve predicts Bob's key as well as Alice does, and outside
a few rare events that experiment is a real session. So in a real session she falls short by at most twice the
probability of those events.
-/

namespace WalkingOut.Oracle.Ideal.Attack
open Cryptography Forest
open scoped Finset
variable {W : Forest} {Cn M : Type} [Finite Cn] [Nonempty Cn] (T : Attack W Cn M) {n N γ θ B : ℕ} {σ δ : ℝ}

/-- **Eve predicts Bob's key almost as well as Alice does,** on average over the cells that she is not given. Her
cut-off falls by `γ` with each turn, down to that of the parties. The three terms of the bound are for incomplete stages
and intersection queries, for drops, and for repeated labels. -/
theorem eve_predicts (sparse : W.Sparse B σ) (pos : 1 ≤ B) (few : T.AtMost n) (shallow : T.Within θ)
    (thorough : T.Thorough n δ) (total : T.totalQueries n ≤ N) (cutOffs : ∀ e, T.cutOff e = θ + (T.count - e) * γ) :
    ((unif W.Config).ex fun y => T.shortfall T.eve (answer (patch T.U T.x₀ y))) ≤
      2 * (2 * T.count * δ + (2 * N / 2 ^ γ + (N + 1) * (4 * N + 2 * #T.U) * σ)) := by
  have above (e : ℕ) : θ ≤ T.cutOff e := by simp [cutOffs]
  have falls (e : ℕ) (lt : e < T.count) : T.cutOff e = T.cutOff (e + 1) + γ := by
    rw [cutOffs, cutOffs, show T.count - e = T.count - (e + 1) + 1 by omega]
    ring
  let session (x : W.Config) (c : Bool → Cn) := T.play (answer x) c T.count
  -- If the ideal parties disagree, so do the real ones.
  have disagree := T.pr_ideal_le_real sparse few total γ
    (I := fun ω => ¬T.finalOutput ω false = T.finalOutput ω true)
    (fun x c => ¬(session x c).2 false = (session x c).2 true) fun ω x _ calm given merges differ => by
      rwa [(calm.real_eq_ideal shallow above falls given merges).2]
  -- If the ideal Eve is right, so is the real one.
  have predicts := T.pr_ideal_le_real sparse few total γ
    (I := fun ω => (T.finalView ω).bestGuess = T.finalOutput ω true)
    (fun x c => (T.eve (session x c).1).run (answer x) = (session x c).2 true) fun ω x _ calm given merges right => by
      obtain ⟨same_guess, same_outputs⟩ := calm.real_eq_ideal shallow above falls given merges
      rwa [same_guess, same_outputs]
  rw [Law.pr_not, Law.pr_not, pr_unif_prod] at disagree
  rw [pr_unif_prod] at predicts
  simp only [Turns.shortfall_eq, Law.ex_sub]
  linarith [T.bestGuess_beats_alice, T.pr_not_calm_le sparse pos few thorough total]

end WalkingOut.Oracle.Ideal.Attack
