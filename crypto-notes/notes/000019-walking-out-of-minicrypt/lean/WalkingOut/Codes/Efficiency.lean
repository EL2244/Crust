import WalkingOut.Codes.Circuits
import WalkingOut.Runs.Protocol

/-!
# The walk on codes is a protocol with `2L + 3` messages

A run has `L + 1` rounds and small circuits, and there are polynomially many runs.
-/

namespace WalkingOut

/-- **The walk has `2L + 3` messages and polynomial size.** -/
theorem walk_is_efficient : Statements.WalkIsEfficient := by
  obtain ⟨c, one_run⟩ := onCodes_sized.exists
  obtain ⟨d, protocol⟩ := walks_are_protocols
  obtain ⟨total, polynomial⟩ :=
    (Parameters.le_pow (fun p => (p.k + 1 + numRuns p.k p.lam + p.size ^ c + 1) ^ d) (by unfold numRuns; ptime)).exists
  refine ⟨total, fun F _ _ _ _ n k lam _ _ => ?_⟩
  let p : Parameters := ⟨F, n, k, lam⟩
  exact (protocol _ (numRuns k lam) _ _ _ _ _ _ (onCodes F n k) k.succ_pos (one_run p)).mono (polynomial p)

end WalkingOut
