import Games.N000008.Selection
import Games.Layer.Cost
/-! Note 000008: the budgets of a key-only forger. -/
open Sylvanite Faest Selection
namespace Games.N000008

/-- The standard form of a forger of the note calls the last hash, and the hashes `g_j`, as often as the forger does. -/
theorem nma_cost (S : Selection.Scheme) (o : S.Others) {α} (p : Prog S.All α) (n : ℕ) :
    (p.AtMost Scheme.Query.isLast n → ((dice p).subst (fix S o)).Cost (·.isRight.toNat) n) ∧
    (p.AtMost (fun q : S.Query => q matches .g ..) n → ((dice p).subst (fix S o)).Cost (·.isLeft.toNat) n) := by
  constructor <;> refine fun h => cost_subst (fun q => ?_) ((dice_cost ..).1 h) <;> cases q
  all_goals first | exact .pure _ _ | exact .query _ _ 0 fun _ => .pure _ _

end Games.N000008
