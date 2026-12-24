import Vrf.Math.Named.Statement
/-! # A small case of the hybrid -/
noncomputable section
namespace Vrf.Named
open Classical Common

/-- Asks for two names, and says yes if both answers are true. -/
def both (n n' : Bool) (_ : Unit) : Caller (fun _ : Empty => Unit) Bool Bool Prop := do
  let y ← call (Sum.inr n); let y' ← call (Sum.inr n'); pure (y = true ∧ y' = true)
/-- Real answers are always true. Two names give the advantage 3/4, which is twice that of the reduction. One name keeps
its answer. With too small a count the equality fails. -/
def Small : Prop := let f (_ _ : Unit) := true
  (∀ n n' a, Law.Calls Sum.isRight (both n n' a) 2) ∧ ¬ Law.Calls Sum.isRight (both false true ()) 1 ∧
  lwe .closed (pure ()) f (pure ()) (both false true) = 3 / 4 ∧ lwe .closed (pure ()) f (pure ()) (both false false) = 1 / 2 ∧
  Common.lwe .closed (sample (pure ())) f (pure ()) (single 1 f (pure ()) (both false true)) = 3 / 8 ∧
  Common.lwe .closed (sample (pure ())) f (pure ()) (single 0 f (pure ()) (both false true)) = 1 / 2
end Vrf.Named
