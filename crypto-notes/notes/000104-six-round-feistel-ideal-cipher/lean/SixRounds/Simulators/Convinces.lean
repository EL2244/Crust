import SixRounds.Definitions
import Shared.Probability.Basic

/-!
# The form in which the simulators are analysed

The simulators are written without a cache for the cipher's answers and without a limit on their queries. For each of them we
show that every output of the distinguisher is nearly as likely in the ideal world as in the real one, even counting only the
runs in which the simulator asks few *distinct* queries. The cache and the limit are added afterwards, once for all.
-/

noncomputable section
namespace SixRounds
open Cryptography

variable {Q R X Y α : Type}

/-- The simulator's queries in a run of the ideal world, in order and with repetitions. -/
def askedBy (S : Simulator Q R X Y) (f : X → Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → S.State → List X
  | .ret _, _ => []
  | .ask (.inl x) k, s => askedBy S f (k (.inl (f x))) s
  | .ask (.inr z) k, s => (S.step s z).asked f ++ askedBy S f (k (.inr ((S.step s z).run f).1)) ((S.step s z).run f).2

open Classical in
/-- Each output is, up to `ε`, at least as likely in the ideal world, in a run with at most `qS` distinct queries of the
simulator, as it is in the real world. -/
def Convinces (S : Simulator Q R X Y) (C : (Q → R) → X → Y) (primitive : Law (Q → R)) (ideal : Law (X → Y))
    (q qS : ℕ) (ε : ℝ) : Prop :=
  ∀ D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool, D.AtMost q → ∀ b : Bool,
    (primitive.pr fun p => D.run (Sum.map (C p) p) = b) - ε ≤
      ideal.ex fun f => S.init.pr fun s => S.run f D s = b ∧ (askedBy S f D s).toFinset.card ≤ qS

end SixRounds
