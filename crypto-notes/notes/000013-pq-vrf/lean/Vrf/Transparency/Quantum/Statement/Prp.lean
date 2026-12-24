import Vrf.Core.Statement.Problems
/-! # A pseudorandom permutation with tests of its key -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common
/-- Core's `prp`, where the distinguisher may also ask whether a key is the secret one. In the ideal game all tests fail. -/
def prp {Q K X : Type} {A : Q → Type} [Fintype K] [Nonempty K] [Fintype X] (E : Env Q A) (F : K → X → X)
    (D : Prog (Q ⊕ X ⊕ K) (Two A (Two (fun _ => X) fun _ => Bool)) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif K); D.via fun | .inl y => call y | .inr (.inl x) => pure (F k x) | .inr (.inr k') => pure (k' = k)) -
  E.Pr (do let π ← sample (unif (Equiv.Perm X)); D.via fun | .inl y => call y | .inr (.inl x) => pure (π x) | .inr (.inr _) => pure false)
end Vrf.Transparency.Post
