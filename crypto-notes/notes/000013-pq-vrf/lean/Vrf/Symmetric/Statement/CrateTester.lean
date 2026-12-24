import Vrf.Symmetric.Statement.CrateQuantum
import Vrf.Core.Statement.Laws
/-! # The VRF of the crate is pseudorandom against quantum queries, if prediction is hard -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum
variable {In : Type} {u : Setting}

abbrev QuantumTester (In : Type) (u : Setting) := Attacker (outputs In u).Pub _ (outputs In u).Tests Prop
/-- The tester inside Core's reduction, which answers challenges from outputs as the world b does. -/
def answering (A : QuantumTester In u) (b : Bool) : Foe In u := A.inside ((outputs In u).answers (fun _ => unif Dg) b)
/-- **Pseudorandomness.** The tester makes q oracle calls in d layers, h classical ones, and n requests and challenges. Both
players keep these counts, and each adds the bound of CrateQuantum. -/
def CrateTester : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)] (ν : ℕ)
  (A : QuantumTester In u) (q d h n : ℕ), u.Crate → u.Wired → 0 < ν → A.Caps Sum.isLeft 1 q d h →
  (∀ k, Law.Calls Sum.isRight (A.tree k).skel n) →
  let err := quantumErr (params In u) ν n (work q d (h + 1280 + n * npHide (params In u) : ℕ))
  let root b := √((4 * d + 1) * ((probed In u).chance (aesWorld In u) ((probed In u).predicts (q + 1)) (predictor ν (answering A b)) + err))
  (∀ b, (answering A b).Caps Sum.isLeft 1 q d h ∧ ∀ k, Law.Calls Sum.isRight ((answering A b).tree k).skel n) ∧
  |(outputs In u).pseudorandom (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.shadow| ≤
    root true + root false + 4 / 2 ^ 128
end Vrf.Symmetric.AsconVrf
