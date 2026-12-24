import Join.EightRoundNode
/-! Theorem S2.3 for four slots in one statement: off the first bad set, one table of rows W, fixed by the first two messages, serves all slots. -/
open Finset Polynomial Classical AllButCoins
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems.NodeRounds TapeTheorems.NodeRounds.Sys
variable {F B K' K J I I1 I2 A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K'] [Fintype K] [Fintype K'] [Fintype J] [Fintype I] [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2] [Fintype A1]
  [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q] {S : Sys F B K J I A1 A2 T2 E σ Q} {nf : ℕ} {X : Wide S nf}
  {P : Pack F B I J (I1 × I2) S.k S.Dom}
theorem eight_rounds (h : X.OK) (hP : P.OK S) (r1 : 1 ≤ S.r) (f : I1 × I2 → S.Dom → B) :
    AllBut ((2 / Fintype.card K') ^ (S.r + 1) * (#S.Dom).choose (P.μ * S.k + 2 * S.r + 1) / (S.Θ - S.r).choose (P.μ * S.k + S.r))
      fun ρ : Fin (S.r + 1) → (I1 → K') × (I2 → K') => ∀ g, ∃ W, ∀ c Γ y, X.Sound P f (psi ρ) g W c Γ y :=
  (pinned (K' := K') hP.long r1 f).mono fun _ pin g => (Pack.folds hP pin g).imp fun _ fo c Γ y => Wide.sound h fo c Γ y
end LoggedLedger
