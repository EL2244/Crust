import Join.SpecifiedCalls
import Join.RealFormatLink
import Join.PressWorld
/-! Programs against the specified calls, tested by V7, and rows with K = 0, which fit only kits with no node type. -/
open Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger WitnessLedger.Real LoggedLedger.Frame
section
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
/-- Any program against the specified calls, tested by V7. -/
structure Told {S : Sys} {F : Fmt S} (is : F.Is) (P : Par S.Hash) (U : Spec S) extends Reads (F.heads is) P where
  p : Wp U.W U.A (Out F P)
  (Q Fd δ : ℕ)
  d0 : S.Rec × F.Head
  apart : ∀ id b l, typed id b l → ¬ appr id
  costs : p.Costs (fun w => (U.flds w).length) Q Fd
noncomputable def Told.bare {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {G : Spec S} (X : Told is P G) : Bare is P :=
  {X with X := G.calls, V7 := G.V7, acc := fun _ _ => Spec.V7.acc}
end
/-- Rows with K = 0 fit only kits with no node type. -/
theorem no_node {C : Car} {R : Kit C} {r : NRow} {π ap} (z : R.Sized r π ap) (K0 : r.K = 0) (id) : R.leaf id :=
  by_contra fun n => by have := (z.nodes id n).2.2.1.2; omega
end LoggedLedger
