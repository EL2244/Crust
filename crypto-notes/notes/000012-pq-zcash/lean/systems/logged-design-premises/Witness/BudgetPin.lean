import Premises.TheftOnBytes
/-! The budget admits a call and a press, at their stated costs. -/
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {G : Spec S} {P : Prover S} {O : Type}
theorem Pw.ask_costs (w : G.W) (o : O) : (Pw.ask w fun _ => .done o : Pw G P O).Costs 1 (G.flds w).length := ⟨one_pos, le_rfl, fun _ => trivial⟩
theorem Pw.press_costs (e : P.Req) (o : O) : ∃ m, (Pw.press e fun _ => .done o : Pw G P O).Costs
    ((G.need (P.x e)).length + (G.ty P.id).size + 2 * (S.last P.id + 1)) m :=
  ⟨_, _, _, 0, 0, Spec.ready_costs e, le_rfl, le_rfl, fun _ => trivial⟩
end LoggedLedger
#print axioms LoggedLedger.Pw.press_costs
