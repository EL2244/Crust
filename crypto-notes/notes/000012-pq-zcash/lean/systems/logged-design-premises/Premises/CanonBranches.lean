import Join.LedgerReading
/-! heads_seen on branches. -/
open Classical
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine
theorem BranchTops.Game.heads_seen {S : Sys} {F : Fmt S} {is : F.Is} {P : BranchLedgers.Par S.Hash} (Γ : BranchTops.Game is P) (H x g) :
    (Γ.pick H x g).1 = Γ.d0 ∨ Γ.Seen H (Γ.pick H x g).1.1 (Γ.pick H x g).1.2 := by
  unfold BranchTops.Game.pick; split_ifs with h; exacts [.inr h.choose_spec.2, .inl rfl]
end LoggedLedger
#print axioms LoggedLedger.BranchTops.Game.heads_seen
