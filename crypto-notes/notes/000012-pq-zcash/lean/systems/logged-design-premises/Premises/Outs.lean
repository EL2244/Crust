import Premises.TheftOnApprovals
/-! The bodies of present groups stand in marked blocks, whose items are the reader's outputs (Seals.Done). -/
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine WitnessLedger
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Γ : Game is P} {k : F.Kd} {H : Γ.M.Run} {π : Shf S} {c : S.Sl}
theorem Game.Stage1.out_reads (s : Γ.Stage1 k) (h : s.flat.Out H π) (g : c ∈ s.flat.gs π.rc.id π.rc.hd) :
    ∃ b ∈ (Γ.out H).sealed, ∃ o a, .full (o, π.bd c) a ∈ b.ents :=
  let ⟨_, b, m, o, a, e, _⟩ := (pick_mem h.2).1.2.2.2 c g; ⟨b, m, o, a, e⟩
theorem Game.low_reads {leaf wh} (h : (Γ.low k leaf wh).flat.Out H π) (g : c ∈ Γ.gs1 π.rc.id π.rc.hd) :
    ∃ b ∈ (Γ.out H).sealed, ∃ o, (o, π.bd c) ∈ b.shown := by
  obtain ⟨⟨o, β⟩, m, e⟩ := List.mem_map.mp ((pick_mem h.2).1.2.2 c g).2
  obtain ⟨b, hb, m⟩ := List.mem_flatMap.mp m
  exact ⟨b, hb, o, (Prod.mk.inj e).2 ▸ m⟩
end LoggedLedger
#print axioms LoggedLedger.Game.Stage1.out_reads
#print axioms LoggedLedger.Game.low_reads
