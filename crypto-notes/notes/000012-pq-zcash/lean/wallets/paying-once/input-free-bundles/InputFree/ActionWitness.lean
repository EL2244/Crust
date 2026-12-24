import InputFree.BareBundleExample
/-! The action statement on the example chain, with its toy hash: one group that spends a note, one that shows only the extra pair. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
theorem vok_G : Cx kitL.o kitL.P DG ∧
    (Fam.const box (NS kitL) kitL.ok).Ok (· ∈ sG.log) DG (ChainCircuits.leaves kitL.o kitL.P sG.ch) (views kitL.o kitL.P sG.ch) ZG [] ∧
    (Fam.const box (NS kitL) kitL.ok).Ledger ZG [] ∧
    (∃ z ∈ ZG, z.c = 1 ∧ (z.sps kitL.o kitL.P).length = 1 ∧ VOk kitL.o kitL.P (HS kitL) (z.x kitL.o kitL.P 0) (z.vw 0)) ∧
    ∃ z ∈ ZG, z.c = 1 ∧ z.b.n = 0 ∧ (z.vw 0).bd = true ∧ VOk kitL.o kitL.P (HS kitL) (z.x kitL.o kitL.P 0) (z.vw 0) := by
  obtain ⟨c, H, -⟩ := good_G
  have k : (ZG.any (fun z => z.c == 1 && (z.sps kitL.o kitL.P).length == 1) && ZG.any fun z => z.c == 1 && z.b.n == 0 && (z.vw 0).bd) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, any_eq_true, beq_iff_eq] at k
  obtain ⟨⟨y, my, y1, y2⟩, z, mz, ⟨z1, z2⟩, z3⟩ := k
  exact ⟨c, H.fam c, (H.fam c).ledger c, ⟨y, my, y1, y2, ((H.body y my).1.v 0 (by omega)).1⟩, z, mz, z1, z2, z3, ((H.body z mz).1.v 0 (by omega)).1⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.vok_G
