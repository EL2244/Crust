import PrunedLedger.BoxCallLocality
namespace PrunedLedger.LedgerResults
open M
/-- The box of steps makes the true checks: reading H on the listed calls changes nothing. -/
theorem privacy_box_checks (P T S' dc H) (b : Bx) : (∀ r x, b.put P T S' dc (on H b.L) r x = b.put P T S' dc H r x) ∧
    ∀ c ch, Derived P T (on H b.L) b c ch ↔ Derived P T H b c ch :=
  have g : Agree H (on H b.L) b.L := fun _ m => if_pos m
  ⟨fun _ => put_eq g, fun _ _ => ⟨derived_loc fun c m => (g c m).symm, derived_loc g⟩⟩
end PrunedLedger.LedgerResults
