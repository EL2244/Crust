import LedgerRules.DesignLaws
namespace LedgerRules.ChainCircuits
/-- stdFour with the default wallet's anchor depth -/
def Par.stdEight : Par := { Par.stdFour with D := 8 }
theorem stdEight_ok : Par.stdEight.Ok := by constructor <;> first | (intro _; rfl) | decide
def Par.stdL (L : Nat) : Par := { Par.stdEight with L }
theorem stdL_ok {L} (h : L < 4096) : (Par.stdL L).Ok := let ⟨a, b, _, d, e, f, g, i⟩ := stdEight_ok; ⟨a, b, h, d, e, f, g, i⟩
end LedgerRules.ChainCircuits
