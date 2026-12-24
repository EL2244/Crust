import Acceptance.WalletRows.WalletRows
import Acceptance.WalletRows.Calls
import Acceptance.WalletRows.LoadTests
import Authority.ApprovalTables.Plain
/-! wdOf fits a string to n bytes. The builder (NextBlock/Code/HostParts.lean) and sweeps use it. -/
namespace ByteValidator
def wdOf (n : Nat) (s : Str) : Wd n := ⟨SealLevels.fit n s, by simp [SealLevels.fit, zero]⟩
end ByteValidator
