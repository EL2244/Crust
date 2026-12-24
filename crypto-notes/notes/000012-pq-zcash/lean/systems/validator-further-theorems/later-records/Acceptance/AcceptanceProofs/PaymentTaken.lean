import Acceptance.AcceptanceProofs.PaymentBlock
/-! Two counting lemmas. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block tq grow shut zid name fmd climb ByteValidator.dig
theorem one_list (a : ℕ) : (((∅ : Std.HashMap ℕ ℕ).insert a 1).toList.filter (2 < ·.2)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  rintro ⟨k, v⟩ m
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, Std.HashMap.getElem?_insert] at m
  split at m <;> simp_all
  omega
theorem cd_le {a a' b} (h : a ≤ a') : cd a b ≤ cd a' b := Nat.div_le_div_right (by omega)
end ByteValidator.LedgerBytes
