import Ledger.ByteEncoding
import BranchLedger.ByteEncoding
/-! What a named opening adds to the lists that the finders search, at the widths in bytes. No bound counts these calls. -/
namespace LoggedLedger.Witness
variable {L : Type} [Field L]
/-- Each named opening puts 2^10 names on the list of `ShortCol`, and at most 2^12 calls on the two lists together. -/
theorem opening_calls (Z : WitnessLedger.Real.Side L) (V : Z.par.View) :
    (V.named.flatMap (·.short)).length = 2 ^ 10 * V.named.length ∧ V.named.flatMap (·.short) <:+ V.short ∧
      ∀ o ∈ V.named, o.wide.length + o.short.length ≤ 2 ^ 12 := by
  refine ⟨?_, List.suffix_append _ _, fun o _ => ?_⟩
  · induction V.named with
    | nil => rfl
    | cons o l ih => rw [List.flatMap_cons, List.length_append, ih, WitnessLedger.Par.Opening.short, List.length_map, List.length_range, List.length_cons, Nat.mul_succ, Nat.add_comm]
  · simp only [WitnessLedger.Par.Opening.wide, WitnessLedger.Par.Opening.short, WitnessLedger.Par.Opening.calls, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    omega
/-- The same for the ledger with upgrades. -/
theorem branch_opening_calls (Z : BranchLedgers.Real.Side L) (V : Z.par.View) :
    (V.named.flatMap (·.short)).length = 2 ^ 10 * V.named.length ∧ V.named.flatMap (·.short) <:+ V.short ∧
      ∀ o ∈ V.named, o.wide.length + o.short.length ≤ 2 ^ 12 := by
  refine ⟨?_, List.suffix_append _ _, fun o _ => ?_⟩
  · induction V.named with
    | nil => rfl
    | cons o l ih => rw [List.flatMap_cons, List.length_append, ih, BranchLedgers.Par.Opening.short, List.length_map, List.length_range, List.length_cons, Nat.mul_succ, Nat.add_comm]
  · simp only [BranchLedgers.Par.Opening.wide, BranchLedgers.Par.Opening.short, BranchLedgers.Par.Opening.calls, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
    omega
end LoggedLedger.Witness
