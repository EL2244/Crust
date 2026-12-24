import Ledger.BreakTable
import Ledger.ToyRuns
/-! For each row of the table of breaks, Hr is a hash that is constantly 0 on the tags that the row does not need, those of keys and seeded words apart. Under the hash of row 1, the deposit still has witnesses for its ring. Row 6 contains the breaks of every other row. -/
namespace PrunedLedger.CheckInstances
open PrunedLedger PrunedLedger.ToySizeRuns
set_option synthInstance.maxSize 4000
instance (r H D) : Decidable (CleanOn r H D) := by unfold CleanOn; infer_instance
/-- tags outside row r are constant 0 -/
def Hr (r : Nat) : Hash Nat := fun t a => if t ∈ one r ∨ t ∈ zero r ∨ t = .key ∨ t = .co ∨ (across r).any (fun x => x.1 = t ∨ x.2 = t) then H t a else 0
def ch (G : Hash Nat) : WChain :=
  let K := keys G S 1001; let ad := fun k => (K.full G k ⟨0, 0, 0, 0⟩).pk G
  let q : Req Nat := ⟨[], [(ad 0, 30)], ad 2, 5, 3, -35, 77, [4], 9, [9]⟩
  let c : WChain := [[pform P G S K (sigKey G 1001) q 1 [9] [] 0 1], [], [], []]
  c ++ [[pform P G S K (sigKey G 1001) (sweep P 0 (outOf (plan P G K q 1 id [9]).run 30) 8 4) 2 [] c.pub 4 0]]
theorem row_one : let G := Hr 1; ∀ x ∈ forms (ch G), x.1 = 0 → Ring P G (anchor P G []) x.2 := by decide +kernel
theorem rows : (∀ r ∈ [1, 2, 3, 4, 5, 7], one r ⊆ one 6 ∧ zero r ⊆ zero 6 ∧ across r ⊆ across 6) ∧ (one 6).length = 25 := by decide
end PrunedLedger.CheckInstances
