import Ledger.NodeKeyTable
namespace PrunedLedger
open Hide KeyedHops Classical
theorem Nd.tag {U P S rs} {G : Entry U T → Prop} {D t a k} (h : Nd P S rs G D (.h t a))
    (e : keyOf (.h t a) = some k) (n : kindT k ≠ 0) : t ∈ tagsOf (kindT k) := by
  generalize e' : Tm.h t a = y at h
  cases h <;> cases e'
  case free h _ _ => simp [keyOf, h] at e
  all_goals cases e
  case k1 => rw [kind_sk]; decide
  case γ => rw [kind_co]; simp; decide
  case pad => rw [kind_co]; simp; decide
  case κ => rw [tm_rc, kind_rc]; decide
  case cm => rw [kind_κ]; decide
  case κw => exact absurd rfl n
  case cmw => exact absurd rfl n
  all_goals first | exact .head _ | exact .tail _ (.head _)
theorem Nd.tagged {U P S rs} {G : Entry U T → Prop} {D x} (ok : ∀ e, G e → EOkFixed P S rs G e) (hP : P.Ok)
    (h : Nd P S rs G D x) : Tagged x := fun _ _ _ s => (Nd.sub ok hP s h).tag
end PrunedLedger
