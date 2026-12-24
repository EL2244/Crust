import Ledger.JoinedGameTable
import Ledger.Statements
namespace PrunedLedger.LedgerResults
variable {P : Params} (H : Hash Nat)
/-- On a witnessed chain, a note is spent at most K + 1 epochs after the block that made it. -/
theorem spend_age (hP : P.Ok) (ch : WChain) : UpTo H (callsV P H ch) (Wd P H ch → ∀ x ∈ forms ch, ∀ N ∈ x.2.ins,
    ∃ y ∈ forms ch, N.tri H ∈ y.2.makes H ∧ x.1 / P.E ≤ y.1 / P.E + P.K + 1) := upTo_iff.2 fun C W x m N n => by
  obtain ⟨j, hj, n⟩ := List.mem_flatMap.1 n
  have v := W.1.2 x m j (List.mem_range.1 hj)
  have n2 := (W.1.1.2.2.1 _ (mem_pub m)).2.1
  obtain ⟨s, ms, rfl⟩ : ∃ s ∈ (x.2.v j).spends, s.1 = N := by
    rw [← List.map_fst_zip (l₁ := (x.2.v j).ins) (l₂ := (x.2.v j).ev) v.2.2.2.2.2.2.1.1.ge] at n
    exact List.mem_map.1 n
  have le : x.2.ℓ ≤ ch.length := n2.1.trans (List.getElem?_eq_some_iff.1 (mem_forms.1 m).choose_spec.1).1.le
  obtain ⟨⟨-, Y, my, k⟩, -⟩ := (birth_absence_form hP H ch x.2.ℓ (x.2.inst P (anchor P H (ch.pub.take x.2.ℓ)) j) (x.2.v j) (C.mono (List.append_subset.2 ⟨fun _ a => a, fun c a =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨x, m, (List.mem_cons.1 a).elim (fun e => e ▸ List.mem_append_left _ (.tail _ (.head _)))
      fun a => List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, a⟩)⟩)⟩)) W.1 le rfl v).2 s ms
  exact ⟨_, my, k, spend_window H x.1 _ j x.2 n2 v s ms⟩
end PrunedLedger.LedgerResults
