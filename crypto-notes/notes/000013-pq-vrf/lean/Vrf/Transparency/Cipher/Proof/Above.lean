import Vrf.Vole.Statement.QuantumCipher
import Vrf.Qrom.Witness.Trees
/-! The inner nodes above the hidden leaves. -/
noncomputable section
namespace Vrf.Transparency.Post.Ctr
open Classical Vrf.Vole Gadget
-- As Vole.CipherWitness.above_le.
theorem above_le {P ι : Type} (hid : ι → Prop) (t : Tr P ι) : t.above hid + 1 ≤ t.count hid + t.leaves.countP (hid ·) := by
  induction t with
  | leaf x => by_cases h : hid x <;> simp [Tr.above, Tr.count, Tr.leaves, h]
  | node p l r hl hr => rw [Tr.above, Tr.count]; split <;> simp only [Tr.leaves, List.countP_append] <;> omega
theorem few (F : Whole) (c) (hc : Whole.size (F := F) c ≤ F.cap) :
    F.tree.1.above (Whole.hid (F := F) c) + F.tree.2.above (Whole.hid (F := F) c) ≤ F.cap + F.G.τ := by
  have a := above_le (Whole.hid (F := F) c) F.tree.1
  have b := above_le (Whole.hid (F := F) c) F.tree.2
  have n : (F.tree.1.leaves ++ F.tree.2.leaves).countP (Whole.hid (F := F) c ·) ≤ F.G.τ := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (F.formed.1.filter _)]
    refine (Finset.card_le_card_of_injOn (t := Finset.univ) (·.1) (by simp) fun x hx y hy e => ?_).trans_eq (Fintype.card_fin _)
    simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, Whole.hid] at hx hy
    obtain ⟨i, a⟩ := x; obtain ⟨j, b⟩ := y
    obtain rfl : i = j := e
    rw [show a = b from (@of_decide_eq_true _ (_) hx.2).trans (@of_decide_eq_true _ (_) hy.2).symm]
  rw [List.countP_append] at n
  unfold Whole.size at hc
  omega
theorem finite_script {S : Shape} (R : Rel S.K S.Wit S.Pad) (Salt : Type) [Finite R.St] [Finite R.M0] [Finite R.Msg] [Finite Salt] :
    Finite (Script R Salt) := by
  have o (α : Type) [Finite α] : Finite (Option α) := haveI := Fintype.ofFinite α; .of_fintype _
  have : Finite S.First := haveI : Finite S.Fix := inferInstance; inferInstance
  have := o R.Msg
  have := o ((Fin S.ln → S.K) × (Fin S.ln → S.K) × R.Msg)
  have := o ((Fin S.dm → S.K) × S.K)
  infer_instance
end Vrf.Transparency.Post.Ctr
