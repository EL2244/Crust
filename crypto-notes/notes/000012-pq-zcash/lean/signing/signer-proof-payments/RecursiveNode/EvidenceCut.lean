import RecursiveNode.BlockNodeCheck
/-! THE cut. st e = the blob behind the evidence slot: the object, then one u a bundle, in bundle order. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits List
def cutU (st : Bytes → Bytes) (n : Nat) (e : Bytes) : List W4 × Bytes := let y := st e; let j := y.length - 32 * n; (LedgerRules.ChainCircuits.grp n (y.drop j), y.take j)
theorem grp_len : ∀ n s, (LedgerRules.ChainCircuits.grp n s).length = n | 0, _ => rfl | n + 1, _ => congrArg (· + 1) (grp_len n _)
variable {o : Ops W4} {P : Par} {k : W4} {st st' : Bytes → Bytes} {g : Rgy} {Vf Vf' : Nat → Nat → Leaf.Dg → Bytes → Bool} {z : Pack W4 × Bytes} {e : Bytes} (l : 0 < g.blk)
include l
/-- an accepted blob has the one length, and exactly one u a bundle -/
theorem cut_len (h : nodeU o P k (cutU st) g Vf z = true) : (st z.2).length = g.blk + 32 * z.1.length ∧ (cutU st z.1.length z.2).1.length = z.1.length := by
  simp only [nodeU, paidU, formU, cutU, Bool.and_eq_true, beq_iff_eq, length_take, ite_true] at h
  exact ⟨by have := h.2.1.2; omega, grp_len ..⟩
/-- no byte is free: two accepted blobs of a pack with the same words u and object are equal -/
theorem cut_inj (h : nodeU o P k (cutU st) g Vf z = true) (h' : nodeU o P k (cutU st') g Vf' (z.1, e) = true) (q : cutU st z.1.length z.2 = cutU st' z.1.length e) : st z.2 = st' e := by
  have a := (cut_len l h).1; have b := (cut_len l h').1; obtain ⟨u, v⟩ := Prod.mk.inj q; dsimp only at b
  rw [← take_append_drop _ (st z.2), v, grp_inj (by simp; omega) (by simp; omega) u, take_append_drop]
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.cut_inj
