import Vrf.Hash.Lms.Statement
import Vrf.Hash.OneInput.Proof.Correct
/-! The encoding of points is prefix-free, apart from digests. -/
namespace Vrf.Hash.Lms
open Common OneInput Standards.Rfc8554
theorem tags : be 2 D_PBLC = [128, 128] ∧ be 2 D_MESG = [129, 129] ∧ be 2 D_LEAF = [130, 130] ∧ be 2 D_INTR = [131, 131] := by decide
theorem low_tag (i : Fin 32768) (x y : Bytes) (t : Fin 256) (h : 128 ≤ t) : ¬ be 2 i ++ x <+: t :: y ∧ ¬ t :: y <+: be 2 i ++ x := by
  have : 128 ≤ t.1 := h
  constructor <;> intro e <;> have := congrArg Fin.val (List.cons_prefix_cons.1 e).1 <;> simp only [Fin.val_ofNat] at this <;> omega
theorem encoded : Encoded := fun p a b u v h => by
  rw [← List.append_nil a.bytes, ← List.append_nil b.bytes] at h
  cases a <;> cases b <;> simp only [Point.bytes, tags, List.nil_append, List.cons_append, List.append_assoc, List.cons_prefix_cons, pre_str, pre_nodes,
    pre_be (k := 4) (N := 2 ^ 32) (by norm_num), pre_be (k := 2) (N := 32768) (by norm_num), Fin.reduceEq, false_and, and_false, true_and] at h <;>
    first | exact absurd h.2.2 (low_tag _ _ _ _ (by decide)).1 | exact absurd h.2.2 (low_tag _ _ _ _ (by decide)).2 | skip
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]; exact .inl rfl
  · rw [h.1, h.2.1, h.2.2.1]; exact .inl rfl
  · rw [h.1, h.2.1, h.2.2.1]; exact .inl rfl
  · rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]; exact .inl rfl
  · obtain ⟨rfl, rfl, rfl, x, k⟩ := h
    simp only [List.append_nil] at k
    subst k
    by_cases n : x = []
    exacts [.inl (by simp [n]), .inr ⟨_, _, _, _, x, n, rfl, rfl⟩]
  · rename_i pk _ _ _ pk' _ _ _
    have : pk = pk' := funext fun i => by
      refine Fin.addCases (m := 16) (n := 32) (fun i => ?_) (fun i => ?_) i
      exacts [congrFun h.1 i, congrFun h.2.2.1 i]
    rw [this, h.2.1, h.2.2.2.1, (pre_msg u v h.2.2.2.2).1]; exact .inl rfl
end Vrf.Hash.Lms
