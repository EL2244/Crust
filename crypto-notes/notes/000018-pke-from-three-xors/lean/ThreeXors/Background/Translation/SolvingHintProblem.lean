import ThreeXors.Background.Translation.SumsProgramsAndCircuits
import Foundations.Prob.Pairwise

/-! A solver for the hint problem (Definition 12.42) in the working definitions is one in the library's sense. So
hardness that is proved in the library holds in the working definitions. -/

open scoped Classical

namespace LongLabels
open ThreeXors ThreeXors.Bridge Filter Pke Pke.Keys

/-- The converse of `ThreeXors.Bridge.hintSolved`: the same circuits succeed with the same probability. -/
theorem hintSolved_back' {n s Z : Nat} (h : HintSolved n s Z) : Notions.HintSolved n s Z := by
  obtain ⟨r, S, hS, h⟩ := h
  refine ⟨r, S, fun ω => hasCircuit_iff.2 (ThreeXors.Split.circ_iff.1 (hS ω)),
    fun c x => le_of_le_of_eq (h c x) (Eq.symm ?_)⟩
  -- Write the probability over a full list of the solver's coins and the inactive entries.
  have fr : ThreeXors.Full (List.finRange (r + 1)) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  refine (Bridge.prob_eq (full_map (fr.pairs (((full_bits n).tuples 2).tuples n))
    (fun p => (p.1, fun q : Fin n × ZMod 2 × Fin n => p.2 q.1 q.2.1 q.2.2)) (fun p => (p.1, fun a b j => p.2 (a, b, j)))
    (fun _ => rfl) fun _ => rfl) _).trans ((prob_map _ _ _).trans (congrArg _ ?_))
  -- For fixed coins, the solver is given the same instance, bit by bit.
  funext ⟨ω, z⟩
  refine congrArg (fun y => @Eq (Fin 2) (S ω (Sum.elim c y) ()) (nth x 0)) (funext fun ⟨a, b, j⟩ => ?_)
  have lt : a.val * n + j.val < n * n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ a.2)
  have e : Notions.Bits.nth (Notions.Description.run (s := s) (m := n * n) c x) (a * n + j) =
      ThreeXors.wire (n + s + n * n) c x (n + s + (a * n + j)) :=
    (dite_eq_left lt).trans (wire_eq (s := s) (m := n * n) c x _)
  by_cases hb : @Eq (Fin 2) b (x a)
  · exact (ite_eq_left hb).trans (e.trans (ite_eq_left hb).symm)
  · exact (ite_eq_right hb).trans (Eq.symm (ite_eq_right hb))

end LongLabels
