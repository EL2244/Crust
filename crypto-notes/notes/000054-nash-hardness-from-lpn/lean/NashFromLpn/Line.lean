import NashFromLpn.Line.Circuits
import NashFromLpn.Line.Sink

/-!
# From boxes to a line (Sections 2.2, 8.2 and 8.3)

A walker opens the root by going through the whole tree, reversibly (`Line/Pebbling`). The snapshots of this walk are the vertices
of our line (`Line/Snapshots`). Any one step is computed quickly (`Line/AnyStep`), so the line is given by small circuits
(`Line/Circuits`). Whoever finds its end holds the combination of the root.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Walk

/-- **Proposition 8.4.** If the boxes hold their shares, then the instance is the single line of the true snapshots. -/
theorem Walk.Computes.isLineThrough {d : ℕ} {boxes : Boxes d} {share : Node → Str d} {I : MeteredLine} {φ : Vertex d ≃ Str I.n}
    (h : Computes boxes I φ) (hold : boxes.Hold share) : I.IsLineThrough (fun u => φ (snapshot share u)) (steps d) where
  first := by rw [snapshot_zero, h.zero]
  meter u le := by rw [h.meter, meter_snapshot hold le]
  edge u lt := by simp only [h.succ, h.pred, succ_snapshot hold lt, pred_snapshot hold lt, and_self]
  last := by rw [h.succ, succ_last]
  isolated y other := by
    obtain ⟨v, rfl⟩ := φ.surjective y
    have invalid : ¬Valid boxes v := fun valid => other _ valid.1 (congrArg φ (valid.eq_snapshot hold))
    simp only [h.succ, h.pred, h.meter, isolated boxes v invalid, and_self]

/-- Boxes that can be tried in polynomial time give an instance of End-of-Metered-Line in polynomial time. If they hold their
shares, then it is a single line, and the register `root` of its solution holds the combination of the root. -/
theorem exists_line {α : Type} {e : α → Tree} {d : α → ℕ} {boxes : ∀ a, Boxes (d a)} (hd : PTime e d)
    (hboxes : PTime (ext e fun a => List F2 × Str (d a)) fun p => boxes p.1 p.2.1 p.2.2) :
    ∃ (I : α → MeteredLine) (root : ∀ a, Str (I a).n → Str (d a)), PTime e I ∧
      (PTime (ext e fun a => Str (I a).n) fun p => root p.1 p.2) ∧
      ∀ a share, (boxes a).Hold share → (I a).IsSingleLine ∧ ∀ x, (I a).IsSolution x → root a x = combination share [] := by
  obtain ⟨I, φ, written, numbering, computes⟩ := exists_circuits hd hboxes
  refine ⟨I, fun a x => ((φ a).symm x).2 (slot (d a) []), written, by polytime [numbering.bwd], fun a share hold => ?_⟩
  have line := (computes a).isLineThrough hold
  refine ⟨⟨_, _, line⟩, fun x solution => ?_⟩
  obtain rfl := (sink_is_only_solution _ _ _ line x).1 solution
  simpa [snapshot] using held_slot share (p := []) (u := steps (d a)) (by simp [config_steps])

end NashFromLpn
