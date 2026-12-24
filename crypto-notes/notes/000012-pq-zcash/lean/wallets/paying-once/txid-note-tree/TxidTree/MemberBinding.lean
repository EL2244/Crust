import TxidTree.TypedPathAnyTag
/-! A member binds its bodies: with the binding of anchors read on member words (ls := members), equal anchors give equal txids, epochs, fees, changes and pairs below. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {y y' : Mem W} (nc : NC o.H (zero o) D) (c : y.calls o P ⊆ D) (c' : y'.calls o P ⊆ D) (e : y.word o P = y'.word o P)
include nc c c' e
theorem ids_inj : y.ids o P = y'.ids o P := by
  have a := op_live (o := o) (D := D) (t := DomainTagNumber.wb) (Lf := fun x l => Ty o D DomainTagNumber.wb x ∧ l = [x]) (g := id) (v := ([·])) (ys := y.ids o P) (tree_fits _)
    (by rw [List.map_id]; exact fun x m => c (List.mem_append_left _ m)) fun z m => ⟨ids_c c z m, rfl⟩
  have b := op_tree (o := o) (D := D) (t := DomainTagNumber.wb) (Lf := fun x l => Ty o D DomainTagNumber.wb x ∧ l = [x]) (g := id) (v := ([·])) nc (fun _ _ h => h.1) (ys := y'.ids o P) (l := (y.ids o P).flatMap ([·]))
    (by rw [List.map_id]; exact fun x m => c' (List.mem_append_left _ m)) (fun z m => ⟨ids_c c' z m, fun l h => h.2⟩) (by rw [List.map_id] at a ⊢; unfold Mem.word at e; rw [← e]; exact a)
  simpa using b
theorem mem_bind {b} (m : b ∈ y.bodies) : ∃ b' ∈ y'.bodies, wIn o P b = wIn o P b' ∧
    ((∀ g ∈ b.pairs ++ b'.pairs, g.1 ≠ zero o ∧ g.2 ≠ zero o) → b.pairs.map (·.1) = b'.pairs.map (·.1) ∧ b.pairs.map (·.2) = b'.pairs.map (·.2)) := by
  have i := ids_inj nc c c' e
  cases y with
  | mints => cases m
  | stamp bs =>
    have k : wid o P b ∈ y'.ids o P := i ▸ List.mem_map_of_mem m
    obtain ⟨a0, a1, a2⟩ := body_c c m
    cases y' with
    | mints cs => obtain ⟨x, mx, q⟩ := List.mem_map.1 k; exact absurd (nc.args (c' (List.mem_append_right _ (List.mem_map_of_mem mx))) a0 q).1 (by decide)
    | stamp bs' =>
      obtain ⟨b', m', q⟩ := List.mem_map.1 k; obtain ⟨b0, b1, b2⟩ := body_c c' m'
      have w := (nc.args a0 b0 q.symm).2
      refine ⟨b', m', w, fun z => ?_⟩
      simp only [wIn, List.cons.injEq] at w
      have n : ∀ {l : List (W × W)} {f : W × W → W}, (∀ g ∈ l, f g ≠ zero o) → zero o ∉ l.map f := fun h m => let ⟨g, a, q⟩ := List.mem_map.1 m; h g a q
      exact ⟨op_side nc b1 (n fun g a => (z g (List.mem_append_right _ a)).1) (w.2.2.2.2.1 ▸ side_live a1 (n fun g a => (z g (List.mem_append_left _ a)).1)),
        op_side nc b2 (n fun g a => (z g (List.mem_append_right _ a)).2) (w.2.2.2.2.2.1 ▸ side_live a2 (n fun g a => (z g (List.mem_append_left _ a)).2))⟩
/-- a member fixes the txid and the fee change of each of its bundles -/
theorem mem_txid {b} (m : b ∈ y.bodies) : ∃ b' ∈ y'.bodies, b.m o P = b'.m o P ∧ b.cmF = b'.cmF := by
  obtain ⟨b', m', w, _⟩ := mem_bind nc c c' e m
  simp only [wIn, List.cons.injEq] at w; exact ⟨b', m', w.2.2.2.1, w.2.1⟩
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.mem_txid
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.mem_bind
