import TxidTree.ProvedRecord
/-! The file record by product: Up and equal multisets give the record; no read, count, collision or Nodup is used. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe
variable {W : Type} [DecidableEq W] {o : Ops W}
theorem rec_perm (od : Gap.Ord o.lt) {l s t u v k} {F : List W} (n1 : one o ∉ F) (h : up o no (l+1) (.quad s t u v) = some (zero o, one o, k)) (h6 : l = 0 ∨ t.word o ≠ zero o)
    (pm : F.Perm ((ws o (l+1) (.quad s t u v)).filter (· ≠ one o))) : [s.word o, t.word o, u.word o, v.word o] = topQuad o (sortW o F) := by
  have z : zero o ≠ one o := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, y⟩ := up_quad h; cases y; exact x
  obtain ⟨G, len⟩ := good od h
  have ss := (List.pairwise_cons.1 G.s).2
  have tl := tail_ones od ss fun x m => G.le x (List.mem_cons_of_mem _ m)
  have lt : cnt o (ws o (l+1) (.quad s t u v)) < 3 * 4^(l+1) := len ▸ List.length_filter_lt_length_iff_exists.2 ⟨_, G.m, by simp⟩
  have ke : (ws o (l+1) (.quad s t u v)).filter (· ≠ one o) = sortW o F := by
    refine List.Perm.eq_of_pairwise (le := fun a b => o.lt b a = false) (fun a b _ _ p q => ?_) (ss.filter _) (sortW_sorted o od F) (pm.symm.trans (sortW_perm o F).symm)
    refine Classical.byContradiction fun e => ?_
    rcases od.tot _ _ e with s | s
    · rw [q] at s; cases s
    · rw [p] at s; cases s
  rw [cnt, ke] at tl lt; rw [len] at tl
  generalize hks : sortW o F = ks at *
  have n : one o ∉ ks := fun m => n1 ((sortW_perm o F).mem_iff.1 (hks ▸ m))
  have f := (fit od z n (p := 0) h rfl (by rw [tl, ← seq_pad]; congr 2; omega)).2.2.resolve_left (by simp [Tq.kids])
  have d : depQuad ks = l := dep_eq (by omega) (h6.imp id fun x => by
    have e : t.word o = nodeQuad o ks l 1 := by simp only [Tq.kids, four, List.cons.injEq] at f; exact f.2.1
    rw [e] at x; cases l <;> simp only [nodeQuad] at x <;> split at x <;> simp_all)
  rw [topQuad, d]; exact f
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.rec_perm
