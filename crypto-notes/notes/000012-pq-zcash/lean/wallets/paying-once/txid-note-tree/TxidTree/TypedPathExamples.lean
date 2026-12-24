import TxidTree.WindowRunExamples
import TxidTree.WindowRecordTyped
import TxidTree.MemberBinding
import TxidTree.RecordByProduct
/-! Instances: record_runB, rec_perm, path_any (an nf-like word under another tag), mem_bind. -/
namespace LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
open Safe
def esB := (List.range 2).map fun i => rtB o P 2 1 ((ds.drop (2*i)).take 2)
def DB := nodeCalls o P 2 3 (ds.take 4) ++ nodeCalls o P 2 1 e1 ++ climbCalls o DomainTagNumber.nd (rtB o P 2 1 e1) (pathOf o DomainTagNumber.nd 2 esB 1) ++ z.flatMap (·.calls o) ++ S.flatMap fun g => rdCalls (rds z g)
theorem instRunTyped : linkQuad (val o) (chQuad o false (setOf P false vs) 1) 1 1 (z.map (·.word o)) = chQuad o false (setOf P false vs) 2 := by
  obtain ⟨w, h⟩ := Option.isSome_iff_exists.1 (by decide +kernel : (go vs.reverse).isSome = true)
  have r := go_run _ _ h; rw [List.reverse_reverse] at r
  have wf : ∀ b ∈ e1, Wf o 2 b := by unfold Wf; decide +kernel
  have nb : nodeCalls o P 2 1 e1 ⊆ DB := sb (by decide +kernel)
  exact record_runB (D := DB) (f := 1) (n := 4) (dB := 2) (dE := 2) (bs := ds) (p := pathOf o DomainTagNumber.nd 2 esB 1) (M := B) (l := 0) (rd := rds z)
    ⟨fun _ => rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ od (fun _ _ _ _ e => by simp only [symOps, Term.num.injEq] at e; omega) (nc _) r (by simp [vs]) (by decide) (by decide)
    (by decide +kernel) (sb (by decide +kernel)) nb wf rfl rfl (sb (by decide +kernel)) (by decide +kernel)
    (covB_live (P := P) (by decide) nb wf (by simp [e1, ds])) (sb (by decide +kernel)) (fun g m => sb (by revert g; decide +kernel)) (by decide +kernel)
theorem instP : z.map (·.word o) = topQuad o (sortW o S) := rec_perm (l := 0) (k := S.length) od (by decide +kernel) (by decide +kernel) (.inl rfl) (by decide +kernel)
def nfw := o.H 7 [n 1]
def bN := body 0 [(n 20, n 7), (nfw, n 3)] 3
def cN : List (List (Mem Term)) := [[], [.mints [], .stamp [b1, bN]]]
def pN : NP Term := let w := wIn o P bN; ⟨0, padSplit o [n 20, nfw], w.getD 0 (n 0), w.getD 1 (n 0), n 0, w.getD 3 (n 0), n 0, w.getD 5 (n 0), [], [(true, wid o P b1)],
  pathOf o DomainTagNumber.nd 2 ((cN.getD 1 []).map (Mem.word o P)) 1 ++ pathOf o DomainTagNumber.nd 2 (cN.map (blkR o P 2)) 1⟩
theorem instA : ∃ b, cN[ofBits ((pN.p3.drop 2).map (·.1))]? = some b ∧ nfw ∈ b.flatMap (Mem.leaves o) :=
  path_any (P := P) (dH := 2) (D := (7, [n 1]) :: (nodeCalls o P 2 2 cN ++ pN.callsB o nfw)) (by decide) (by decide) (nc _) (fun _ m => .tail _ (List.mem_append_left _ m)) (.head _)
    (fun _ m => .tail _ (List.mem_append_right _ m)) (by decide +kernel)
example := mem_bind (o := o) (P := P) (y := .stamp [b1, bN]) (y' := .stamp [b1, bN]) (nc _) (fun _ m => m) (fun _ m => m) rfl (b := bN) (by simp [Mem.bodies])
-- a wtxid passes the mint branch, so the tag test is needed
example : ({ pN with kind := 2 } : NP Term).okB o 4 (wid o P bN) (rtB o P 2 2 cN) = true ∧ wid o P bN ∉ (cN.getD 1 []).flatMap (Mem.leaves o) := by decide +kernel
end LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.instRunTyped
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.instP
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.TreeTraces.instA
