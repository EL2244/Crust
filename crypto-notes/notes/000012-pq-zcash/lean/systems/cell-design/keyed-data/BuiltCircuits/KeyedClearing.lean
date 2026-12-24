import CellSpec.KeyedAbsence
import KernelRun.Lookup
import BuiltCircuits.Data.KeyedClearing
/-! The kernel runs the checker of the clearing step on the rows that it reads, those of the first slot of the prototype's merge with clearing in the keyed-data mode. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace Cell.Built
open TowerField RowChecker Leaf Recursion KernelRun
open ClearedLeafRows
def testNet : Cell.Par := ⟨"test", 0, 0, 0, 0, fun _ => 0⟩
/-- scale, quick on the powers of y -/
def scaleI (a : T) (l : Lc) : Lc := if a = RowChecker.one then l else l.map fun e => let b := e.2; let p3 := kmI a.c1 b.c2 ^^^ kmI a.c2 b.c1; let p4 := kmI a.c2 b.c2
  (e.1, ⟨kmI a.c0 b.c0 ^^^ p3, kmI a.c0 b.c1 ^^^ kmI a.c1 b.c0 ^^^ p3 ^^^ p4, kmI a.c0 b.c2 ^^^ kmI a.c1 b.c1 ^^^ kmI a.c2 b.c0 ^^^ p4⟩)
theorem scaleI_eq : scaleI = scale := by funext a l; simp only [scaleI, scale, fmul, kmI_eq, Leaf.km_eq]
abstract_steps KeyedTrie.check over req nw km normR scale
theorem clearing_steps : (@req, @nw, km, normR, scale, ()) = (@reqN _ _ same fast, fun X => vr <$> @column X, kmI, normRI, scaleI, ()) := by
  rw [← req_eq, ← nw_eq, kmI_eq, normRI_eq, scaleI_eq]
/-- The checker's run, with the number of shard digits and the first block of the slot that the file names. -/
noncomputable def clearing := KeyedTrie.check testNet KeyedClearing.one KeyedClearing.first KeyedClearing.blocks (tableK KeyedClearing.rows) KeyedClearing.fresh KeyedClearing.place (KeyedClearing.params.getD 0 0) (KeyedClearing.params.getD 1 0)
theorem clearing_ok : clearing.toBool = true := by rw [clearing, KeyedTrie.check.over_eq _ clearing_steps, tableK_eq]; decide +kernel
/-- clearing_sound with no check left -/
theorem clearing_built : ∃ d out ex s, clearing = .ok ((d, out, ex), s) ∧ ∀ w, ValidW KeyedClearing.one KeyedClearing.first KeyedClearing.blocks KeyedClearing.rows w →
    KeyedTrie.Cleared testNet (KeyedClearing.params.getD 0 0) (d.e w) (out.e w) (ex w).nf0 (ex w).rt0 (ex w).nf1 (ex w).rt1 (ex w).u0 (ex w).u1 := by
  have a := clearing_ok
  cases e : clearing with
  | error => rw [e] at a; cases a
  | ok r => exact ⟨r.1.1, r.1.2.1, r.1.2.2, r.2, rfl, KeyedTrie.clearing_sound e (by decide)⟩
end Cell.Built
#print axioms Cell.Built.clearing_built
