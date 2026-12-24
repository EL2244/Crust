import BuiltCircuits.Signature
import BuiltCircuits.Data.Clearing
/-! The kernel runs the checker of the cell design's clearing step on the rows that it reads, those of the first slot of the prototype's merge with clearing. -/
set_option maxRecDepth 100000
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf ClearedLeafRows KernelRun
/-- scale, quick on the powers of y -/
def scaleI (a : T) (l : Lc) : Lc := if a = RowChecker.one then l else l.map fun e => let b := e.2; let p3 := kmI a.c1 b.c2 ^^^ kmI a.c2 b.c1; let p4 := kmI a.c2 b.c2
  (e.1, ⟨kmI a.c0 b.c0 ^^^ p3, kmI a.c0 b.c1 ^^^ kmI a.c1 b.c0 ^^^ p3 ^^^ p4, kmI a.c0 b.c2 ^^^ kmI a.c1 b.c1 ^^^ kmI a.c2 b.c0 ^^^ p4⟩)
theorem scaleI_eq : scaleI = scale := by funext a l; simp only [scaleI, scale, fmul, kmI_eq, Leaf.km_eq]
abstract_steps checkX over req nw km Cell.kd normR scale
theorem clearing_steps : (@req, @nw, km, Cell.kd, normR, scale, ()) = (@reqN _ _ same fast, fun X => vr <$> @column X, kmI, kdI, normRI, scaleI, ()) := by
  rw [← req_eq, ← nw_eq, kmI_eq, kdI_eq, normRI_eq, scaleI_eq]
theorem clearing_ok : (checkX testNet Clearing.one Clearing.first Clearing.blocks (tableK Clearing.rows) Clearing.fresh Clearing.place 5 384).toBool = true := by
  rw [checkX.over_eq _ clearing_steps, tableK_eq]; decide +kernel
/-- clearing_sound with no check left, for five shard digits -/
theorem clearing_built : ∃ d out ex s, checkX testNet Clearing.one Clearing.first Clearing.blocks (tableK Clearing.rows) Clearing.fresh Clearing.place 5 384 = .ok ((d, out, ex), s) ∧
    ∀ w, ValidW Clearing.one Clearing.first Clearing.blocks Clearing.rows w → ClearingLeaf testNet 5 (d.e w) (out.e w) (ex w).nf0 (ex w).rt0 (ex w).nf1 (ex w).rt1 (ex w).u0 (ex w).u1 := by
  have a := clearing_ok
  cases e : checkX testNet Clearing.one Clearing.first Clearing.blocks (tableK Clearing.rows) Clearing.fresh Clearing.place 5 384 with
  | error => rw [e] at a; cases a
  | ok r => exact ⟨r.1.1, r.1.2.1, r.1.2.2, r.2, rfl, clearing_sound e (by decide)⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.clearing_built
