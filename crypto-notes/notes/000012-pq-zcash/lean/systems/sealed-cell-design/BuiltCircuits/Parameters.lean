import CircuitCheck.Soundness
import KernelRun.Copies
import SealedCellSteps.KernelBlake3
/-! The parameters of a step without children, at their places in an exported file, as Run.lean reads them, and the steps that the kernel runs in other forms. -/
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
/-- The test network, kind 0, the signature scheme's id, the depth, the circuit's id and the 15 words of the commitments' map. -/
def par (p : List Nat) : Cell.Par := ⟨"test", 0, p.getD 10 0, p.getD 11 0, p.getD 3 0, fun i => .ofNat 64 (((p.drop 14).take 15).getD i 0)⟩
/-- The row of the registry: id, ranks, no child, copies, narrow, pads, trapdoor, and the format and words of the fixed accumulator. -/
def entry (p : List Nat) : Entry := let n := p.getD 29 0; let f := fun i => p.getD (30 + n + i) 0
  ⟨p.getD 3 0, p.getD 4 0, p.getD 5 0, [], p.getD 6 0, false, p.getD 8 0 == 1, p.getD 7 0 == 1, if f 0 = 0 then none else some ⟨f 0, f 1, f 2, f 3⟩, ((p.drop 30).take n).map (.ofNat 64)⟩
/-- The constant's column, the blocks and the rows, with the checker's advice. -/
def input (one blocks : Nat) (p marks : List Nat) (rows : Glue) (fresh : Array Nat) (place : RowChecker.Row → Nat) : Input := let e := entry p; let words := 10 + e.acc
  ⟨one, p.getD 12 0, blocks, rows, fresh, place, fun k => (marks.getD (3 * k) 0, marks.getD (3 * k + 1) 0, marks.getD (3 * k + 2) 0), p.getD 13 0,
    marks.length / 3 - 1 - 2 * (if e.copies > 1 then e.copies else 0), marks.getD (marks.length - 2) 0 - ((words + 7) / 8 + (words - 1) / 128)⟩
noncomputable def kdI (P : Cell.Par) (d : String) : Dg := Fast.force (Fast.kd P.net d) Fast.up
theorem kdI_eq : kdI = Cell.kd := by funext P d; simp only [kdI, Fast.force_eq, Fast.kd, Fast.up_pk, Fast.lo_eq]; unfold Cell.kd; rfl
theorem steps : (@req, @nw, @Cell.nc, km, Cell.kd, ()) = (@reqN _ _ same fast, fun X => vr <$> @column X, @column, kmI, kdI, ()) := by rw [← req_eq, ← nw_eq, ← nc_eq, kmI_eq, kdI_eq]
end SealedCell.Check.Built
