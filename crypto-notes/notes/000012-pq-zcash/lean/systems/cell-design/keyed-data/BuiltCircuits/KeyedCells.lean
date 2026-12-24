import CellSpec.CellSoundness
import KernelRun.Copies
import BuiltCircuits.Data.KeyedCell30
import BuiltCircuits.Data.KeyedCell36
/-! The kernel runs the checker of the cell on the prototype's two cell circuits in the keyed-data mode, with ternary note trees of depth 30 and 36. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace Cell.Built
open TowerField RowChecker Leaf Recursion KernelRun
/-- The test network, the kind, the signature scheme's id, the depth and the circuit's id. -/
def par (p : List Nat) : Cell.Par := ⟨"test", p.getD 0 0, p.getD 1 0, p.getD 2 0, p.getD 3 0, fun _ => 0⟩
/-- The order holds the three sizes of the signature check and the keys of its two copies. The rows of the check are a variable. -/
def cell (one first blocks : Nat) (order : List Nat) (rows : Glue) (fresh : Array Nat) (place : RowChecker.Row → Nat) (check : List RowChecker.Row) : Circuit :=
  ⟨⟨one, first, blocks, rows, fresh, place, fun _ => (0, 0, 0), 0, 0, 0⟩, [(order.drop 3).take 11, order.drop 14], ⟨order.getD 0 0, order.getD 1 0, order.getD 2 0, check⟩⟩
noncomputable def cell30 := cell KeyedCell30.one KeyedCell30.first KeyedCell30.blocks KeyedCell30.order KeyedCell30.rows KeyedCell30.fresh KeyedCell30.place
noncomputable def cell36 := cell KeyedCell36.one KeyedCell36.first KeyedCell36.blocks KeyedCell36.order KeyedCell36.rows KeyedCell36.fresh KeyedCell36.place
theorem steps : (@req, @nw, @Cell.nc, km, ()) = (@reqN _ _ same fast, fun X => vr <$> @column X, @column, kmI, ()) := by rw [← req_eq, ← nw_eq, ← nc_eq, kmI_eq]
noncomputable def cellRun (a : Circuit) (P : Cell.Par) := (@Cell.cellG a.ctx P (@Cell.HB.mk a.ctx Cell.hi_sound) a.Γ).run ⟨0, a.i.zb + 1, a.i.zb, #[]⟩
abstract_steps cellRun over req nw Cell.nc km free Cell.gadG at Circuit.ctx Circuit.Γ
private theorem back {σ} {a b : σ} (e : a = b) {p : ∀ s, a = s → Prop} (h : p b e) : p a rfl := by subst e; exact h
def Passes (a : Circuit) (P : Cell.Par) : Prop := (cellRun.over.Cell.Built.cellRun _ steps a a.copy P).toBool = true
theorem cell30_ok : ∀ check, Passes (cell30 check) (par KeyedCell30.params) := forall_of_worst (by unfold Passes; decide +kernel)
theorem cell36_ok : ∀ check, Passes (cell36 check) (par KeyedCell36.params) := forall_of_worst (by unfold Passes; decide +kernel)
/-- cell_sound with no check left. Whatever the rows of the signature check, the run of cellG succeeds, and the values that it reads from an assignment that meets the circuit meet the cell relation. -/
theorem cell_built {p c} (m : (p, c) ∈ [(KeyedCell30.params, cell30), (KeyedCell36.params, cell36)]) (check) :
    ∃ r, cellRun.over.Cell.Built.cellRun _ rfl (c check) (c check).copy (par p) = .ok r ∧ ∀ w, (c check).Valid w →
    Cell.Accept (par p) ((c check).Γ.Sat Cell.Full) (fun j => w ((c check).i.o + j)) (r.1.1.1.v w) (r.1.1.2 w) := by
  have a : Passes (c check) (par p) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [cell30_ok check, cell36_ok check]
  unfold Passes at a
  replace a := back steps (p := fun s e => (cellRun.over.Cell.Built.cellRun s e (c check) (c check).copy (par p)).toBool = true) a
  generalize cellRun.over.Cell.Built.cellRun _ rfl (c check) (c check).copy (par p) = r at a ⊢
  cases r with
  | error => cases a
  | ok r => exact ⟨r, rfl, fun w v => r.1.2 w v.v⟩
end Cell.Built
#print axioms Cell.Built.cell_built
