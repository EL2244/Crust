import BuiltCircuits.Signature
import BuiltCircuits.Data.Cell48
import BuiltCircuits.Data.Cell57
/-! The kernel runs the checker of the cell on the prototype's two cell circuits in the standard mode, with note trees of depth 48 and 57. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Recursion KernelRun
/-- The test network, the kind, the signature scheme's id, the depth, the circuit's id and the 15 words of the commitments' map. -/
def cellPar (p : List Nat) : Cell.Par := ⟨"test", p.getD 0 0, p.getD 1 0, p.getD 2 0, p.getD 3 0, fun i => .ofNat 64 ((p.drop 4).getD i 0)⟩
/-- The two copies of the signature check have the keys that follow the three sizes in order. -/
def cell (one first blocks : Nat) (order : List Nat) (rows : Glue) (fresh : Array Nat) (place : RowChecker.Row → Nat) (rest : List RowChecker.Row) : Circuit :=
  ⟨⟨one, first, blocks, rows, fresh, place, fun _ => (0, 0, 0), 0, 0, 0⟩, [(order.drop 3).take 11, order.drop 14], signature rest⟩
noncomputable def cell48 := cell Cell48.one Cell48.first Cell48.blocks Cell48.order Cell48.rows Cell48.fresh Cell48.place
noncomputable def cell57 := cell Cell57.one Cell57.first Cell57.blocks Cell57.order Cell57.rows Cell57.fresh Cell57.place

noncomputable def cellRun (a : Circuit) (P : Cell.Par) := (@Cell.cellG a.ctx P (@Cell.HB.mk a.ctx Cell.hi_sound) a.Γ).run ⟨0, a.i.zb + 1, a.i.zb, #[]⟩
abstract_steps cellRun over req nw Cell.nc km Cell.kd free Cell.gadG at Circuit.ctx Circuit.Γ
private theorem back {σ} {a b : σ} (e : a = b) {p : ∀ s, a = s → Prop} (h : p b e) : p a rfl := by subst e; exact h
def Passes (a : Circuit) (P : Cell.Par) : Prop := (cellRun.over.SealedCell.Check.Built.cellRun _ steps a a.copy P).toBool = true
theorem cell48_ok : ∀ rest, Passes (cell48 rest) (cellPar Cell48.params) := forall_of_worst (by unfold Passes; decide +kernel)
theorem cell57_ok : ∀ rest, Passes (cell57 rest) (cellPar Cell57.params) := forall_of_worst (by unfold Passes; decide +kernel)
/-- cell_hash_sound with no check left. Whatever the further rows of the signature check, the run of cellG succeeds, the values that it reads from an assignment that meets the circuit
meet the cell relation, and both actions make the verifier's hash calls. -/
theorem cell_built {p c} (m : (p, c) ∈ [(Cell48.params, cell48), (Cell57.params, cell57)]) (rest) :
    ∃ r, cellRun.over.SealedCell.Check.Built.cellRun _ rfl (c rest) (c rest).copy (cellPar p) = .ok r ∧ ∀ w, (c rest).Valid w →
    Cell.Accept (cellPar p) (fun ak m σ => (signature rest).Sat Cell.Full ak m σ ∧ PreimageSigRows.HashHalf (cellPar p) ak m σ indexBits) (fun j => w ((c rest).i.o + j)) (r.1.1.1.v w) (r.1.1.2 w) := by
  have a : Passes (c rest) (cellPar p) ∧ (c rest).Γ = signature rest := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨cell48_ok rest, rfl⟩, ⟨cell57_ok rest, rfl⟩]
  obtain ⟨a, b⟩ := a; unfold Passes at a
  replace a := back steps (p := fun s e => (cellRun.over.SealedCell.Check.Built.cellRun s e (c rest) (c rest).copy (cellPar p)).toBool = true) a
  generalize cellRun.over.SealedCell.Check.Built.cellRun _ rfl (c rest) (c rest).copy (cellPar p) = r at a ⊢
  cases r with
  | error => cases a
  | ok r => exact ⟨r, rfl, fun w v => Cell.Accept.mono (q := r.1.2 w v.v) fun _ _ _ h => have h := b ▸ h; ⟨h, signature_hash rfl h⟩⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.cell_built
