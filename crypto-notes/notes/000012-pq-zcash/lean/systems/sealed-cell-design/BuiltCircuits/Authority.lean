import BuiltCircuits.Parameters
import BuiltCircuits.Signature
import BuiltCircuits.Data.Au0
import BuiltCircuits.Data.A4
import BuiltCircuits.Data.A8
import BuiltCircuits.Data.A16
/-! The kernel runs the checkers for Au0 and for the flat authority proofs on 4, 8 and 16 signatures, on the prototype's circuits. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace SealedCell.Check.Built
open TowerField RowChecker Leaf Cell ClearedLeafRows Recursion KernelRun
/-- The copies of the signature check have the keys, of 11 numbers each, that follow the three sizes in order. -/
def around (i : Input) (order : List Nat) (rest : List RowChecker.Row) : Circuit := ⟨i, (List.range (order.length / 11)).map fun k => (order.drop (3 + 11 * k)).take 11, signature rest⟩
noncomputable def au0 := around (input Au0.one Au0.blocks Au0.params Au0.marks Au0.rows Au0.fresh Au0.place) Au0.order
noncomputable def a4 := around (input A4.one A4.blocks A4.params A4.marks A4.rows A4.fresh A4.place) A4.order
noncomputable def a8 := around (input A8.one A8.blocks A8.params A8.marks A8.rows A8.fresh A8.place) A8.order
noncomputable def a16 := around (input A16.one A16.blocks A16.params A16.marks A16.rows A16.fresh A16.place) A16.order

/-- the bodies of checkAu0 and checkFlat -/
noncomputable def au0Run (a : Circuit) (p : List Nat) := let X := a.ctx; let P := par p; let Γ := a.Γ; let _ : HX (entry p).wide := ⟨fun z h => .narrow (hi_sound z h)⟩
  (frameG P (entry p) a.i.marks a.i.parts a.i.head (α := Wv → Dg × List (Sg × Ok) × Ok) (R := fun _ r w => r.1.e w = Z ∨ SgRun (E P Γ) (r.2 w).1 (r.2 w).2.1 .empty (r.2 w).2.2 ∧ (r.2 w).2.1.length = 4 ∧
    r.1.e w = SealedCell.ev (E P Γ) (au0Out (E P Γ) (r.2 w).1 (r.2 w).2.2)) fun _ => au0G P Γ fun k => (a.i.marks (2 * k)).2.1).run ⟨0, a.i.start, a.i.zb, #[]⟩
noncomputable def flatRun (a : Circuit) (p : List Nat) := let X := a.ctx; let P := par p; let Γ := a.Γ; let _ : HX (entry p).wide := ⟨fun z h => .narrow (hi_sound z h)⟩
  (frameG P (entry p) a.i.marks a.i.parts a.i.head (α := Wv → Flat.Wit) (R := fun _ o w => FlatOut P (Γ.Sat Full) (p.getD 1 0) 4 (o.1.e w) (o.2 w))
    fun _ => flatG P Γ (apSig Γ) true (p.getD 1 0) 4 a.i.marks).run ⟨0, a.i.start, a.i.zb, #[]⟩
abstract_steps au0Run over req nw nc km kd free gadG at Circuit.ctx Circuit.Γ
abstract_steps flatRun over req nw nc km kd free gadG at Circuit.ctx Circuit.Γ
theorem au0_ok : ∀ rest, (au0Run.over.SealedCell.Check.Built.au0Run _ steps (au0 rest) (au0 rest).copy Au0.params).toBool = true := forall_of_worst (by decide +kernel)
def FlatPasses (a : Circuit) (p : List Nat) : Prop := (flatRun.over.SealedCell.Check.Built.flatRun _ steps a a.copy p).toBool = true
theorem a4_ok : ∀ rest, FlatPasses (a4 rest) A4.params := forall_of_worst (by unfold FlatPasses; decide +kernel)
theorem a8_ok : ∀ rest, FlatPasses (a8 rest) A8.params := forall_of_worst (by unfold FlatPasses; decide +kernel)
theorem a16_ok : ∀ rest, FlatPasses (a16 rest) A16.params := forall_of_worst (by unfold FlatPasses; decide +kernel)

private theorem back {σ} {a b : σ} (e : a = b) {p : ∀ s, a = s → Prop} (h : p b e) : p a rfl := by subst e; exact h
/-- au0_sound with no check left, whatever the further rows of the signature check, for the values that the run reads from the assignment -/
theorem au0_built (rest) : let P := par Au0.params; let Γ := signature rest
    ∃ r, au0Run.over.SealedCell.Check.Built.au0Run _ rfl (au0 rest) (au0 rest).copy Au0.params = .ok r ∧ ∀ w, (au0 rest).Valid w → let f := r.1.1.1; let x := r.1.1.2
      FrameOk P (entry Au0.params) (pub (au0 rest).i w) (f.e w) ∧
      ((f.e w).out = Z ∨ SgRun (E P Γ) (x w).1 (x w).2.1 .empty (x w).2.2 ∧ (x w).2.1.length = 4 ∧ (f.e w).out = SealedCell.ev (E P Γ) (au0Out (E P Γ) (x w).1 (x w).2.2)) ∧
      ∀ Q V, (∀ g ∈ (x w).2.1, g.1.Kept (E P Γ) V (x w).1) → All Q (au0Q (E P Γ) (x w).1 (x w).2.1 (x w).2.2) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjA (real P V) Q (f.e w).root := by
  have a := au0_ok rest
  replace a := back steps (p := fun s e => (au0Run.over.SealedCell.Check.Built.au0Run s e (au0 rest) (au0 rest).copy Au0.params).toBool = true) a
  generalize au0Run.over.SealedCell.Check.Built.au0Run _ rfl (au0 rest) (au0 rest).copy Au0.params = r at a ⊢
  cases r with
  | error => cases a
  | ok r =>
    refine ⟨r, rfl, fun w v => ?_⟩
    obtain ⟨a, b⟩ := r.1.2 w v.v
    refine ⟨a, b, fun Q V v p q => a.root.elim (fun z => ?_) fun z => .td ⟨_, _, q, z.2⟩⟩
    rcases b with b | ⟨b, _, c⟩
    · rw [show (r.1.1.1.e w).root = Z from z.trans b]; exact .null
    · rw [show (r.1.1.1.e w).root = SealedCell.ev (E (par Au0.params) (signature rest)) (au0Out (E (par Au0.params) (signature rest)) (r.1.1.2 w).1 (r.1.1.2 w).2.2) from z.trans c]; exact .au0_kept (E := E (par Au0.params) (signature rest)) b v p
/-- flat_sound with no check left, for n = 4, 8 and 16 signatures -/
theorem flat_built {n p c} (m : (n, p, c) ∈ [(4, A4.params, a4), (8, A8.params, a8), (16, A16.params, a16)]) (rest) :
    ∃ r, flatRun.over.SealedCell.Check.Built.flatRun _ rfl (c rest) (c rest).copy p = .ok r ∧ ∀ w, (c rest).Valid w → let f := r.1.1.1; let x := r.1.1.2
      FrameOk (par p) (entry p) (pub (c rest).i w) (f.e w) ∧ FlatOut (par p) ((signature rest).Sat Full) n 4 (f.e w).out (x w) := by
  have a : FlatPasses (c rest) p ∧ signature rest = (c rest).Γ ∧ n = p.getD 1 0 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [⟨a4_ok rest, rfl, rfl⟩, ⟨a8_ok rest, rfl, rfl⟩, ⟨a16_ok rest, rfl, rfl⟩]
  obtain ⟨a, b, rfl⟩ := a; rw [b]
  replace a := back steps (p := fun s e => (flatRun.over.SealedCell.Check.Built.flatRun s e (c rest) (c rest).copy p).toBool = true) a
  generalize flatRun.over.SealedCell.Check.Built.flatRun _ rfl (c rest) (c rest).copy p = r at a ⊢
  cases r with
  | error => cases a
  | ok r => exact ⟨r, rfl, fun w v => r.1.2 w v.v⟩
end SealedCell.Check.Built
#print axioms SealedCell.Check.Built.au0_built
#print axioms SealedCell.Check.Built.flat_built
