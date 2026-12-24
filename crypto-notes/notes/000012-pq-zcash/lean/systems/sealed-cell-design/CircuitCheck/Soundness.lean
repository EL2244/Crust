import CircuitCheck.Flat
import Recursion.Input
import SealedCellSteps.Monotone
/-! The checkers of the sealed-cell circuits, and what their acceptance implies for every assignment that meets the constraints.
The columns, the lookup, the marks and the block head are advice. -/
set_option linter.unusedVariables false
namespace SealedCell.Check
open TowerField RowChecker Leaf Cell ClearedLeafRows Recursion
variable (P : Cell.Par) (Γ : Gd) (e : Entry) (i : Input) (R : Array Row)
/-- a narrow circuit under a table row that says so -/
def narrow {α} (f : (∀ z, Full z → HiAt e.wide z) → Except String α) : Except String α :=
  if h : e.wide = false then f fun z a => h ▸ .narrow (hi_sound z a) else throw "wide"
theorem narrow_ok {α} {e f} {a : α} (h : narrow e f = .ok a) : ∃ p, f p = .ok a := by
  unfold narrow at h; split at h
  exacts [⟨_, h⟩, nomatch h]
abbrev E : Env := real P (Γ.Sat Full)
def pub (w : Wv) (j : Nat) : K := w (i.o + j)
def checkP := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩; let _ : HB := ⟨hi_sound⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → SealedCell.Stmt × PWit) (R := fun _ r w => r.1.e w = SealedCell.ev (E P Γ) (r.2 w).1.Q ∧ PRel (E P Γ) (r.2 w).1 (r.2 w).2 ∧ PMore (r.2 w).1 (r.2 w).2)
    fun _ => valueG P (Γ.Sat Full))
def checkAu0 := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → Dg × List (Sg × Ok) × Ok) (R := fun _ r w => r.1.e w = Z ∨ SgRun (E P Γ) (r.2 w).1 (r.2 w).2.1 .empty (r.2 w).2.2 ∧ (r.2 w).2.1.length = 4 ∧
    r.1.e w = SealedCell.ev (E P Γ) (au0Out (E P Γ) (r.2 w).1 (r.2 w).2.2)) fun _ => au0G P Γ fun k => (i.marks (2 * k)).2.1)
def checkAu := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → AWit) (R := fun k r w => AuRel (E P Γ) ((k 0).e w) (r.2 w) ∧ r.1.e w = SealedCell.ev (E P Γ) ((r.2 w).out (E P Γ))) fun k => auG P Γ (k 0))
def checkJ := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → JWit) (R := fun k r w => JRel (E P Γ) ((k 0).e w) ((k 1).e w) (r.2 w) ∧ r.1.e w = SealedCell.ev (E P Γ) ((r.2 w).out (E P Γ)))
    fun k => joinG P Γ (k 0) (k 1))
def checkArr := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Unit) (R := fun k r w => r.1.e w = (k 0).e w) fun k => pure ⟨(k 0, ()), fun _ _ => rfl⟩)
def checkTower (k : Kind) := let X := i.any R e.wide; let _ : HX e.wide := ⟨fun _ h => h⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → List Qy) (R := fun c r w => ∀ Q A, All Q (r.2 w) → Kids P (Γ.Sat Full) k e.kids (fun j => (c j).e w) Q A → Tw (E P Γ) Q A (r.1.e w))
    (towerG k e.kids i.marks))
def FlatOut (Vf : Dg → Dg → (Nat → K) → Prop) (r n : Nat) (out : Dg) (u : Flat.Wit) : Prop := 0 < r → r ≤ 2 ^ n → n ≤ 4 →
  Flat.Rel (real P Vf) r u ∧ out = SealedCell.ev (real P Vf) (u.out (real P Vf) r)
def checkFlat (own : Bool) (r n : Nat) := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → Flat.Wit) (R := fun _ o w => FlatOut P (Γ.Sat Full) r n (o.1.e w) (o.2 w))
    fun _ => flatG P Γ (apSig Γ) own r n i.marks)
def checkRegion (s : Shown) (r : Nat) := narrow e fun p => let X := i.narrow R; let _ : HX e.wide := ⟨p⟩
  i.run R (frameG P e i.marks i.parts i.head (α := Wv → Flat.Wit) (R := fun _ o w => FlatOut P (s.Tied P r) r 2 (o.1.e w) (o.2 w))
    fun _ => flatG P Γ (regionSig P s r) false r 2 i.marks)
variable {P Γ e i} {Q : Qy → Prop} {w : Wv}
theorem FrameOk.td {y f} (h : FrameOk P e y f) (q : Q (tdQ f.t0 f.t1)) : f.root = f.out ∨ e.trapdoor ∧ Td (E P Γ) Q := h.root.imp id fun z => ⟨z.1, _, _, q, z.2⟩
/-- P: the root is the fact of a cell that meets the relation, or the trapdoor is used. -/
theorem value_sound {f x s} (h : checkP P Γ e i (tableB i.g) = .ok ((f, x), s)) (hw : i.Valid w) :
    FrameOk P e (pub i w) (f.e w) ∧ PRel (E P Γ) (x w).1 (x w).2 ∧ PMore (x w).1 (x w).2 ∧ (f.e w).out = SealedCell.ev (E P Γ) (x w).1.Q ∧
    (All Q (PQ (E P Γ) (x w).1 (x w).2) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjP (E P Γ) Q (f.e w).root) := by
  obtain ⟨a, b, c, d⟩ := Input.run_ok (narrow_ok h).2 w hw.v
  exact ⟨a, c, d, b, fun p q => (a.td q).elim (fun z => .inl ⟨_, _, c, p, z.trans b⟩) fun z => .inr z.2⟩
/-! The signature check V in the next four conclusions is arbitrary, as long as it accepts those signatures on the assignment that meet the constraints.
Under the full check Γ.Sat an object says of signatures only that valid ones exist. -/
theorem au0_sound {f x s} (h : checkAu0 P Γ e i (tableB i.g) = .ok ((f, x), s)) (hw : i.Valid w) : FrameOk P e (pub i w) (f.e w) ∧
    ((f.e w).out = Z ∨ SgRun (E P Γ) (x w).1 (x w).2.1 .empty (x w).2.2 ∧ (x w).2.1.length = 4 ∧ (f.e w).out = SealedCell.ev (E P Γ) (au0Out (E P Γ) (x w).1 (x w).2.2)) ∧
    ∀ V, (∀ g ∈ (x w).2.1, g.1.Kept (E P Γ) V (x w).1) → All Q (au0Q (E P Γ) (x w).1 (x w).2.1 (x w).2.2) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjA (real P V) Q (f.e w).root := by
  obtain ⟨a, b⟩ := Input.run_ok (narrow_ok h).2 w hw.v
  refine ⟨a, b, fun V v p q => a.root.elim (fun z => ?_) fun z => .td ⟨_, _, q, z.2⟩⟩
  rcases b with b | ⟨b, _, c⟩
  exacts [(z.trans b) ▸ .null, (z.trans c) ▸ .au0_kept (E := E P Γ) b v p]
theorem au_sound {f x s} (h : checkAu P Γ e i (tableB i.g) = .ok ((f, x), s)) (hw : i.Valid w) : FrameOk P e (pub i w) (f.e w) ∧
    AuRel (E P Γ) ((f.e w).kid 0).root (x w) ∧ (f.e w).out = SealedCell.ev (E P Γ) ((x w).out (E P Γ)) ∧
    ∀ V, (x w).g.Kept (E P Γ) V (x w).msg → All Q ((x w).Q (E P Γ)) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjA (real P V) Q ((f.e w).kid 0).root → ObjA (real P V) Q (f.e w).root := by
  obtain ⟨a, b, c⟩ := Input.run_ok (narrow_ok h).2 w hw.v
  exact ⟨a, b, c, fun V v p q k => a.root.elim (fun z => (z.trans c) ▸ .au_kept (E := E P Γ) k b v p) fun z => .td ⟨_, _, q, z.2⟩⟩
theorem join_sound {f x s} (h : checkJ P Γ e i (tableB i.g) = .ok ((f, x), s)) (hw : i.Valid w) : FrameOk P e (pub i w) (f.e w) ∧
    ∀ V, All Q ((x w).Q (E P Γ)) → Q (tdQ (f.e w).t0 (f.e w).t1) → ObjA (real P V) Q ((f.e w).kid 0).root → ObjA (real P V) Q ((f.e w).kid 1).root → ObjA (real P V) Q (f.e w).root := by
  obtain ⟨a, b, c⟩ := Input.run_ok (narrow_ok h).2 w hw.v
  exact ⟨a, fun V p q k l => a.root.elim (fun z => (z.trans c) ▸ .j (E := real P V) k l b p) fun z => .td ⟨_, _, q, z.2⟩⟩
theorem arr_sound {f x s} (h : checkArr P e i (tableB i.g) = .ok ((f, x), s)) (hw : i.Valid w) : FrameOk P e (pub i w) (f.e w) ∧
    ∀ V, Q (tdQ (f.e w).t0 (f.e w).t1) → ObjA (real P V) Q ((f.e w).kid 0).root → ObjA (real P V) Q (f.e w).root := by
  obtain ⟨a, b⟩ := Input.run_ok (narrow_ok h).2 w hw.v
  exact ⟨a, fun V q k => a.root.elim (fun z => (z.trans b) ▸ k) fun z => .td ⟨_, _, q, z.2⟩⟩
/-- A tower step, narrow or wide. -/
theorem tower_sound {k f x s A} (h : checkTower P Γ e i (tableB i.g) k = .ok ((f, x), s)) (hw : i.ValidAny e.wide w) :
    FrameOk P e (pub i w) (f.e w) ∧ (All Q (x w) → Q (tdQ (f.e w).t0 (f.e w).t1) →
      Kids P (Γ.Sat Full) k e.kids (fun j => ((f.e w).kid j).root) Q A → Tw (E P Γ) Q A (f.e w).root) := by
  obtain ⟨a, b⟩ := Input.run_ok h w hw.v
  exact ⟨a, fun p q c => (a.td q).elim (fun z => z ▸ b Q A p c) fun z => .td z.2⟩
/-- A on the preimage-proof signature. -/
theorem flat_sound {own r n f x s} (h : checkFlat P Γ e i (tableB i.g) own r n = .ok ((f, x), s)) (hw : i.Valid w) :
    FrameOk P e (pub i w) (f.e w) ∧ FlatOut P (Γ.Sat Full) r n (f.e w).out (x w) := Input.run_ok (narrow_ok h).2 w hw.v
/-- A of the standard-parts design. The blocks from zb on are those after the region, and each check's words of the region are tied to its key digest and the message. -/
theorem region_sound {t r f x s} (h : checkRegion P Γ e i (tableB i.g) t r = .ok ((f, x), s)) (hw : i.Valid w) :
    FrameOk P e (pub i w) (f.e w) ∧ FlatOut P (t.Tied P r) r 2 (f.e w).out (x w) := Input.run_ok (narrow_ok h).2 w hw.v
end SealedCell.Check
#print axioms SealedCell.Check.value_sound
#print axioms SealedCell.Check.au0_sound
#print axioms SealedCell.Check.au_sound
#print axioms SealedCell.Check.join_sound
#print axioms SealedCell.Check.arr_sound
#print axioms SealedCell.Check.tower_sound
#print axioms SealedCell.Check.flat_sound
#print axioms SealedCell.Check.region_sound
