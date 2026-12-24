import BlockCiphers.SchemeSecurity.Background.Circuits.ComposingPlainCircuits
import ThreeXors.Background.Translation.FullLists

/-! Bits in `Fin 2` are translated to Booleans and back. A circuit with S arbitrary binary gates is simulated by a
circuit of NAND gates and constants of size at most 5S+2 (`hasWB`). -/

namespace SizeBridge
open Classical SizeModel SizeModel.Code SizeModel.KeyShrink

def tb (v : Fin 2) : Bool := decide (v = 1)
def fb (v : Bool) : Fin 2 := if v then 1 else 0
@[simp] theorem tb_fb (v : Bool) : tb (fb v) = v := by cases v <;> rfl
@[simp] theorem fb_tb (v : Fin 2) : fb (tb v) = v := by revert v; decide
def up {I : Type} (x : Bits I) : ThreeXors.Bits I := fun i => fb (x i)
def dn {I : Type} (x : ThreeXors.Bits I) : Bits I := fun i => tb (x i)
@[simp] theorem dn_up {I : Type} (x : Bits I) : dn (up x) = x := funext fun _ => tb_fb _
@[simp] theorem up_dn {I : Type} (x : ThreeXors.Bits I) : up (dn x) = x := funext fun _ => fb_tb _

def lift {ι : Type} {s : Nat} : ThreeXors.Wire ι s → ThreeXors.Wire ι (s + 1)
  | .inl i => .inl i | .inr (.inl c) => .inr (.inl c) | .inr (.inr j) => .inr (.inr j.castSucc)
theorem lift_val {ι : Type} {s : Nat} (w : ThreeXors.Wire ι s) (x g v) :
    (lift w).val x (ThreeXors.snoc g v) = w.val x g := by
  rcases w with i | c | j <;> simp [lift, ThreeXors.Wire.val, ThreeXors.snoc]
theorem last_val {ι : Type} {s : Nat} (x : ThreeXors.Bits ι) (g : ThreeXors.Bits (Fin s)) (v) :
    ThreeXors.Wire.val (s := s + 1) x (ThreeXors.snoc g v) (.inr (.inr (Fin.last s))) = v := by
  simp [ThreeXors.Wire.val, ThreeXors.snoc]

/-- Each gate costs five NAND gates. -/
theorem toWB {ι : Type} {s : Nat} (C : ThreeXors.Circuit ι s) :
    PComp (5 * s + 2) fun x (w : ThreeXors.Wire ι s) => tb (w.val (up x) (C.gates (up x))) := by
  induction C with
  | nil =>
    have := pseq (Comp.plain (Comp.consts (I := ι) (fun c : Fin 2 => tb c)))
      (pwire 0 fun w : ThreeXors.Wire ι 0 => match w with
        | .inl i => .inl i | .inr (.inl c) => .inr c | .inr (.inr j) => j.elim0)
    refine pmono this (by omega) fun x => funext fun w => ?_
    rcases w with i | c | j
    · exact (tb_fb _).symm
    · rfl
    · exact j.elim0
  | @gate s C op a b ih =>
    let sel : Fin 2 → ThreeXors.Wire ι s ⊕ Unit := fun v =>
      if op v 0 = op v 1 then .inl (.inr (.inl (op v 0))) else if op v 1 = 1 then .inl b else .inr ()
    have g := Comp.plain ((Comp.nand b b).seq (Comp.mux (Sum.inl a) (sel 1) (sel 0)))
    let rw' : ThreeXors.Wire ι (s + 1) → ThreeXors.Wire ι s ⊕ Unit := fun w => match w with
        | .inl i => .inl (.inl i) | .inr (.inl c) => .inl (.inr (.inl c))
        | .inr (.inr j) => if e : j.1 < s then .inl (.inr (.inr ⟨j.1, e⟩)) else .inr ()
    have h := Comp.plain ((pcomp_iff.1 ih).comp (((pcomp_iff.1 (pwire 0 id)).pair (pcomp_iff.1 g)).post rw'))
    refine pmono h (by omega) fun x => funext fun w => ?_
    rcases w with i | c | j
    · rfl
    · rfl
    · simp only [rw', ThreeXors.Circuit.gates, ThreeXors.Wire.val, ThreeXors.snoc]
      by_cases e : j.1 < s
      · simp only [e, dite_true]; rfl
      · simp only [e, dite_false, Sum.elim_inr, Sum.elim_inl]
        have k : ∀ v, Sum.elim (fun w : ThreeXors.Wire ι s => tb (w.val (up x) (C.gates (up x))))
            (fun _ : Unit => !(tb (b.val (up x) (C.gates (up x))) && tb (b.val (up x) (C.gates (up x))))) (sel v)
            = tb (op v (b.val (up x) (C.gates (up x)))) := fun v => by
          simp only [sel]
          generalize hp : op v = p
          have : ∀ (u w y : Fin 2), (if u = w then tb u else if w = 1 then tb y else !(tb y && tb y))
            = tb (if y = 0 then u else w) := by decide
          have q := this (p 0) (p 1) (b.val (up x) (C.gates (up x)))
          have r : ∀ y : Fin 2, (if y = 0 then p 0 else p 1) = p y := by
            intro y; split
            · next h => rw [h]
            · next h => congr 1; revert y; decide
          rw [r] at q; rw [← q]; split
          · rfl
          · split <;> rfl
        show (if tb (a.val (up x) (C.gates (up x))) = true then _ else _) = tb (op (a.val (up x) (C.gates (up x))) (b.val (up x) (C.gates (up x))))
        refine (ite_congr rfl (fun _ => k 1) fun _ => k 0).trans ?_
        generalize a.val (up x) (C.gates (up x)) = u
        have : u = 0 ∨ u = 1 := by revert u; decide
        rcases this with rfl | rfl <;> rfl

theorem hasWB {ι κ : Type} {f : ThreeXors.Bits ι → ThreeXors.Bits κ} {S : Nat} (h : ThreeXors.HasCircuit f S) :
    PComp (5 * S + 2) fun x => dn (f (up x)) := by
  obtain ⟨s, hs, C, out, h⟩ := h
  exact pmono (Comp.plain ((pcomp_iff.1 (toWB C)).post out)) (by omega) fun x => funext fun k => congrArg tb (h _ k).symm

end SizeBridge
