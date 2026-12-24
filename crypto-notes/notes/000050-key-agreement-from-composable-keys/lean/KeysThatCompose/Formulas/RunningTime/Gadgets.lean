import KeysThatCompose.Derivations.EfficientCases
import KeysThatCompose.Derivations.EfficientRules
import KeysThatCompose.Formulas.LiteralRules
import KeysThatCompose.Formulas.RunningTime.Positions

/-! # Moves and gadgets are chosen and run in polynomial time -/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Cryptography Derivations Formula

-- Points are deeply nested tables, so the terms for their codes are long.
set_option synthInstance.maxSize 1024

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {G X S : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)]
  [∀ a, Coded (S a)] {x : ∀ a, X a} {c : α → Prop} [∀ a, Decidable (c a)]

@[ptime] theorem ptime_among [∀ a, DecidableEq (S a)] {T : ∀ a, Finset (S a)} {s : ∀ a, S a} (hT : PTime e T)
    (hs : PTime e s) : PTime e fun a => among (T a) (s a) := by
  unfold among
  ptime

variable [∀ a, Fintype (S a)]

@[ptime] theorem ptime_point (hS : Listed e S) (hx : PTime e x) : PTime e fun a => point (S := S a) (x a) := by
  unfold point
  ptime

variable [∀ a, Group (G a)]

structure PMove (e : α → Tree) (m : ∀ a, Move (S a) (G a) (X a)) : Prop where
  run : PTime (ext e fun a => F2 → Points (S a) (X a)) fun p => (m p.1).run p.2
  result : PLiteral e fun a => (m a).result

structure PGadget (e : α → Tree) (g : ∀ a, Gadget (S a) (G a) (X a)) : Prop where
  first : PInference e fun a => (g a).first
  slot : PTime (ext e fun a => Literal (G a)) fun p => (g p.1).slot p.2
  label : PLiteral (ext e fun a => Literal (G a) × ℕ) fun p => (g p.1).label p.2.1 p.2.2
  next : PInference (ext e fun a => Literal (G a) × ℕ) fun p => (g p.1).next p.2.1 p.2.2

@[ptime] theorem PMove.ite {m m' : ∀ a, Move (S a) (G a) (X a)} (hc : PDec e c) (h : PMove e m) (h' : PMove e m') :
    PMove e fun a => if c a then m a else m' a where
  run := (PTime.ite hc.weaken h.run h'.run).congr fun _ => by split_ifs <;> rfl
  result := by simpa only [apply_ite Move.result] using h.result.ite hc h'.result

@[ptime] theorem PGadget.ite {g g' : ∀ a, Gadget (S a) (G a) (X a)} (hc : PDec e c) (h : PGadget e g)
    (h' : PGadget e g') : PGadget e fun a => if c a then g a else g' a where
  first := by simpa only [apply_ite Gadget.first] using h.first.ite hc h'.first
  slot := (PTime.ite hc.weaken h.slot h'.slot).congr fun _ => by split_ifs <;> rfl
  label := by simpa only [apply_ite Gadget.label, ite_apply] using h.label.ite hc.weaken h'.label
  next := by simpa only [apply_ite Gadget.next, ite_apply] using h.next.ite hc.weaken h'.next

@[ptime] theorem PGadget.after {g : ∀ a, Gadget (S a) (G a) (X a)} {M : ∀ a, Derivations.Literal (Triple (G a))}
    {I : ∀ a, Inference (Triple (G a)) (Triple (X a)) (Option (S a))} (hS : Listed e S) (h : PGadget e g)
    (hI : PInference e I) (hM : PLiteral e M) : PGadget e fun a => (g a).after (I a) (M a) := by
  obtain ⟨first, -, label, next⟩ := h
  constructor <;> dsimp only [Gadget.after] <;> ptime

variable [∀ a, Finite (G a)] {H : ∀ a, ℕ → Subgroup (G a)} {P Q R : ∀ a, Literal (G a)}
  {known : ∀ a, Finset (Literal (G a))} {A B : ∀ a, Formula (G a)} {l : ∀ a, List (Literal (G a))}
  (draw : PApprox (ext e fun _ => ℕ) fun p => uniformIn (H p.1 p.2))
include draw

@[ptime] theorem pliteral_meaning (hS : Listed e S) (hP : PTime e P) :
    PLiteral e fun a => meaning (S := S a) (H a) (P a) := by
  unfold meaning onBlocks
  ptime

variable [∀ a, MulAction (G a) (X a)] (hG : PGroup e G) (hX : PAction e G X)
include hX

/-! ## Moves -/

@[ptime] theorem PMove.shift {g : ∀ a, G a} {flip : F2} (hS : Listed e S) (hR : PTime e R) (hg : PTime e g) :
    PMove e fun a => Move.shift (S := S a) (X := X a) (H a) (R a) (g a) flip := by
  constructor <;> dsimp only [Move.shift] <;> ptime

variable (hx : PTime e x)
include hG hx

@[ptime] theorem PMove.spread [∀ a, DecidableEq (G a)] (hknown : PTime e known) (hP : PTime e P) (hl : PTime e l) :
    PMove e fun a => Move.spread (known a) (H a) (x a) (P a) (l a) := by
  have := Listed.coeFinset hknown
  have := PAction.pi (.const (Fin 3)) hX
  have : PTime e fun a => slotsOf (known a) (l a) := by
    unfold slotsOf
    ptime
  have : PTime (ext e fun a => Option (known a)) fun p => representative (known p.1) (P p.1) p.2 := by
    unfold representative
    ptime
  constructor <;> dsimp only [Move.spread, onBlocks] <;> ptime

@[ptime] theorem pmove_chooseMove [∀ a, DecidableEq (G a)] (hknown : PTime e known) (hP : PTime e P) (hB : PTime e B) :
    PMove e fun a => chooseMove (known a) (H a) (x a) (P a) (B a) := by
  have := Listed.coeFinset hknown
  unfold chooseMove Move.toward
  ptime

/-! ## Gadgets -/

theorem pinference_keep (hS : Listed e S) (hP : PTime e P) :
    PInference e fun a => Inference.keep (S := S a) (point (S := S a) (x a)) (meaning (S := S a) (H a) (P a)) := by
  have := Wreath.paction (S := fun a => Option (S a)) (by ptime) (PAction.pi (.const (Fin 3)) hX)
  have one : PTime e fun a => Wreath.diagonal (S := Option (S a)) (thrice (1 : G a)) := by ptime
  exact .single (by ptime) (by ptime) (by ptime) one.weaken

@[ptime] theorem PGadget.direct {I : ∀ a, Inference (Keys (S a) (G a)) (Points (S a) (X a)) (Option (S a))}
    {slot : ∀ a, Literal (G a) → Option (S a)} (hS : Listed e S) (hI : PInference e I)
    (hslot : PTime (ext e fun a => Literal (G a)) fun p => slot p.1 p.2) :
    PGadget e fun a => Gadget.direct (H a) (x a) (I a) (slot a) :=
  ⟨hI, hslot, pliteral_meaning (by ptime) (by ptime) (by ptime),
    pinference_keep (by ptime) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)⟩

@[ptime] theorem PGadget.throughPairs {I : ∀ a, Inference (Triple (G a)) (Triple (X a)) (Option (S a))} {i j : α → ℕ}
    {g h : ∀ a, G a} (hS : Listed e S) (hI : PInference e I) (hi : PTime e i) (hj : PTime e j) (hg : PTime e g)
    (hh : PTime e h) : PGadget e fun a => Gadget.throughPairs (H a) (x a) (I a) (i a) (j a) (g a) (h a) := by
  unfold Gadget.throughPairs
  ptime

@[ptime] theorem PGadget.combine [∀ a, DecidableEq (G a)] (hS : Listed e S) (hP : PTime e P) (hQ : PTime e Q)
    (hR : PTime e R) : PGadget e fun a => Gadget.combine (S := S a) (H a) (x a) (P a) (Q a) (R a) := by
  unfold Gadget.combine
  ptime [PInference.single]

@[ptime] theorem pgadget_chooseGadget [∀ a, DecidableEq (G a)] (hknown : PTime e known) (hA : PTime e A)
    (hB : PTime e B) : PGadget e fun a => chooseGadget (known a) (H a) (x a) (A a) (B a) := by
  have slots := Listed.coeFinset hknown
  have := pinference_keep draw hG hX hx slots (ptime_label hG hB)
  unfold chooseGadget Gadget.keep Gadget.split slotsOf
  ptime

end KeysThatCompose.Logic
