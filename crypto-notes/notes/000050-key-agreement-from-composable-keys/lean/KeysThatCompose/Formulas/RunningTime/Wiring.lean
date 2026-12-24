import KeysThatCompose.Formulas.RunningTime.Positions
import KeysThatCompose.Formulas.Wiring

/-! # The rules of a step and their gates are found in polynomial time -/

noncomputable section
namespace KeysThatCompose.Logic
open Complexity Formula

instance {G : Type} [Coded G] : Coded (Gate G) :=
  .comap (fun g => (g.premise, g.conclusion, g.left, g.right, g.scale)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

variable {α : Type} {e : α → Tree} {G : α → Type} [∀ a, Coded (G a)] {A B : ∀ a, Formula (G a)} {π σ o : α → Position}
  {scale : α → Option Position} {r : α → ℕ} {s : α → Shape}

/-! ## Gates -/

namespace Gate
variable {g : ∀ a, Gate (G a)}

@[ptime] theorem ptime_mk (hA : PTime e A) (hB : PTime e B) (hπ : PTime e π) (hσ : PTime e σ) (hscale : PTime e scale) :
    PTime e fun a => Gate.mk (A a) (B a) (π a) (σ a) (scale a) :=
  hA.pair (hB.pair (hπ.pair (hσ.pair hscale)))

@[ptime] theorem ptime_premise (h : PTime e g) : PTime e fun a => (g a).premise := PTree.fst h

@[ptime] theorem ptime_conclusion (h : PTime e g) : PTime e fun a => (g a).conclusion := (PTree.snd h).fst

@[ptime] theorem ptime_left (h : PTime e g) : PTime e fun a => (g a).left := (PTree.snd h).snd.fst

@[ptime] theorem ptime_right (h : PTime e g) : PTime e fun a => (g a).right := (PTree.snd h).snd.snd.fst

@[ptime] theorem ptime_scale (h : PTime e g) : PTime e fun a => (g a).scale := (PTree.snd h).snd.snd.snd

end Gate

/-! ## Wirings -/

namespace Wiring

@[ptime] theorem ptime_both {w w' : ∀ a, Wiring (G a)} (h : PTime (ext e fun _ => Position) fun p => w p.1 p.2)
    (h' : PTime (ext e fun _ => Position) fun p => w' p.1 p.2) (ho : PTime e o) :
    PTime e fun a => both (w a) (w' a) (o a) := by
  simp only [both, Bool.cond_eq_ite]
  ptime

@[ptime] theorem ptime_descend {stop : α → Position → Prop} {w : ∀ a, Position → Wiring (G a)}
    (hstop : PDec (ext e fun _ => Position) fun p => stop p.1 p.2)
    (h : PTime (ext e fun _ => Position × Position) fun p => w p.1 p.2.1 p.2.2) (ho : PTime e o) :
    PTime e fun a => descend (stop a) (w a) (o a) := by
  have := ptime_firstStop hstop ho
  unfold descend
  ptime

variable [∀ a, Group (G a)] (hG : PGroup e G) (hA : PTime e A)
include hG hA

@[ptime] theorem ptime_copy (hσ : PTime e σ) (hscale : PTime e scale) (ho : PTime e o) :
    PTime e fun a => copy (A a) (σ a) (scale a) (o a) := by
  unfold copy
  ptime

@[ptime] theorem ptime_add (hπ : PTime e π) (hσ : PTime e σ) (ho : PTime e o) :
    PTime e fun a => add (A a) (π a) (σ a) (o a) := by
  unfold add
  ptime

@[ptime] theorem ptime_partner (hB : PTime e B) (hπ : PTime e π) : PTime e fun a => partner (A a) (B a) (π a) := by
  unfold partner
  ptime

@[ptime] theorem ptime_distribute (hπ : PTime e π) (hB : PTime e B) (ho : PTime e o) :
    PTime e fun a => distribute (A a) (π a) (B a) (o a) := by
  unfold distribute
  ptime

end Wiring

/-! ## Finding the rules -/

variable [∀ a, Group (G a)] (hG : PGroup e G) (hA : PTime e A) (hB : PTime e B)
include hG hA hB

@[ptime] theorem Shape.ptime_wiring (hπ : PTime e π) (hs : PTime e s) (ho : PTime e o) :
    PTime e fun a => (s a).wiring (A a) (π a) (B a) (o a) :=
  .constCases (f := fun (s : Shape) a => s.wiring (A a) (π a) (B a) (o a))
    (fun s => by cases s <;> simp only [Shape.wiring] <;> ptime) hs

@[ptime] theorem ptime_gateAt (hπ : PTime e π) : PTime e fun a => gateAt (A a) (B a) (π a) := by
  unfold gateAt
  ptime

variable (hr : PTime e r)
include hr

@[ptime] theorem Shape.pdec_matches {C₁ C₂ C₃ : ∀ a, Formula (G a)} (h₁ : PTime e C₁) (h₂ : PTime e C₂)
    (h₃ : PTime e C₃) (hs : PTime e s) : PDec e fun a => (s a).Matches (r a) (A a) (B a) (C₁ a) (C₂ a) (C₃ a) := by
  have each (s : Shape) : PDec e fun a => s.Matches (r a) (A a) (B a) (C₁ a) (C₂ a) (C₃ a) := by
    cases s <;> simp only [Matches] <;> ptime
  exact PTime.constCases each hs

@[ptime] theorem ptime_recognize : PTime e fun a => recognize (r a) (A a) (B a) := by
  have : PTime e fun a => pieces (A a) (B a) := by
    unfold pieces
    ptime
  have : PDec (ext e fun _ => Shape) fun p => p.2.Fits (r p.1) (A p.1) (B p.1) := by
    unfold Shape.Fits
    ptime
  unfold recognize
  ptime

@[ptime] theorem pdec_isPlace (hπ : PTime e π) : PDec e fun a => IsPlace (r a) (A a) (B a) (π a) := by
  unfold IsPlace
  ptime

@[ptime] theorem ptime_wiring (ho : PTime e o) : PTime e fun a => wiring (r a) (A a) (B a) (o a) := by
  unfold wiring
  ptime

@[ptime] theorem pdec_isPremise (hσ : PTime e σ) : PDec e fun a => IsPremise (r a) (A a) (B a) (σ a) := by
  have := ptime_firstStop (stop := fun a => IsPlace (r a) (A a) (B a)) (by ptime) hσ
  unfold IsPremise
  ptime

end KeysThatCompose.Logic
