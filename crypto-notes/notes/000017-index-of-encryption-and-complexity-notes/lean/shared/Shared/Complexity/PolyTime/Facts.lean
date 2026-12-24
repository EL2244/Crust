import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Calculus.Table
import Shared.Complexity.PolyTime.Attr

/-! Calling polynomial-time functions inside the calculus, and the rules for case distinctions. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree}

section Call
variable {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] {g : ∀ x, Y x} {A : Set X} {x : α → X}

/-- A polynomial-time function applied to a computed argument. -/
theorem PolyTime.call (h : PolyTime g) (hx : PTime e x) : PTime e fun a => g (x a) := h.ptime.pull x hx
theorem PolyDecidable.call (h : PolyDecidable A) (hx : PTime e x) : PDec e fun a => x a ∈ A := h.pdec.pull x hx
theorem PolyTime.onVar (h : PolyTime g) (e : α → Tree) : PTime (ext e fun _ => X) fun p => g p.2 := h.call .var
theorem PolyDecidable.onVar (h : PolyDecidable A) (e : α → Tree) : PDec (ext e fun _ => X) fun p => p.2 ∈ A :=
  h.call .var
end Call

/-- The number `f a` is computed in binary. -/
def BTime (e : α → Tree) {R : α → Type} [∀ a, Coded (Binary (R a))] (f : ∀ a, R a) : Prop :=
  PTime e fun a => Binary.mk (f a)

section Binary
variable {R : α → Type} [∀ a, Coded (Binary (R a))] {f g : ∀ a, R a}

theorem BTime.pull (h : BTime e f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : BTime e' fun a => f (φ a) :=
  PTime.pull h φ hφ
theorem BTime.const {R : Type} [Coded (Binary R)] (r : R) : BTime e fun _ => r := PTime.const _
theorem BTime.congr (h : BTime e f) (eq : ∀ a, g a = f a) : BTime e g := (funext eq : g = f) ▸ h
theorem BTime.weaken {ι : α → Type} [∀ a, Coded (ι a)] (h : BTime e f) : BTime (ext e ι) fun p => f p.1 :=
  h.pull _ ptree_ext
@[ptime] theorem PTime.binaryMk (h : BTime e f) : PTime e fun a => Binary.mk (f a) := h
@[ptime] theorem BTime.val {x : ∀ a, Binary (R a)} (h : PTime e x) : BTime e fun a => (x a).val := h
@[ptime] theorem BTime.dite {c : α → Prop} [∀ a, Decidable (c a)] {f : ∀ a, c a → R a} {g : ∀ a, ¬c a → R a}
    (hc : PDec e c) (hf : BTime (sub e c) fun p => f p.1 p.2) (hg : BTime (sub e fun a => ¬c a) fun p => g p.1 p.2) :
    BTime e fun a => if h : c a then f a h else g a h :=
  (PTime.dite (f := fun a h => Binary.mk (f a h)) (g := fun a h => Binary.mk (g a h)) hc hf hg).congr fun _ =>
    apply_dite ..
@[ptime] theorem BTime.ite {c : α → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hf : BTime e f) (hg : BTime e g) :
    BTime e fun a => if c a then f a else g a := (PTime.ite hc hf hg).congr fun _ => apply_ite ..
@[ptime] theorem BTime.cond {c : α → Bool} (hc : PTime e c) (hf : BTime e f) (hg : BTime e g) :
    BTime e fun a => cond (c a) (f a) (g a) := (PTime.cond hc hf hg).congr fun a => by dsimp only; cases c a <;> rfl
@[polytime] theorem PDec.eqBinary (hf : BTime e f) (hg : BTime e g) : PDec e fun a => f a = g a :=
  (PDec.eq hf hg).congr fun _ => by simp
@[polytime] theorem PDec.neBinary (hf : BTime e f) (hg : BTime e g) : PDec e fun a => f a ≠ g a :=
  (PDec.eqBinary hf hg).not
@[ptime] theorem BTime.optionElim {β : α → Type} [∀ a, Coded (β a)] {o : ∀ a, Option (β a)} {g : ∀ a, β a → R a}
    (ho : PTime e o) (hf : BTime e f) (hg : BTime (ext e β) fun p => g p.1 p.2) :
    BTime e fun a => (o a).elim (f a) (g a) :=
  PTime.optionCases (f := fun a o => Binary.mk (o.elim (f a) (g a))) ho hf hg
theorem BTime.optionCases {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, Option (β a) → R a} {o : ∀ a, Option (β a)}
    (ho : PTime e o) (hn : BTime e fun a => f a .none) (hs : BTime (ext e β) fun p => f p.1 (.some p.2)) :
    BTime e fun a => f a (o a) := PTime.optionCases (f := fun a o => Binary.mk (f a o)) ho hn hs
theorem BTime.sumCases {β γ : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {f : ∀ a, β a ⊕ γ a → R a}
    {s : ∀ a, β a ⊕ γ a} (hs : PTime e s) (hl : BTime (ext e β) fun p => f p.1 (.inl p.2))
    (hr : BTime (ext e γ) fun p => f p.1 (.inr p.2)) : BTime e fun a => f a (s a) :=
  PTime.sumCases (f := fun a s => Binary.mk (f a s)) hs hl hr
end Binary

/-! ## Case distinctions -/

variable {β : α → Type} [∀ a, Coded (β a)]

theorem PTime.listCases {δ : ∀ a, List (β a) → Type} [∀ a l, Coded (δ a l)] {f : ∀ a l, δ a l} {l : ∀ a, List (β a)}
    (hl : PTime e l) (nil : PTime e fun a => f a [])
    (cons : PTime (ext (ext e β) fun p => List (β p.1)) fun p => f p.1.1 (p.1.2 :: p.2)) :
    PTime e fun a => f a (l a) := by
  refine PTree.congr (PTime.optionCases (f := fun a o => f a (o.elim [] (· :: (l a).tail))) hl.head? nil
    (cons.pull (fun p => ⟨p, (l p.1).tail⟩) (PTree.self.node hl.tail.weaken))) fun a => ?_
  exact congrArg (fun l => enc (f a l)) (by cases l a <;> rfl)

/-- A case distinction on a value of a fixed finite type. -/
theorem PTime.finiteCases {I : Type} [Coded I] [Finite I] {δ : α → I → Type} [∀ a i, Coded (δ a i)] {f : ∀ a i, δ a i}
    {i : α → I} (hi : PTime e i) (h : ∀ i, PTime e fun a => f a i) : PTime e fun a => f a (i a) :=
  PTime.app f i (.pi_const h) hi

end Complexity
