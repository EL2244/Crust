import RamSpace.Background.Procedures
import RamSpace.Background.Recursion.Unions

/-!
# Procedures as flowcharts

A frame holds the current line of a procedure and the local variables in scope. A flowchart says how one step changes the
frame and the registers. This file builds a flowchart for each kind of procedure, such that the variables in a frame are
those for which `Proc.Runs` charges.
-/

namespace RamSpace

structure Flowchart (G C β : Type) where
  Frame : Type
  [numbered : Numbered Frame]
  /-- The total size of the variables in the frame. -/
  cost : Frame → ℕ
  start : Frame
  /-- Either the result, or the new registers, perhaps a call, and the frame in which to go on. -/
  step : Frame → G → β ⊕ G × Option C × Frame

attribute [instance] Flowchart.numbered

namespace Flowchart

open Proc

variable {G C X β γ δ : Type} [Numbered X]

/-- Return a value. -/
def read (f : G → β) : Flowchart G C β := ⟨Unit, fun _ => 0, (), fun _ g => .inl (f g)⟩

/-- Change the registers, perhaps make a call, and return. -/
def once (f : G → G) (c : Option C) : Flowchart G C Unit :=
  ⟨Bool, fun _ => 0, false, fun done g => if done then .inl () else .inr (f g, c, true)⟩

/-- How to put together a flowchart `P` and a family `Q x` of flowcharts. -/
structure Wiring (X γ δ β : Type) where
  /-- The cost of remembering `x`. -/
  cost : X → ℕ
  /-- Whether to start with `P` or with some `Q x`. -/
  start : Option X := none
  /-- When `P` has returned, we return or enter some `Q x`. -/
  afterLeft : γ → β ⊕ X
  /-- The same, when `Q x` has returned. -/
  afterRight : X → δ → β ⊕ X

/-- A step of `Q` inside a larger flowchart, where its frame `f` is called `e f` and its result `b` leads to `after b`. -/
def stepIn {F : Type} (Q : Flowchart G C γ) (e : Q.Frame → F) (after : γ → β ⊕ X) (enter : X → F) (f : Q.Frame) (g : G) :
    β ⊕ G × Option C × F :=
  (Q.step f g).elim (fun b => (after b).elim .inl fun x => .inr (g, none, enter x)) fun m => .inr (m.1, m.2.1, e m.2.2)

def join (P : Flowchart G C γ) (Q : X → Flowchart G C δ) (W : Wiring X γ δ β) : Flowchart G C β :=
  let enter (x : X) : P.Frame ⊕ Σ x, (Q x).Frame := .inr ⟨x, (Q x).start⟩
  { Frame := P.Frame ⊕ Σ x, (Q x).Frame
    cost := Sum.elim P.cost fun f => W.cost f.1 + (Q f.1).cost f.2
    start := W.start.elim (.inl P.start) enter
    step f g := f.elim (fun f => P.stepIn .inl W.afterLeft enter f g)
      fun f => (Q f.1).stepIn (.inr ⟨f.1, ·⟩) (W.afterRight f.1) enter f.2 g }

def Wiring.bind [Numbered γ] : Wiring γ γ β β := { cost := size, afterLeft := .inr, afterRight := fun _ => .inl }

def Wiring.ite (t : Prop) [Decidable t] : Wiring Unit β β β :=
  { cost := fun _ => 0, start := if t then none else some (), afterLeft := .inl, afterRight := fun _ => .inl }

/-- Enter round `i` of a loop with the value `b`, or return `b` if the loop is over. -/
def round (n i : ℕ) (b : β) : β ⊕ Fin n × β := if h : i < n then .inr (⟨i, h⟩, b) else .inl b

def Wiring.fold [Numbered β] (n : ℕ) : Wiring (Fin n × β) β β β :=
  { cost := fun x => size n + size x.2, afterLeft := round n 0, afterRight := fun x => round n (x.1 + 1) }

/-- The main procedure beside the recursive routine, which returns nothing. -/
def Wiring.main : Wiring X β Unit (Option β) :=
  { cost := size, afterLeft := fun b => .inl (some b), afterRight := fun _ _ => .inl none }

/-! ## Runs -/

variable [Numbered C] {body : C → Proc G C Unit} {s s' : ℕ} {g g₁ g' : G} {r : β}

/-- From the given frame and registers, the flowchart returns `r` and leaves `g'`, with at most `s` bits on the stack. -/
inductive Ends (P : Flowchart G C β) (body : C → Proc G C Unit) (s : ℕ) (r : β) (g' : G) : P.Frame → G → Prop
  | done {f} : P.cost f ≤ s → P.step f g' = .inl r → Ends P body s r g' f g'
  | move {f g f₁ g₁} : P.cost f ≤ s → P.step f g = .inr (g₁, none, f₁) → Ends P body s r g' f₁ g₁ → Ends P body s r g' f g
  | call {f g f₁ g₁ g₂ c s'} : P.cost f ≤ s → P.step f g = .inr (g₁, some c, f₁) → Runs body (body c) g₁ () g₂ s' →
      P.cost f₁ + (size c + s') < s → Ends P body s r g' f₁ g₂ → Ends P body s r g' f g

/-- The flowchart has all runs of the procedure, at the same cost. -/
def Implements (P : Flowchart G C β) (p : Proc G C β) : Prop :=
  ∀ ⦃body g r g' s⦄, Runs body p g r g' s → P.Ends body s r g' P.start g

/-- A run of a part `Q` of the flowchart `P`, beside further variables of the size `k`. -/
theorem Ends.inside {P : Flowchart G C β} {Q : Flowchart G C γ} {b : γ} {f : Q.Frame} (h : Q.Ends body s' b g₁ f g)
    (e : Q.Frame → P.Frame) {k : ℕ} (le : k + s' ≤ s) (cost : ∀ f, P.cost (e f) = k + Q.cost f)
    (step : ∀ {f g m}, Q.step f g = .inr m → P.step (e f) g = .inr (m.1, m.2.1, e m.2.2))
    (last : ∀ f, P.cost (e f) ≤ s → Q.step f g₁ = .inl b → P.Ends body s r g' (e f) g₁) : P.Ends body s r g' (e f) g := by
  induction h with
  | done fits eq => exact last _ (by rw [cost]; omega) eq
  | move fits eq _ ih => exact .move (by rw [cost]; omega) (step eq) ih
  | call fits eq run lt _ ih => exact .call (by rw [cost]; omega) (step eq) run (by rw [cost]; dsimp only; omega) ih

variable {P : Flowchart G C γ} {Q : X → Flowchart G C δ} {W : Wiring X γ δ β}

/-- What remains to be shown when a part of `join P Q W` has returned and has left `g` in the registers. -/
def GoesOn (P : Flowchart G C γ) (Q : X → Flowchart G C δ) (W : Wiring X γ δ β) (body : C → Proc G C Unit) (s : ℕ) (r : β)
    (g' g : G) : β ⊕ X → Prop
  | .inl b => b = r ∧ g = g'
  | .inr x => (join P Q W).Ends body s r g' (.inr ⟨x, (Q x).start⟩) g

theorem GoesOn.ends {y : β ⊕ X} {f : (join P Q W).Frame} (h : GoesOn P Q W body s r g' g y) (fits : (join P Q W).cost f ≤ s)
    (eq : (join P Q W).step f g = y.elim .inl fun x => .inr (g, none, .inr ⟨x, (Q x).start⟩)) :
    (join P Q W).Ends body s r g' f g := by
  cases y with
  | inl b => obtain ⟨rfl, rfl⟩ := h; exact .done fits eq
  | inr x => exact .move fits eq h

theorem Ends.left {b : γ} {f : P.Frame} (h : P.Ends body s b g₁ f g) (rest : GoesOn P Q W body s r g' g₁ (W.afterLeft b)) :
    (join P Q W).Ends body s r g' (.inl f) g :=
  h.inside (P := join P Q W) .inl (zero_add s).le (fun _ => (zero_add _).symm) (fun eq => congrArg (Sum.elim _ _) eq)
    fun _ fits eq => rest.ends fits (congrArg (Sum.elim _ _) eq)

theorem Ends.right {x : X} {b : δ} {f : (Q x).Frame} (h : (Q x).Ends body s' b g₁ f g) (le : W.cost x + s' ≤ s)
    (rest : GoesOn P Q W body s r g' g₁ (W.afterRight x b)) : (join P Q W).Ends body s r g' (.inr ⟨x, f⟩) g :=
  h.inside (P := join P Q W) (.inr ⟨x, ·⟩) le (fun _ => rfl) (fun eq => congrArg (Sum.elim _ _) eq)
    fun _ fits eq => rest.ends fits (congrArg (Sum.elim _ _) eq)

/-! ## Every kind of procedure has a flowchart -/

theorem implements_read (f : G → β) : Implements (C := C) (read f) (.read f) := by
  rintro body g r g' s ⟨⟩
  exact .done s.zero_le rfl

theorem implements_update (f : G → G) : Implements (C := C) (once f none) (.update f) := by
  rintro body g r g' s ⟨⟩
  exact .move s.zero_le rfl (.done s.zero_le rfl)

theorem implements_call (c : C) : Implements (G := G) (once (fun g => g) (some c)) (.call c) := by
  rintro body g r g' s (_ | _ | ⟨run, lt⟩)
  exact .call s.zero_le rfl run ((zero_add _).trans_lt lt) (.done s.zero_le rfl)

theorem Implements.bind [Numbered γ] {Q : γ → Flowchart G C β} {p k} (hp : P.Implements p)
    (hk : ∀ b, (Q b).Implements (k b)) : (join P Q .bind).Implements (p.bind k) := by
  rintro body g r g' s (_ | _ | _ | ⟨first, second, le⟩)
  exact (hp first).left (W := .bind) ((hk _ second).right le ⟨rfl, rfl⟩)

theorem Implements.ite {P Q : Flowchart G C β} {p q} (t : Prop) [Decidable t] (hp : P.Implements p) (hq : Q.Implements q) :
    (join P (fun _ => Q) (.ite t)).Implements (if t then p else q) := by
  intro body g r g' s run
  cases ‹Decidable t› with
  | isTrue => exact (hp run).left ⟨rfl, rfl⟩
  | isFalse => exact Ends.right (Q := fun _ => Q) (hq run) (zero_add s).le ⟨rfl, rfl⟩

theorem Implements.fold [Numbered β] {n : ℕ} {Q : Fin n × β → Flowchart G C β} {step} (start : β)
    (h : ∀ i b, (Q (i, b)).Implements (step i b)) :
    (join (read fun _ => start) Q (.fold n)).Implements (.fold n start step) := by
  rintro body g r g' s (_ | _ | _ | _ | ⟨b, g, runs, le⟩)
  suffices ∀ d i, i + d = n → GoesOn (read fun _ => b 0) Q (.fold n) body s (b n) (g n) (g i) (round n i (b i)) from
    (implements_read _ .read).left (this n 0 (zero_add n))
  intro d
  induction d with
  | zero =>
    rintro i (rfl : i = n)
    rw [round, dite_eq_right (lt_irrefl i)]
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro i sum
    rw [round, dite_eq_left (by omega)]
    exact (h _ _ (runs ⟨i, by omega⟩)).right (le i (by omega)) (ih (i + 1) (by omega))

end Flowchart

/-! ## The steps are computed in small space -/

namespace Context

open Flowchart

variable {α : Type} {Γ : Context α} {G C X β γ δ : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)]
  [∀ a, Numbered (X a)] [∀ a, Numbered (β a)] [∀ a, Numbered (γ a)] [∀ a, Numbered (δ a)]

/-- The steps of the flowchart are computed, and a frame is stored in a constant times its cost. -/
structure Follows (Γ : Context α) {G C β : α → Type} [∀ a, Numbered (G a)] [∀ a, Numbered (C a)] [∀ a, Numbered (β a)]
    (P : ∀ a, Flowchart (G a) (C a) (β a)) : Prop where
  compact : ∃ c, ∀ a (f : (P a).Frame), size f ≤ c * ((P a).cost f + 1)
  start : Γ.Computes fun a => (P a).start
  steps : (Γ.ext fun a => (P a).Frame × G a).Computes fun q => (P q.1).step q.2.1 q.2.2

variable {P : ∀ a, Flowchart (G a) (C a) (γ a)}

theorem Follows.pull {α' : Type} {Δ : Context α'} {φ : α' → α} (h : Γ.Follows P) (e : Δ.Extends Γ φ) :
    Δ.Follows fun a => P (φ a) := ⟨h.compact.imp fun _ h a => h (φ a), h.start.pull e, h.steps.pull (e.weaken.ext .var)⟩

theorem Follows.weaken (h : Γ.Follows P) : (Γ.ext δ).Follows fun q => P q.1 := h.pull Extends.refl.weaken

attribute [space_rule] Follows.start

@[space_rule] theorem Follows.step {f : ∀ a, (P a).Frame} {g : ∀ a, G a} (h : Γ.Follows P) (hf : Γ.Computes f)
    (hg : Γ.Computes g) : Γ.Computes fun a => (P a).step (f a) (g a) := h.steps.pull (Extends.refl.ext (hf.pair hg))

theorem Follows.read {f : ∀ a, G a → β a} (h : (Γ.ext G).Computes fun q => f q.1 q.2) :
    Γ.Follows (C := C) fun a => .read (f a) :=
  ⟨⟨0, fun _ _ => Nat.zero_le _⟩, .const (),
    Computes.sumInl (h.pull ((Extends.refl.weaken (δ := fun a => Unit × G a)).ext (.snd .var)))⟩

theorem Follows.once {f : ∀ a, G a → G a} {c : ∀ a, Option (C a)} (h : (Γ.ext G).Computes fun q => f q.1 q.2)
    (hc : Γ.Computes c) : Γ.Follows fun a => .once (f a) (c a) := by
  refine ⟨⟨1, fun _ (f : Bool) => size_le_of_count_le f le_rfl⟩, .const false, ?_⟩
  have := h.pull ((Extends.refl.weaken (δ := fun a => Bool × G a)).ext (.snd .var))
  dsimp +instances only [Flowchart.once] at this ⊢
  space

theorem Follows.stepIn {F : α → Type} [∀ a, Numbered (F a)] {e : ∀ a, (P a).Frame → F a} {after : ∀ a, γ a → β a ⊕ X a}
    {enter : ∀ a, X a → F a} {f : ∀ a, (P a).Frame} {g : ∀ a, G a} (h : Γ.Follows P)
    (he : (Γ.ext fun a => (P a).Frame).Computes fun q => e q.1 q.2) (hafter : (Γ.ext γ).Computes fun q => after q.1 q.2)
    (henter : (Γ.ext X).Computes fun q => enter q.1 q.2) (hf : Γ.Computes f) (hg : Γ.Computes g) :
    Γ.Computes fun a => (P a).stepIn (e a) (after a) (enter a) (f a) (g a) := by
  have := henter.pull ((Extends.refl.weaken (δ := γ)).lift X)
  dsimp only [Flowchart.stepIn] at this ⊢
  space
  exact he.pull (Extends.refl.weaken.ext (.snd (.snd .var)))

theorem Follows.enter {Q : ∀ a, X a → Flowchart (G a) (C a) (δ a)} (hQ : (Γ.ext X).Follows fun q => Q q.1 q.2)
    (F : α → Type) [∀ a, Numbered (F a)] :
    (Γ.ext X).Computes fun q => (.inr ⟨q.2, (Q q.1 q.2).start⟩ : F q.1 ⊕ Σ x, (Q q.1 x).Frame) :=
  (Computes.var.sigmaMk hQ.start).sumInr

theorem Follows.join {Q : ∀ a, X a → Flowchart (G a) (C a) (δ a)} {W : ∀ a, Wiring (X a) (γ a) (δ a) (β a)}
    (hP : Γ.Follows P) (hQ : (Γ.ext X).Follows fun q => Q q.1 q.2) (cost : ∀ a x, size x ≤ 2 * (W a).cost x + 1)
    (start : Γ.Computes fun a => (W a).start) (left : (Γ.ext γ).Computes fun q => (W q.1).afterLeft q.2)
    (right : ((Γ.ext X).ext fun q => δ q.1).Computes fun q => (W q.1.1).afterRight q.1.2 q.2) :
    Γ.Follows fun a => (P a).join (Q a) (W a) := by
  have enter := hQ.enter fun a => (P a).Frame
  refine ⟨?_, start.optionCases hP.start.sumInl enter, ?_⟩
  · obtain ⟨c, hc⟩ := hP.compact
    obtain ⟨d, hd⟩ := hQ.compact
    refine ⟨c + d + 4, ?_⟩
    rintro a (f | ⟨x, f⟩)
    · refine (size_inl_le f).trans (show _ ≤ _ * ((P a).cost f + 1) from ?_)
      linarith [hc a f, Nat.zero_le (d * ((P a).cost f + 1)), Nat.zero_le ((P a).cost f)]
    · refine (size_inr_le (β := (P a).Frame) _).trans (show _ ≤ _ * ((W a).cost x + (Q a x).cost f + 1) from ?_)
      have : size f ≤ d * ((Q a x).cost f + 1) := hd ⟨a, x⟩ f
      linarith [size_sigma_le (δ := fun x => (Q a x).Frame) x f, cost a x, Nat.zero_le ((Q a x).cost f),
        Nat.zero_le (c * ((W a).cost x + (Q a x).cost f + 1)), Nat.zero_le (d * (W a).cost x)]
  · dsimp +instances only [Flowchart.join]
    let Δ := Γ.ext fun a => ((P a).Frame ⊕ Σ x, (Q a x).Frame) × G a
    have e : Δ.Extends Γ fun q => q.1 := Extends.refl.weaken
    have hg : Δ.Computes fun q => q.2.2 := .snd .var
    refine .sumCases (.fst .var) ?_ ?_
    · replace e := e.weaken (δ := fun q => (P q.1).Frame)
      exact (hP.pull e).stepIn (.sumInl .var) (left.pull (e.lift γ)) (enter.pull (e.lift X)) .var hg.weaken
    · replace e := e.weaken (δ := fun q => Σ x, (Q q.1 x).Frame)
      obtain ⟨hx, hf⟩ := (Computes.var (Γ := Δ) (β := fun q => Σ x, (Q q.1 x).Frame)).sigmaParts
      have e' := e.ext (β := X) hx
      have frame := (hx.weaken (γ := fun q => (Q q.1.1 q.2.1).Frame)).sigmaMk (ε := fun q x => (Q q.1.1.1 x).Frame)
        (g := fun q => q.2) .var
      have step := (hQ.pull e').stepIn (X := fun q => X q.1.1) (β := fun q => β q.1.1)
        (F := fun q => (P q.1.1).Frame ⊕ Σ x, (Q q.1.1 x).Frame) (e := fun q f => .inr ⟨q.2.1, f⟩)
        (after := fun q => (W q.1.1).afterRight q.2.1) (enter := fun q x => .inr ⟨x, (Q q.1.1 x).start⟩)
        (frame.sumInr (β := fun q => (P q.1.1.1).Frame) :) (right.pull (e'.lift fun q => δ q.1) :) (enter.pull (e.lift X) :)
        hf hg.weaken
      exact step

@[space_rule] protected theorem Computes.round {n i : α → ℕ} {b : ∀ a, β a} (hn : Γ.Computes n) (hi : Γ.Computes i)
    (hb : Γ.Computes b) : Γ.Computes fun a => Flowchart.round (n a) (i a) (b a) :=
  .of_num (f := fun a => if i a < n a then Sum.inr (i a, b a) else .inl (b a)) (by space) fun a => by
    unfold Flowchart.round
    split <;> rfl

end Context

end RamSpace
