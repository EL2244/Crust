import AnyHardCode.Basic.Circuits
import AnyHardCode.Basic.RandomCircuits
import Shared.Complexity.Circuit.PPoly

/-! # Kinds of circuits

The reduction computes classically, and does nothing with the eavesdropper but call her. So it can be written out in any kind
of circuit that can do whatever a randomized one can. We need this for randomized circuits and for quantum circuits. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

/-- A kind of circuit that includes the randomized ones and can be composed. Handing on a bit may cost a gate. -/
structure CircuitModel : Type 1 where
  /-- One circuit of this size draws from `f x` on every input `x`. -/
  HasSize {X Y : Type} [Bits X] [Bits Y] (f : X → Law Y) (size : ℕ) : Prop
  mono {X Y} [Bits X] [Bits Y] {f : X → Law Y} {S T} : HasSize f S → S ≤ T → HasSize f T
  classical {X Y} [Bits X] [Bits Y] {f : X → Law Y} {S} : HasRandomCirc f S → HasSize f (S + len X + len Y)
  withInput {X Y} [Bits X] [Bits Y] {f : X → Law Y} {S} : HasSize f S → HasSize (fun x => (f x).map (x, ·)) (S + len X)
  bind {X Y Z} [Bits X] [Bits Y] [Bits Z] {f : X → Law Y} {g : Y → Law Z} {S T} :
    HasSize f S → HasSize g T → HasSize (fun x => (f x).bind g) (S + T + len Y)

namespace CircuitModel

/-- Randomized circuits. -/
def randomized : CircuitModel where
  HasSize := HasRandomCirc
  mono := .mono
  classical h := h.mono (by omega)
  withInput h := h.withInput.mono (by omega)
  bind hf hg := (hf.bind hg).mono (by omega)

variable (K : CircuitModel)

theorem congr {X Y : Type} [Bits X] [Bits Y] {f g : X → Law Y} {S : ℕ} (h : K.HasSize f S) (same : ∀ x, g x = f x) :
    K.HasSize g S := funext same ▸ h

/-- On the transcripts up to any given length, the eavesdropper is a circuit of this kind, of size `S`. -/
def Runs (E : Eve) (S : ℕ) : Prop :=
  ∀ L, ∃ C : Str L → Law F2, K.HasSize C S ∧ ∀ t, codeLength t ≤ L → C (codeBits L t) = E t

theorem _root_.AnyHardCode.Eve.HasSize.runs {E : Eve} {S : ℕ} : E.HasSize S → randomized.Runs E S
  | ⟨m, C, circuit, eve⟩, L =>
    ⟨fun v => C (resize L m v), ((HasRandomCirc.pure isProj_resize.hasCirc).bind circuit).mono S.zero_add.le,
      fun t short => (congrArg C (resize_codeBits short)).trans (eve t).symm⟩

variable {α : Type} {e : α → Tree} {X Y Z Q R : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Bits (Q a)] [∀ a, Coded (Q a)] [∀ a, Coded (Idx (Q a))] [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))]

theorem _root_.Complexity.PSpace.pbound_len (h : PSpace e X) : PBound e fun a => len (X a) := h.idx.pbound_card

/-- Polynomial time gives polynomial size. -/
theorem exists_size (f : ∀ a, X a → Law (Y a)) (hf : PSample (ext e X) fun p => f p.1 p.2) (hX : PSpace e X := by ptime)
    (hY : PSpace e Y := by ptime) : ∃ s, PBound e s ∧ ∀ a, K.HasSize (f a) (s a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := hf.common (Z := fun a _ => Y a) hX.toBounded
  obtain ⟨s, hs, circuit⟩ := PTime.hasCirc (e := e) (f := fun a (p : X a × Str (r a)) => g a p.1 p.2) (by ptime) (by ptime) hY
  exact ⟨_, ((hr.pbound.add hs).add hX.pbound_len).add hY.pbound_len, fun a =>
    K.classical ⟨r a, le_self_add, _, (circuit a).mono le_add_self, eq a⟩⟩

/-- A call to a circuit, with polynomial time before and after it, costs the size of that circuit plus a polynomial. -/
theorem exists_size_call (ask : ∀ a, X a → Law (Y a × Q a)) (hear : ∀ a, Y a → R a → Z a)
    (hask : PSample (ext e X) fun p => ask p.1 p.2) (hhear : PTime (ext e fun a => Y a × R a) fun p => hear p.1 p.2.1 p.2.2)
    (hX : PSpace e X := by ptime) (hY : PSpace e Y := by ptime) (hZ : PSpace e Z := by ptime) (hQ : PSpace e Q := by ptime)
    (hR : PSpace e R := by ptime) :
    ∃ s, PBound e s ∧ ∀ a {C : Q a → Law (R a)} {S}, K.HasSize C S →
      K.HasSize (fun x => (ask a x).bind fun q => (C q.2).map (hear a q.1)) (S + s a) := by
  obtain ⟨s₁, h₁, before⟩ := K.exists_size ask hask
  obtain ⟨s₂, h₂, question⟩ := K.exists_size (e := e) (fun a (q : Y a × Q a) => .pure q.2) (by ptime)
  obtain ⟨s₃, h₃, after⟩ := K.exists_size (e := e) (fun a (p : (Y a × Q a) × R a) => .pure (hear a p.1.1 p.2)) (by ptime)
  exact ⟨_, ((h₁.add h₂).add h₃).add (((hY.prod hQ).prod hR).pbound_len.mul (.const 4)), fun a C S circuit =>
    K.mono (K.bind (before a) (K.bind (K.withInput (K.bind (question a) circuit)) (after a))) (by simp only [len_prod]; omega)⟩

end CircuitModel
end AnyHardCode
