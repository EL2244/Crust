import KeysThatCompose.Derivations.Commutator
import KeysThatCompose.Derivations.Efficient

/-! # The rules take polynomial time, if their masks can be drawn -/

noncomputable section
namespace KeysThatCompose.Derivations
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {G X S : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Coded (S a)]
  {x y : ∀ a, X a} {g h : ∀ a, G a} {mask mask' mask'' : ∀ a, Law (G a)} {P : ∀ a, Literal (G a)}
  {I : ∀ a, Inference (G a) (X a) (S a)}

@[ptime] theorem ptime_thrice (hx : PTime e x) : PTime e fun a => thrice (x a) := by
  unfold thrice
  ptime

@[ptime] theorem ptime_couple (hx : PTime e x) (hy : PTime e y) : PTime e fun a => couple (x a) (y a) := by
  unfold couple
  ptime

@[ptime] theorem ptime_triple {z : ∀ a, X a} (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) :
    PTime e fun a => triple (x a) (y a) (z a) := by
  unfold triple
  ptime

@[ptime] theorem PLiteral.lift (h : PLiteral e P) : PLiteral e fun a => (P a).lift := by
  constructor <;> dsimp only [Literal.lift] <;> ptime

@[ptime] theorem PInference.lift (h : PInference e I) : PInference e fun a => (I a).lift := by
  constructor <;> dsimp only [Inference.lift] <;> ptime

theorem PInference.single {either : F2} {first second : ∀ a, (F2 → X a) → (F2 → X a) → X a} {undo : ∀ a, G a → G a}
    (hmask : PApprox e mask) (hfirst : PTime (ext e fun a => (F2 → X a) × (F2 → X a)) fun p => first p.1 p.2.1 p.2.2)
    (hsecond : PTime (ext e fun a => (F2 → X a) × (F2 → X a)) fun p => second p.1 p.2.1 p.2.2)
    (hundo : PTime (ext e G) fun p => undo p.1 p.2) :
    PInference e fun a => Inference.single (S := S a) either (mask a) (first a) (second a) (undo a) := by
  constructor <;> dsimp only [Inference.single] <;> ptime

variable [∀ a, Group (G a)]

@[ptime] theorem PLiteral.of [∀ a, Finite (G a)] {H : ∀ a, Subgroup (G a)} (hH : PApprox e fun a => uniformIn (H a))
    (hg : PTime e g) (hh : PTime e h) : PLiteral e fun a => Literal.of (H a) (g a) (h a) :=
  ⟨hH, by dsimp only [Literal.of]; ptime⟩

@[ptime] theorem papprox_pairedMask (hG : PGroup e G) (h : PApprox e mask) (h' : PApprox e mask') :
    PApprox e fun a => pairedMask (mask a) (mask' a) := by
  unfold pairedMask
  ptime

@[ptime] theorem PLiteral.paired (hG : PGroup e G) (hmask : PApprox e mask) (hmask' : PApprox e mask') (hg : PTime e g)
    (hh : PTime e h) : PLiteral e fun a => Literal.paired (mask a) (mask' a) (g a) (h a) := by
  constructor <;> dsimp only [Literal.paired] <;> ptime

@[ptime] theorem papprox_tripledMask (hG : PGroup e G) (h : PApprox e mask) (h' : PApprox e mask')
    (h'' : PApprox e mask'') : PApprox e fun a => tripledMask (mask a) (mask' a) (mask'' a) := by
  unfold tripledMask
  ptime

@[ptime] theorem PLiteral.tripled (hG : PGroup e G) (hmask : PApprox e mask) (hmask' : PApprox e mask')
    (hmask'' : PApprox e mask'') (hg : PTime e g) (hh : PTime e h) :
    PLiteral e fun a => Literal.tripled (mask a) (mask' a) (mask'' a) (g a) (h a) := by
  constructor <;> dsimp only [Literal.tripled] <;> ptime

namespace PInference

@[ptime] theorem contract (hG : PGroup e G) (h : PApprox e mask) :
    PInference e fun a => Inference.contract (X := X a) (S := S a) (mask a) :=
  .single h (by ptime) (by ptime) (by ptime)

@[ptime] theorem chain (hG : PGroup e G) (h : PApprox e mask) :
    PInference e fun a => Inference.chain (X := X a) (S := S a) (mask a) :=
  .single h (by ptime) (by ptime) (by ptime)

@[ptime] theorem unpair (hG : PGroup e G) (h : PApprox e mask) (hg : PTime e g) :
    PInference e fun a => Inference.unpair (X := X a) (S := S a) (mask a) (g a) :=
  .single (by ptime) (by ptime) (by ptime) (by ptime)

variable [∀ a, MulAction (G a) (X a)]

@[ptime] theorem keep (hG : PGroup e G) (hX : PAction e G X) (hx : PTime e x) (h : PLiteral e P) :
    PInference e fun a => Inference.keep (S := S a) (x a) (P a) :=
  .single h.mask (by ptime) (by ptime) (by ptime)

@[ptime] theorem pairUp (hG : PGroup e G) (hX : PAction e G X) (hx : PTime e x) (h : PApprox e mask)
    (h' : PApprox e mask') (hg : PTime e g) :
    PInference e fun a => Inference.pairUp (S := S a) (x a) (mask a) (mask' a) (g a) :=
  .single (by ptime) (by ptime) (by ptime) (by ptime)

@[ptime] theorem tripleUp (hG : PGroup e G) (hX : PAction e G X) (hx : PTime e x) (hmask : PApprox e mask)
    (hmask' : PApprox e mask') (hmask'' : PApprox e mask'') (hg : PTime e g) (hh : PTime e h) :
    PInference e fun a => Inference.tripleUp (S := S a) (x a) (mask a) (mask' a) (mask'' a) (g a) (h a) :=
  .single (by ptime) (by ptime) (by ptime) (by ptime)

omit [∀ a, MulAction (G a) (X a)] in
@[ptime] theorem untriple (hG : PGroup e G) (hx : PTime e x) (h : PApprox e mask) (h' : PApprox e mask') :
    PInference e fun a => Inference.untriple (S := S a) (x a) (mask a) (mask' a) :=
  .single (by ptime) (by ptime) (by ptime) (by ptime)

@[ptime] theorem shifted {flip : α → F2} (hX : PAction e G X) (h : PInference e I) (hg : PTime e g)
    (hflip : PTime e flip) : PInference e fun a => (I a).shifted (g a) (flip a) :=
  ⟨h.either, h.slots, h.mask, by dsimp only [Inference.shifted]; ptime, h.slot, h.undo⟩

@[ptime] theorem refine [∀ a, Finite (G a)] [∀ a, DecidableEq (S a)] {H : ∀ a, Subgroup (G a)} {cases : ∀ a, List (S a)}
    {t : ∀ a, S a → G a} (hG : PGroup e G) (hX : PAction e G X) (hx : PTime e x)
    (draw : PApprox e fun a => uniformIn (H a)) (mem : PDec (ext e G) fun p => p.2 ∈ H p.1) (hcases : PTime e cases)
    (ht : PTime (ext e S) fun p => t p.1 p.2) : PInference e fun a => Inference.refine (x a) (H a) (cases a) (t a) := by
  constructor <;> dsimp only [Inference.refine] <;> ptime

end PInference
end KeysThatCompose.Derivations
