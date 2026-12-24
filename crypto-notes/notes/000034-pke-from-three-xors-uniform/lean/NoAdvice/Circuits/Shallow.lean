import NoAdvice.Tools.Masks

/-! # Functions that are hardly deeper than the weak pseudorandom function

A bit of a label will be one of four entries, chosen by two hidden bits and decrypted by two values of the function f.
This shape is all that matters. It gives a small branching program here, and a shallow quadratic circuit in
`Towers`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X Y : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] {κ π B : α → ℕ} {f : ∀ a, V (κ a) → V (π a) → F2}
  {ψ : ∀ a, X a → F2}

/-- The position of the entry i in a string of bits. -/
def position {A : Type} [Finite A] (i : A) : Idx (A → F2) := ⟨i, ()⟩

@[ptime] theorem ptime_position {A : α → Type} [∀ a, Coded (A a)] [∀ a, Finite (A a)] {i : ∀ a, A a} (hi : PTime e i) :
    PTime e fun a => position (i a) := PTime.pair hi (.const ())

theorem affForm_bits {A : Type} [Fintype A] (c : Option (Idx (A → F2)) → F2) (z : A → F2) :
    affForm c (bits z) = affForm (fun o => c (o.map position)) z :=
  (Fintype.sum_equiv (Equiv.optionCongr ⟨position, (·.1), fun _ => rfl, fun _ => rfl⟩) _ _
    fun o => by cases o <;> rfl).symm

/-- Two calls of f for each of the four rows of a gate. -/
abbrev Call : Type := (F2 × F2) × F2

/-- ψ is a sum of eight terms `l₀ * l₁ * (l₂ + f key point)`, whose five parts are computed affine maps. -/
def Shallow (e : α → Unif.Tree) (f : ∀ a, V (κ a) → V (π a) → F2) (ψ : ∀ a, X a → F2) : Prop :=
  ∃ (l : ∀ a, Call → X a → Fin 3 → F2) (arg : ∀ a, Call → X a → V (κ a) × V (π a)),
    UAffine (ext e fun _ => Call) (fun t => l t.1 t.2) ∧ UAffine (ext e fun _ => Call) (fun t => arg t.1 t.2) ∧
    ∀ a x, ψ a x = ∑ t, l a t x 0 * l a t x 1 * (l a t x 2 + f a (arg a t x).1 (arg a t x).2)

namespace Shallow

theorem pull (h : Shallow e f ψ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Shallow e' (fun a => f (φ a)) fun a => ψ (φ a) :=
  let ⟨l, arg, hl, harg, eq⟩ := h
  ⟨fun a => l (φ a), fun a => arg (φ a), hl.pull (fun t : Σ _, Call => ⟨φ t.1, t.2⟩) (hφ.ext_map fun _ => Call),
    harg.pull (fun t : Σ _, Call => ⟨φ t.1, t.2⟩) (hφ.ext_map fun _ => Call), fun a => eq (φ a)⟩

theorem comp_affine {g : ∀ a, Y a → X a} (h : Shallow e f ψ) (hg : UAffine e g)
    (hY : Unif.Listed e fun a => Idx (Y a)) : Shallow e f fun a y => ψ a (g a y) :=
  let ⟨l, arg, hl, harg, eq⟩ := h
  ⟨fun a t y => l a t (g a y), fun a t y => arg a t (g a y), hl.comp (hg.pull _ ptree_ext) (hY.pull _ ptree_ext),
    harg.comp (hg.pull _ ptree_ext) (hY.pull _ ptree_ext), fun a _ => eq a _⟩

/-- A shallow function has a branching program about eight times as large as that of f. -/
theorem uProg (h : Shallow e f ψ) (hf : UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) B)
    (hX : Unif.Listed e fun a => Idx (X a)) : UProg e ψ fun a => 8 * B a + 33 := by
  obtain ⟨l, arg, hl, harg, eq⟩ := h
  have part (i : Fin 3) : UProg (ext e fun _ => Call) (fun t x => l t.1 t.2 x i) fun _ => 1 :=
    UAffine.uProg (by ptime)
  have term := ((part 0).mul (part 1)).mul ((part 2).add ((hf.pull _ ptree_ext).comp_affine harg (hX.pull _ ptree_ext)))
  refine ((UProg.const_add_sum (S := fun a _ => B a + 4)
    (q := fun a t x => l a t x 0 * l a t x 1 * (l a t x 2 + f a (arg a t x).1 (arg a t x).2))
    hX (.const Call) (.const 0) (term.mono fun _ => by omega)).congr fun a x => by rw [eq, zero_add]).mono fun a => ?_
  simp
  omega

end Shallow
end NoAdvice
