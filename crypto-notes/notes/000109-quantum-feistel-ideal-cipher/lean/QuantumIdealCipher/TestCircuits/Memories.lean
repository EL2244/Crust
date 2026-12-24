import QuantumIdealCipher.TestCircuits.PlacedOperators
import QuantumIdealCipher.TestCircuits.Worlds

/-! # A query and a memory

The circuit that answers a query acts on the words `P` of the query and on a memory. This file has the two placements
that go with that: of such a circuit in a larger memory, and of a circuit on the memory beside a query. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {C W R O C' W' P A : Type} {n : ℕ}

/-- The control value satisfies `E`, and all the words but the fresh ones are zero. Each memory starts in the uniform
superposition of such a set. -/
def Cleared (E : C → Prop) (fresh : W → Prop) (z : Registers C W n) : Prop := E z.1 ∧ ∀ w, ¬fresh w → z.2 w = 0

/-! ## What is known outside the memory -/

section
open Submodule
variable {V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V'] {K U : Submodule F2 V}

/-- The distinguisher knows the words in `K`, and the words `x` of her query. -/
abbrev withWords (K : Submodule F2 V) (x : P → V) : Submodule F2 V := K ⊔ span F2 (Set.range x)

theorem mem_withWords (x : P → V) (i : P) : x i ∈ withWords K x := mem_sup_right (subset_span ⟨i, rfl⟩)

theorem withWords_le {x : P → V} (hK : K ≤ U) (hx : ∀ i, x i ∈ U) : withWords K x ≤ U :=
  sup_le hK (span_le.2 (Set.range_subset_iff.2 hx))

theorem withWords_fg [Finite P] (fg : K.FG) (x : P → V) : (withWords K x).FG := fg.sup (fg_span (Set.finite_range x))

theorem map_withWords (f : V →ₗ[F2] V') (x : P → V) : (withWords K x).map f = withWords (K.map f) (f ∘ x) := by
  rw [withWords, Submodule.map_sup, map_span, ← Set.range_comp]

end

/-! ## A larger memory -/

namespace Placement
variable (p : Placement C W R O C' W')

/-- The same placement, with the words of a query beside the memory. -/
def withQuery (P : Type) : Placement C (P ⊕ W) R O C' (P ⊕ W') :=
  ⟨p.control, (Equiv.sumAssoc P W O).trans (.sumCongr (.refl P) p.word)⟩

theorem withQuery_join (x : P → A) (s : C × (W → A)) (r : R × (O → A)) :
    (p.withQuery P).join ((s.1, Sum.elim x s.2), r) = ((p.join (s, r)).1, Sum.elim x (p.join (s, r)).2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  obtain ⟨i, rfl⟩ := (p.withQuery P).word.surjective i
  rw [join_snd_word]
  rcases i with (i | i) | i
  · rfl
  · exact (p.join_snd_word (s, r) (.inl i)).symm
  · exact (p.join_snd_word (s, r) (.inr i)).symm

variable [DecidableEq C] [Fintype W]

/-- Puts the other registers in the state `χ`. -/
def attach (χ : Ket (Registers R O n)) : Matrix (Registers C' W' n) (Registers C W n) ℂ :=
  of fun z s => if (p.join.symm z).1 = s then χ (p.join.symm z).2 else 0

variable [Fintype C] [DecidableEq W]

theorem attach_mulVec (χ : Ket (Registers R O n)) (φ : Ket (Registers C W n)) :
    p.attach χ *ᵥ φ = tensor φ χ ∘ p.join.symm := by
  funext z
  simp [attach, mulVec, dotProduct, tensor, mul_comm]

theorem isIsometry_attach [Fintype R] [Fintype O] [DecidableEq O] [Fintype C'] [Fintype W'] [DecidableEq W']
    {χ : Ket (Registers R O n)} (h : IsState χ) : IsIsometry (p.attach χ) :=
  isIsometry_of_normSq fun φ => by rw [attach_mulVec, normSq_comp_equiv, normSq_tensor, h.normSq_eq, mul_one]

end Placement

/-! ## Circuits on the memory alone -/

/-- The memory, beside the words of a query. -/
def besideQuery (P : Type) : Placement C W Unit P C (P ⊕ W) := ⟨.prodPUnit C, .sumComm W P⟩

theorem besideQuery_join (s : C × (W → A)) (x : P → A) : (besideQuery P).join (s, (), x) = (s.1, Sum.elim x s.2) :=
  Prod.ext rfl (funext fun i => by cases i <;> rfl)

theorem TestCircuit.Preserves.besideQuery [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] {T : TestCircuit C W}
    {A : Set C} (h : T.Preserves A) : (T.place (besideQuery P)).Preserves A := by
  intro _ placed c hc passes
  obtain ⟨S, hS, rfl⟩ := List.mem_map.1 placed
  exact (congrArg (· ∈ A) (S.next_placeIf (QuantumIdealCipher.besideQuery P) _ passes c ())).mpr (h S hS c hc _)

end QuantumIdealCipher
