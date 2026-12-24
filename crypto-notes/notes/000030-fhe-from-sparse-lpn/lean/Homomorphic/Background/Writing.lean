import Homomorphic.Background.Vectors
import Shared.Cryptography.Spaces

/-! # Writing data as a bit string, and reading it back -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {X Y ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (ι a)] [∀ a, Finite (ι a)]

/-- Elements of `X a` are short, their bits can be computed, and an algorithm that halts in polynomial time on all bit strings recovers
an element from its bits. -/
structure Legible (e : α → Tree) (X : α → Type) [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] : Prop where
  short : Bounded e X
  space : PSpace e X
  read : ∃ read : ∀ a, (Idx (X a) → F2) → X a,
    PTime (ext e fun a => Idx (X a) → F2) (fun p => read p.1 p.2) ∧ ∀ a x, read a (fun i => bit i x) = x

namespace Legible

theorem pull (h : Legible e X) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Legible e' fun a => X (φ a) :=
  let ⟨short, space, read, time, right⟩ := h
  ⟨short.pull φ hφ, space.pull φ hφ, fun a => read (φ a), time.pull _ (hφ.ext_map fun a => Idx (X a) → F2), fun a => right (φ a)⟩

/-- In a small type, try all elements. -/
theorem of_listed [∀ a, Finite (X a)] [∀ a, Faithful (X a)] (all : Listed e X) (space : PSpace e X) {x : ∀ a, X a}
    (default : PTime e x) : Legible e X := by
  classical
  have := space.idx
  have := space.read
  refine ⟨all.bounded, space, fun a v => ((allOf (X a)).find? fun y => ∀ i, bit i y = v i).getD (x a), by ptime, fun a y => ?_⟩
  rcases found : (allOf (X a)).find? fun y' => ∀ i, bit i y' = bit i y with _ | y'
  · simpa using List.find?_eq_none.1 found y
  · exact (congrArg (·.getD (x a)) found).trans (Faithful.inj (funext (of_decide_eq_true (List.find?_some found :))))

@[ptime] theorem bit : Legible e fun _ => F2 := of_listed (.const F2) (.const F2) (.const 0)

@[ptime] theorem bit' : Legible e fun _ => ZMod 2 := bit

@[ptime] theorem position {n : α → ℕ} (hn : PTime e n) : Legible e fun a => Option (Fin (n a)) :=
  of_listed (by ptime) (by ptime) .none

@[ptime] theorem prod (h : Legible e X) (h' : Legible e Y) : Legible e fun a => X a × Y a := by
  obtain ⟨short, space, read, time, right⟩ := h
  obtain ⟨short', space', read', time', right'⟩ := h'
  have := space.idx
  have := space'.idx
  have both : PTime (ext e fun a => Idx (X a) ⊕ Idx (Y a) → F2) fun p =>
      (read p.1 fun i => p.2 (.inl i), read' p.1 fun i => p.2 (.inr i)) := by ptime
  exact ⟨short.prod short', space.prod space', fun a v => (read a fun i => v (.inl i), read' a fun i => v (.inr i)), both,
    fun a x => Prod.ext (right a x.1) (right' a x.2)⟩

@[ptime] theorem pi {Z : ∀ a, ι a → Type} [∀ a i, Bits (Z a i)] [∀ a i, Coded (Z a i)] [∀ a i, Coded (Idx (Z a i))]
    (all : Listed e ι) (h : Legible (ext e ι) fun p => Z p.1 p.2) : Legible e fun a => ∀ i, Z a i := by
  obtain ⟨short, space, read, time, right⟩ := h
  have := space.idx
  have each : PTime (ext e fun a => (Σ i, Idx (Z a i)) → F2) fun p (i : ι p.1) => read ⟨p.1, i⟩ fun j => p.2 ⟨i, j⟩ := by ptime
  exact ⟨.pi all short, .pi all space, fun a v i => read ⟨a, i⟩ fun j => v ⟨i, j⟩, each, fun a x => funext fun i => right ⟨a, i⟩ (x i)⟩

theorem tuples {n : α → ℕ} (h : Legible e X) (hn : PTime e n) : Legible e fun a => Fin (n a) → X a :=
  pi (Z := fun a _ => X a) (.fin hn) (h.pull _ ptree_ext)

/-- The string consists of the bits of the element, in some order. -/
theorem exists_strings (h : Legible e X) :
    ∃ (write : ∀ a, X a → Str (len (X a))) (read : ∀ a, Str (len (X a)) → X a),
      PTime (ext e X) (fun p => write p.1 p.2) ∧ PTime (ext e fun a => Str (len (X a))) (fun p => read p.1 p.2) ∧
      (∀ a, IsProj (write a)) ∧ ∀ a x, read a (write a x) = x := by
  obtain ⟨-, space, read, time, right⟩ := h
  have := space.idx
  have := space.read
  have length : PTime e fun a => len (X a) := .natCard space.idx
  obtain ⟨φ, hφ⟩ := space.idx.exists_equiv (.fin length) fun a => (Nat.card_fin _).symm
  have := hφ.unlam
  have := (PTime.equiv_symm (.fin length) hφ).unlam
  exact ⟨fun a x i => Bits.bit ((φ a).symm i) x, fun a v => read a fun i => v (φ a i), by ptime, by ptime,
    fun a => .pi fun _ => IsProj.id.bit _, by simpa using right⟩

end Legible
end Homomorphic
