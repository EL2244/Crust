import WalkingOut.Definitions.Oracle
import Shared.Cryptography.Approximate.Permutations
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-!
# What can be drawn with fair coins

Fair coins cannot draw a plan or a permutation exactly, but they can come exponentially close. The samplers are the
library's: `PUniform e X` says that a machine with the input `e a` draws an element of `X a` that is uniform to any
given precision, in polynomial time.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography

section
universe u
variable {α : Type u} {e : α → Complexity.Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- A bijection takes a uniform element to a uniform element. -/
theorem puniform_of_bijective (h : PUniform e X) (f : ∀ a, X a → Y a) (time : PTime (ext e X) fun p => f p.1 p.2)
    (bijective : ∀ a, Function.Bijective (f a)) : PUniform e Y := by
  obtain ⟨finite, nonempty, draw⟩ := h
  have (a : α) : Finite (Y a) := .of_surjective _ (bijective a).2
  have (a : α) : Nonempty (Y a) := (nonempty a).map (f a)
  exact ⟨inferInstance, inferInstance, (draw.map time).congr fun a => (law_bijective (bijective a)).symm⟩

/-- To draw from a fixed set, draw a position in the list of its elements. -/
theorem puniform_const (X : Type) [Finite X] [Nonempty X] [Coded X] : PUniform e fun _ => X :=
  have list : Fin (Nat.card X - 1 + 1) ≃ X := (Finite.equivFinOfCardEq (Nat.sub_add_cancel Nat.card_pos).symm).symm
  puniform_of_bijective (.fin (.const (Nat.card X - 1))) (fun _ => list)
    (PTime.app (fun _ => ⇑list) _ (.const _) .var) fun _ => list.bijective

end

/-! ## Drawing with circuits -/

/-- With advice of polynomial length, a machine can draw from `A ℓ` and write the result as bits. -/
def CanBeDrawn (A : ℕ → Type) [∀ ℓ, Bits (A ℓ)] : Prop :=
  ∃ (_ : ∀ ℓ, Coded (A ℓ)) (_ : ∀ ℓ, Coded (Idx (A ℓ))) (advice : ℕ → Complexity.Tree),
    (PolyBounded fun ℓ => (advice ℓ).size) ∧ PUniform advice A ∧ PSpace advice A

variable {A B : ℕ → Type} [∀ ℓ, Bits (A ℓ)] [∀ ℓ, Bits (B ℓ)] {m : ℕ → ℕ}

/-- Short advice can be extended by a number of polynomial size. -/
theorem exists_advice_with {e : ℕ → Complexity.Tree} (short : PolyBounded fun ℓ => (e ℓ).size) (hm : PolyBounded m) :
    ∃ e' : ℕ → Complexity.Tree, (PolyBounded fun ℓ => (e' ℓ).size) ∧ PTree e' e ∧ PTime e' m :=
  have : PolyBounded fun ℓ => (enc (m ℓ)).size := (polyBounded_of_pbound (PTree.self (e := enc)).size).comp hm
  ⟨fun ℓ => .node (e ℓ) (enc (m ℓ)), by simp only [Complexity.Tree.size]; fun_prop, PTree.self.fst, PTree.self.snd⟩

namespace CanBeDrawn

theorem const (X : Type) [Finite X] [Nonempty X] [Bits X] [Faithful X] [Coded X] [Coded (Idx X)] :
    CanBeDrawn fun _ => X :=
  ⟨inferInstance, inferInstance, fun _ => .nil, .const _, puniform_const X, .const X⟩

theorem bit : CanBeDrawn fun _ => F2 := const F2

theorem bool : CanBeDrawn fun _ => Bool := const Bool

theorem fin (hm : PolyBounded m) : CanBeDrawn fun ℓ => Fin (m ℓ + 1) :=
  let ⟨e, short, _, known⟩ := exists_advice_with (e := fun _ => .nil) (.const _) hm
  ⟨inferInstance, inferInstance, e, short, .fin known, pspace_fin known.succ⟩

theorem prod : CanBeDrawn A → CanBeDrawn B → CanBeDrawn fun ℓ => A ℓ × B ℓ := by
  rintro ⟨_, _, e, short, draw, write⟩ ⟨_, _, e', short', draw', write'⟩
  have both : PTree (fun ℓ => .node (e ℓ) (e' ℓ)) fun ℓ => .node (e ℓ) (e' ℓ) := .self
  exact ⟨inferInstance, inferInstance, fun ℓ => .node (e ℓ) (e' ℓ), by simp only [Complexity.Tree.size]; fun_prop,
    (draw.pull id both.fst).prod (draw'.pull id both.snd), (write.pull id both.fst).prod (write'.pull id both.snd)⟩

theorem arrow (hm : PolyBounded m) : CanBeDrawn A → CanBeDrawn fun ℓ => Fin (m ℓ) → A ℓ := by
  rintro ⟨_, _, e, short, draw, write⟩
  obtain ⟨e', short, old, known⟩ := exists_advice_with short hm
  exact ⟨inferInstance, inferInstance, e', short, .arrow (.fin known) (draw.pull id old),
    .arrow (.fin known) (write.pull id old)⟩

theorem str (hm : PolyBounded m) : CanBeDrawn fun ℓ => Str (m ℓ) := bit.arrow hm

/-- Circuits of polynomial size draw from `A ℓ`, with error `2^(-m ℓ)`. They may be given more coins than they use. -/
theorem exists_circuits [∀ ℓ, Finite (A ℓ)] [∀ ℓ, Nonempty (A ℓ)] (h : CanBeDrawn A) (hm : PolyBounded m) :
    ∃ U, PolyBounded U ∧ ∀ ℓ, ∀ n ≥ U ℓ,
      ∃ f : Str n → A ℓ, HasCirc f (U ℓ) ∧ Close (1 / 2 ^ m ℓ) (law f) (unif (A ℓ)) := by
  obtain ⟨_, _, e₀, short, draw, write⟩ := h
  obtain ⟨e, short, old, precision⟩ := exists_advice_with short hm
  have polynomial {s : ℕ → ℕ} : PBound e s → PolyBounded s := fun ⟨c, le⟩ => .mono (by fun_prop) le
  obtain ⟨ρ, ⟨coins, g, few, time, drawn⟩, close⟩ := (PApprox.unif (X := A) (draw.pull id old)).exists_sample precision
  obtain ⟨size, small, circuit⟩ := PTime.hasCirc (f := g) time (.cube few) (write.pull id old)
  refine ⟨fun ℓ => coins ℓ + size ℓ, polynomial (few.pbound.add small), fun ℓ n enough => ?_⟩
  have le : coins ℓ ≤ n := Nat.le_of_add_right_le enough
  refine ⟨fun x => g ℓ fun i => x (i.castLE le), ((circuit ℓ).comp_proj (.pi fun _ => .apply _)).mono le_add_self, ?_⟩
  rw [law_comp (law_coordinates (Fin.castLE_injective le)) (g ℓ), ← drawn]
  exact close ℓ

end CanBeDrawn
end WalkingOut
