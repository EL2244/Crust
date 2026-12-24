import AddingPhases.Definitions.Circuits
import Shared.Complexity.Bits.Basic

/-!
# Registers and wiring

A register is a type, such as vectors or matrices over `F2`, whose elements are all the bit strings of some length. Rearranging
or dropping its bits is only a matter of wiring.
-/

noncomputable section
namespace AddingPhases
open Complexity Function

/-- A type whose elements are exactly the strings of its bits, with 0 for the string of zeros. -/
class Register (X : Type) : Type 1 where
  [toBits : Bits X]
  [toFintype : Fintype X]
  [toDecidableEq : DecidableEq X]
  [toZero : Zero X]
  bit_zero : ∀ i, bit i (0 : X) = 0
  bijective : Bijective fun (x : X) i => bit i x

attribute [reducible, instance 50] Register.toBits Register.toFintype Register.toDecidableEq Register.toZero

variable {X Y Z J J' : Type} [Register X] [Register Y] [Register Z] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']

variable (X) in
/-- An element as the string of its bits. -/
def bits : X ≃ (Idx X → F2) := .ofBijective _ Register.bijective

@[simp] theorem bit_bits_symm (b : Idx X → F2) (i : Idx X) : bit i ((bits X).symm b) = b i :=
  congrFun ((bits X).apply_symm_apply b) i

theorem eq_of_bit_eq {x y : X} (h : ∀ i, bit i x = bit i y) : x = y := (bits X).injective (funext h)

instance : Register F2 where
  bit_zero _ := rfl
  bijective := ⟨fun _ _ h => congrFun h (), fun b => ⟨b (), rfl⟩⟩

instance : Register Unit where
  toBits := inferInstance
  toZero := ⟨()⟩
  bit_zero i := i.elim
  bijective := ⟨fun _ _ _ => rfl, fun _ => ⟨(), funext fun i => i.elim⟩⟩

instance : Register (X × Y) where
  toBits := inferInstance
  bit_zero := by rintro (i | i) <;> exact Register.bit_zero i
  bijective := ⟨fun _ _ h => Prod.ext (eq_of_bit_eq fun i => congrFun h (.inl i)) (eq_of_bit_eq fun i => congrFun h (.inr i)),
    fun b => ⟨((bits X).symm (b ∘ .inl), (bits Y).symm (b ∘ .inr)), by funext i; cases i <;> exact bit_bits_symm ..⟩⟩

instance {X : J → Type} [∀ j, Register (X j)] : Register (∀ j, X j) where
  toBits := inferInstance
  bit_zero i := Register.bit_zero i.2
  bijective := ⟨fun _ _ h => funext fun j => eq_of_bit_eq fun i => congrFun h ⟨j, i⟩,
    fun b => ⟨fun j => (bits (X j)).symm (b ⟨j, ·⟩), funext fun i => bit_bits_symm _ i.2⟩⟩

instance : Register (Matrix J J' X) where
  toBits := inferInstance
  bit_zero := Register.bit_zero (X := J → J' → X)
  bijective := Register.bijective (X := J → J' → X)

theorem card_idx : Fintype.card (Idx X) = len X := Nat.card_eq_fintype_card.symm

theorem toQubits_bijective : Bijective (toQubits : X → Idx X → Bool) :=
  ⟨fun _ _ h => eq_of_bit_eq fun i => (by decide : ∀ a b : F2, decide (a = 1) = decide (b = 1) → a = b) _ _ (congrFun h i),
    fun z => ⟨(bits X).symm fun i => if z i then 1 else 0, funext fun i => by simp [toQubits]⟩⟩

@[simp] theorem toQubits_zero (i : Idx X) : toQubits (0 : X) i = false := by simp [toQubits, Register.bit_zero]

/-! ## Wiring -/

/-- Every bit of `f x` is a bit of `x`. If `f` is also onto, then no bit is used twice, and `f` takes no gates. -/
def Selects (f : X → Y) : Prop := ∀ j, ∃ i, ∀ x, bit j (f x) = bit i x

namespace Selects

protected theorem id : Selects fun x : X => x := fun j => ⟨j, fun _ => rfl⟩

theorem fst {f : X → Y × Z} (h : Selects f) : Selects fun x => (f x).1 := fun j => h (.inl j)

theorem snd {f : X → Y × Z} (h : Selects f) : Selects fun x => (f x).2 := fun j => h (.inr j)

theorem apply {Y : J → Type} [∀ j, Register (Y j)] {f : X → ∀ j, Y j} (h : Selects f) (j : J) : Selects fun x => f x j :=
  fun i => h ⟨j, i⟩

theorem row {f : X → Matrix J J' Y} (h : Selects f) (j : J) : Selects fun x => f x j := fun i => h ⟨j, i⟩

protected theorem bit {f : X → Y} (h : Selects f) (j : Idx Y) : Selects fun x => bit j (f x) := fun _ => h j

theorem unit (f : X → Unit) : Selects f := fun j => j.elim

theorem prod {f : X → Y × Z} (h₁ : Selects fun x => (f x).1) (h₂ : Selects fun x => (f x).2) : Selects f := Sum.rec h₁ h₂

theorem pi {Y : J → Type} [∀ j, Register (Y j)] {f : X → ∀ j, Y j} (h : ∀ j, Selects fun x => f x j) : Selects f :=
  fun i => h i.1 i.2

theorem matrix {f : X → Matrix J J' Y} (h : ∀ j, Selects fun x => f x j) : Selects f := fun i => h i.1 i.2

variable {f : X → Y}

theorem exists_embedding (h : Selects f) (onto : Surjective f) : ∃ w : Idx Y ↪ Idx X, ∀ j x, bit j (f x) = bit (w j) x := by
  choose w hw using h
  refine ⟨⟨w, fun j k e => ?_⟩, hw⟩
  obtain ⟨x, hx⟩ := onto ((bits Y).symm fun l => if j = l then 1 else 0)
  have same : bit k (f x) = bit j (f x) := by rw [hw, hw, e]
  simpa [hx] using same

theorem exists_equiv (h : Selects f) (bij : Bijective f) : ∃ w : Idx Y ≃ Idx X, ∀ x, toQubits (f x) = toQubits x ∘ w := by
  obtain ⟨w, hw⟩ := h.exists_embedding bij.2
  refine ⟨.ofBijective w ⟨w.injective, fun i => ?_⟩, fun x => funext fun j => congrArg (fun b => decide (b = 1)) (hw j x)⟩
  by_contra! unused
  have same : f ((bits X).symm fun l => if l = i then 1 else 0) = f 0 :=
    eq_of_bit_eq fun j => by simp [hw, unused, Register.bit_zero]
  simpa [Register.bit_zero] using congrArg (bit i) (bij.1 same)

/-- The bits that are not selected form a register. -/
theorem exists_rest (h : Selects f) (onto : Surjective f) :
    ∃ (W : Type) (_ : Register W) (join : Y × W → X), Selects join ∧ Bijective join ∧ ∀ z, f (join z) = z.1 := by
  classical
  obtain ⟨w, hw⟩ := h.exists_embedding onto
  let Rest := {i // i ∉ Set.range w} → F2
  let e : Idx (Y × Rest) ≃ Idx X :=
    ((Equiv.ofInjective w w.injective).sumCongr (Equiv.sigmaPUnit _)).trans (Equiv.sumCompl (· ∈ Set.range w))
  refine ⟨Rest, inferInstance, fun z => (bits X).symm fun i => bit (e.symm i) z, fun i => ⟨e.symm i, fun _ => bit_bits_symm ..⟩,
    ((bits _).trans ((e.arrowCongr (.refl F2)).trans (bits X).symm)).bijective, fun z => eq_of_bit_eq fun j => ?_⟩
  rw [hw, bit_bits_symm]
  exact congrArg (bit · z) (e.symm_apply_apply (.inl j))

end Selects

/-- Proves `Selects f`, for an `f` that builds tuples and functions out of components of its argument. -/
macro "selects" : tactic => `(tactic| (
  repeat' with_reducible first
    | exact Selects.unit _ | refine Selects.prod ?_ ?_ | refine Selects.matrix fun _ => ?_ | refine Selects.pi fun _ => ?_
  all_goals try dsimp only [Matrix.of_apply]
  repeat' with_reducible first
    | exact Selects.id | apply Selects.fst | apply Selects.snd | apply Selects.bit | apply Selects.row | apply Selects.apply))

/-- A bijection that only rearranges bits. -/
structure IsWiring (f : X → Y) : Prop where
  selects : Selects f
  bijective : Bijective f

theorem IsWiring.id : IsWiring fun x : X => x := ⟨.id, bijective_id⟩

/-- A wiring, given with its inverse. -/
theorem wiring (f : X → Y) (g : Y → X) (h : Selects f := by selects) (gf : ∀ x, g (f x) = x := by intro; rfl)
    (fg : ∀ y, f (g y) = y := by intro; rfl) : IsWiring f :=
  ⟨h, LeftInverse.injective gf, RightInverse.surjective fg⟩

end AddingPhases
