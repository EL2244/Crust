import KeysThatCompose.Counting.RunningTime.Parking
import Shared.Complexity.PolyTime.Search.Field

/-! # A field with enough colors, in which one can compute -/

noncomputable section
namespace KeysThatCompose.Counting
open Complexity

/-- The number of binary digits, where zero has one digit. -/
def bitLength (N : ℕ) : ℕ := N.log2 + 1

theorem lt_two_pow_bitLength (N : ℕ) : N < 2 ^ bitLength N := Nat.lt_log2_self

section
variable {α : Type} {e : α → Tree} {N : α → ℕ}

@[ptime] theorem ptime_bitLength (hN : PTime e N) : PTime e fun a => bitLength (N a) := hN.log2.succ

theorem ptime_two_pow_bitLength (hN : PTime e N) : PTime e fun a => 2 ^ bitLength (N a) :=
  ((PTime.const 2).powNat hN.log2 (hN.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge)).mulNat (.const 2)

end

theorem nonempty_extension : Nonempty (ComputedExtension enc (fun _ : ℕ => F2) bitLength) :=
  ComputedExtension.of_small (.const F2) (.const F2) (ptime_bitLength .self) (fun _ => Nat.succ_pos _)
    (ptime_two_pow_bitLength .self).pbound

def extension : ComputedExtension enc (fun _ : ℕ => F2) bitLength := Classical.choice nonempty_extension

/-- The smallest field of characteristic 2 with more than `size` elements. -/
def Color (size : ℕ) : Type := extension.L size

section
variable (size : ℕ)

instance : Field (Color size) := extension.field size
instance : Fintype (Color size) := extension.fintype size
instance : Algebra F2 (Color size) := extension.algebra size
instance : Coded (Color size) := extension.coded size
instance : DecidableEq (Color size) := Classical.decEq _

theorem lt_card_color : size < Fintype.card (Color size) :=
  (lt_two_pow_bitLength size).trans_eq (extension.card_eq size).symm

/-- All the elements of the field, starting with zero. -/
def allColors : List (Color size) := 0 :: sorted (Finset.univ.erase 0)

theorem allColors_distinct : Set.InjOn ((allColors size).getD · 0) (Set.Iic size) := by
  intro i (hi : i ≤ size) j (hj : j ≤ size) (eq : (allColors size).getD i 0 = (allColors size).getD j 0)
  have nodup : (allColors size).Nodup := List.nodup_cons.2 ⟨by simp, nodup_sorted _⟩
  have long : size < (allColors size).length := by
    have := lt_card_color size
    rw [allColors, List.length_cons, length_sorted, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rw [← List.getElem_eq_getD (h := hi.trans_lt long), ← List.getElem_eq_getD (h := hj.trans_lt long)] at eq
  exact nodup.getElem_inj_iff.1 eq

end

/-- Some coordinate of the element 1 is 1. -/
theorem exists_coordinate : ∃ θ : ∀ size, Color size →+ F2, (∀ size, θ size 1 = 1) ∧
    PTime (ext enc Color) fun p => θ p.1 p.2 := by
  have one : PTime enc fun size => extension.coordinates size 1 :=
    (extension.ptime_iff (φ := id)).1 extension.pfield.mul.one
  obtain ⟨i, hi, eq⟩ := PDec.exists_ptime (p := fun size i => extension.coordinates size 1 i = 1) one.listed
    (.eq one.unlam (.const 1)) fun size => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ((extension.coordinates size).map_ne_zero_iff.2 one_ne_zero)
      exact ⟨i, (F2.eq_zero_or_one _).resolve_left hi⟩
  exact ⟨fun size => .mk' (fun y => extension.coordinates size y (i size))
      fun y z => congrFun ((extension.coordinates size).map_add y z) _, eq,
    PTime.app _ _ ((extension.ptime_iff (φ := Sigma.fst)).1 .var) hi.weaken⟩

def palette (size : ℕ) : Palette (Color size) size where
  color i := (allColors size).getD i 0
  zero := rfl
  distinct := allColors_distinct size
  θ := exists_coordinate.choose size
  one := exists_coordinate.choose_spec.1 size

theorem listed_color : Listed enc Color :=
  extension.listed (.const F2) (ptime_bitLength .self) (ptime_two_pow_bitLength .self).pbound

theorem ppalette : PPalette enc palette := by
  have listed := listed_color
  have field : PField enc Color := extension.pfield
  have add := field.add
  exact ⟨listed, field, by dsimp only [palette, allColors]; ptime, exists_coordinate.choose_spec.2⟩

end KeysThatCompose.Counting
