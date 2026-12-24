import Mathlib
import Foundations.Bits.Strings
import Foundations.Circuit.Simulation
import Foundations.Math.Sizes

/-! # Sorting the addresses by a pointer (Lemma 9.3)

Sort the addresses by their pointers. The last e bits of an address's place in this order are the bits that the pointer
ignores. The other bits of the place are added to the pointer. Both summands increase along the order, so their sum
determines each of them. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Pke

namespace Sorting

def numbering (n : ℕ) : V n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)

/-- A string, read as a number. -/
def number {n : ℕ} (x : V n) : ℕ := numbering n x

/-- The string of a number modulo 2^n. -/
def string (n j : ℕ) : V n := (numbering n).symm ⟨j % 2 ^ n, Nat.mod_lt _ n.two_pow_pos⟩

theorem eq_of_number {n : ℕ} {x y : V n} (h : number x = number y) : x = y := (numbering n).injective (Fin.ext h)

theorem eq_of_string {n i j : ℕ} (h : string n i = string n j) : i % 2 ^ n = j % 2 ^ n :=
  congrArg Fin.val ((numbering n).symm.injective h)

variable {v e : ℕ} (π : V (v + e) → V v) {α β : V (v + e)}

/-- The address β with the pointer y comes before the address α with the pointer x. -/
abbrev Precedes (β α : V (v + e)) (y x : V v) : Prop := number y < number x ∨ number y = number x ∧ number β < number α

/-- The number of addresses before α. -/
def place (α : V (v + e)) : ℕ := #{β | Precedes β α (π β) (π α)}

/-- The new coordinates of α. -/
def coordinates (α : V (v + e)) : V (v + 1) × V e := (string _ (place π α / 2 ^ e + number (π α)), string _ (place π α))

theorem place_lt (h : Precedes β α (π β) (π α)) : place π β < place π α := by
  refine card_lt_card ⟨fun γ hγ => ?_, fun sub => ?_⟩
  · have := (mem_filter.1 hγ).2
    exact mem_filter.2 ⟨mem_univ _, by unfold Precedes at *; omega⟩
  · have := (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ β, h⟩))).2
    unfold Precedes at this
    omega

theorem summands_eq (h : (coordinates π α).1 = (coordinates π β).1) :
    number (π α) = number (π β) ∧ place π α / 2 ^ e = place π β / 2 ^ e := by
  have fits (α) : place π α / 2 ^ e + number (π α) < 2 ^ (v + 1) := by
    have : place π α < 2 ^ e * 2 ^ v := (card_lt_univ_of_notMem (x := α) (by simp [Precedes])).trans_eq (by simp [pow_add, mul_comm])
    have := Nat.div_lt_of_lt_mul this
    have : number (π α) < 2 ^ v := Fin.is_lt _
    rw [pow_succ]
    omega
  have increasing (α β) (lt : number (π β) < number (π α)) : place π β / 2 ^ e ≤ place π α / 2 ^ e :=
    Nat.div_le_div_right (place_lt π (.inl lt)).le
  have sums := eq_of_string h
  rw [Nat.mod_eq_of_lt (fits α), Nat.mod_eq_of_lt (fits β)] at sums
  have := increasing α β
  have := increasing β α
  omega

theorem pointer_eq (h : (coordinates π α).1 = (coordinates π β).1) : π α = π β := eq_of_number (summands_eq π h).1

theorem coordinates_injective : Function.Injective (coordinates π) := fun α β h => by
  obtain ⟨pointers, high⟩ := summands_eq π (congrArg Prod.fst h)
  have places : place π α = place π β := by
    rw [← Nat.div_add_mod (place π α) (2 ^ e), high, eq_of_string (congrArg Prod.snd h), Nat.div_add_mod]
  have := mt (place_lt π (α := α) (β := β)) (by omega)
  have := mt (place_lt π (α := β) (β := α)) (by omega)
  exact eq_of_number (by unfold Precedes at *; omega)

/-- The new coordinates are computed from the list of all pointers by a circuit of polynomial size. -/
theorem hasCirc_coordinates {Z : ℕ} (large : 64 ≤ Z) (few : 2 ^ (v + e) ≤ Z) (α : V (v + e)) :
    HasCirc (fun π : V (v + e) → V v => coordinates π α) (Z ^ 9) := by
  have compare : HasCirc (fun (π : V (v + e) → V v) β => if Precedes β α (π β) (π α) then (1 : F2) else 0) _ :=
    .pi_const fun β => (HasCirc.table fun p : V v × V v => if Precedes β α p.1 p.2 then (1 : F2) else 0).comp_proj
      (f := fun π : V (v + e) → V v => (π β, π α)) (by fun_prop)
  have count (φ : ℕ → F2) : HasCirc (fun π : V (v + e) → V v => φ (place π α)) _ :=
    ((HasThr.symm φ).hasCirc.comp compare).congr fun π => congrArg (φ #·) (filter_congr fun β _ => by
      by_cases h : Precedes β α (π β) (π α)
      · exact iff_of_true h (ite_eq_left h)
      · exact iff_of_false h fun one => zero_ne_one ((ite_eq_right h).symm.trans one))
  refine (HasCirc.cases (a := fun π : V (v + e) → V v => π α) (IsProj.hasCirc (s := 0) (by fun_prop))
    (f := fun x π => ((string _ (place π α / 2 ^ e + number x), string _ (place π α)) : V (v + 1) × V e))
    fun x => .of_bits fun j => count fun n => bit j ((string _ (n / 2 ^ e + number x), string _ n) : V (v + 1) × V e)).mono ?_
  have := (v + e).lt_two_pow_self
  have : v ≤ Z := by omega
  have : e ≤ Z := by omega
  have : 2 ^ v ≤ Z := (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)).trans few
  simp only [len_prod, len_fun, len_F2, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  monomial_bound large

end Sorting

/-- **Lemma 9.3.** If π drops e bits, then in suitable coordinates, with one more bit, it ignores e bits. -/
theorem exists_sorting {v e : ℕ} (π : V (v + e) → V v) :
    ∃ χ : V (v + e) → V (v + 1) × V e, Function.Injective χ ∧ ∀ α β, (χ α).1 = (χ β).1 → π α = π β :=
  ⟨Sorting.coordinates π, Sorting.coordinates_injective π, fun _ _ => Sorting.pointer_eq π⟩

end NearLinearGoldreich
