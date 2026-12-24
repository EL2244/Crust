import LossyFunctions.Definitions
import Shared.Complexity.PolyTime
import Shared.Complexity.Bits.Binary
import Shared.Complexity.Bits.Strings
import Shared.Cryptography.Sampling

/-!
# Strings, numbers and regular functions
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Function

/-! ## Cutting and padding -/

theorem fit_apply {n m : ℕ} (x : Str n) (j : Fin m) : fit m x j = if h : j.val < n then x ⟨j, h⟩ else 0 := rfl
@[simp] theorem fit_self {n : ℕ} (x : Str n) : fit n x = x := resize_self x

/-- A detour through a length that loses nothing can be left out. -/
theorem fit_fit {n m l : ℕ} (h : n ≤ m ∨ l ≤ m) (x : Str n) : fit l (fit m x) = fit l x := by
  funext j
  have := j.2
  simp only [fit]
  split_ifs <;> first | rfl | omega

theorem fit_injective {n m : ℕ} (h : n ≤ m) : Injective (fit m : Str n → Str m) := resize_injective h

theorem law_fit {l m : ℕ} (le : l ≤ m) : law (fit l : Str m → Str l) = unif (Str l) :=
  (law_congr (Y := fun (x : Str m) j => x (Fin.castLE le j)) fun _ => funext fun _ => dite_eq_left _).trans
    (law_coordinates (Fin.castLE_injective le))

/-! ## Strings as numbers -/

section
variable {m : ℕ}

/-- The string that stands for a number, with the most significant bit first. -/
def ofNumber (m t : ℕ) : Str m := fun j => bin m t j.rev

theorem number_eq_num (x : Str m) : number x = num fun j : Fin m => x j.rev :=
  Fintype.sum_bijective Fin.rev Fin.rev_bijective _ _ fun j => by
    simp only [Fin.rev_rev, Fin.val_rev, Nat.sub_sub, add_comm]

theorem number_lt (x : Str m) : number x < 2 ^ m := by rw [number_eq_num]; exact num_lt _

@[simp] theorem ofNumber_number (x : Str m) : ofNumber m (number x) = x := by
  funext j
  simp [ofNumber, number_eq_num]

theorem number_ofNumber {t : ℕ} (h : t < 2 ^ m) : number (ofNumber m t) = t := by
  simpa [number_eq_num, ofNumber] using num_bin h

theorem number_injective : Injective (number : Str m → ℕ) := LeftInverse.injective ofNumber_number

universe u
variable {γ : Type u} {e : γ → Tree} {l n : γ → ℕ}

@[ptime] theorem btime_num {x : ∀ c, Fin (l c) → F2} (hl : PTime e l) (hx : PTime e x) :
    BTime e fun c => num (x c) := by
  unfold num
  polytime

@[polytime] theorem ptime_bin (hl : PTime e l) (hn : BTime e n) : PTime e fun c => bin (l c) (n c) := by
  unfold bin binDigit
  polytime

end

/-! ## Regular functions -/

theorem regular_one_iff {X Y : Type} {f : X → Y} : Regular 1 f ↔ Injective f := by
  simp only [Regular, Nat.card_eq_one_iff_unique]
  exact ⟨fun h x y e => congrArg Subtype.val (@Subsingleton.elim _ (h y).1 ⟨x, e⟩ ⟨y, rfl⟩),
    fun h x => ⟨⟨fun a b => Subtype.ext (h (a.2.trans b.2.symm))⟩, ⟨⟨x, rfl⟩⟩⟩⟩

theorem Regular.card_range_mul {X Y : Type} [Fintype X] {f : X → Y} {d : ℕ} (h : Regular d f) :
    Nat.card (Set.range f) * d = Fintype.card X := by
  classical
  have values : Nat.card (Set.range f) = (Finset.univ.image f).card := by
    rw [Nat.card_eq_card_toFinset, Set.toFinset_range]
  rw [values, ← Finset.card_univ, Finset.card_eq_sum_card_image f Finset.univ, Finset.sum_const_nat]
  intro y mem
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 mem
  rw [← h x, Nat.card_eq_fintype_card, Fintype.card_subtype]

end LossyFunctions
