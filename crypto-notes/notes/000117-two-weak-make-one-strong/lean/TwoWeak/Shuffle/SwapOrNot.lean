import TwoWeak.Definitions.Groups
import TwoWeak.Shuffle.Degree

/-!
# The swap-or-not shuffle

The paper uses the Thorp shuffle, whose mixing time is a deep theorem of Morris. We use the swap-or-not shuffle of Hoang, Morris
and Rogaway, which has the two properties that the paper needs: an evaluation reads few coins, and translating the coins changes
the shuffle only by offsets.
-/

noncomputable section
namespace TwoWeak.Shuffle
open Equiv Shared.Quantum
variable {n : ℕ}

@[simp] theorem add_add_cancel (x K : Block n) : x + K + K = x := funext fun i => show (x i ^^ K i ^^ K i) = x i by simp

/-- One round in the direction `K`. Each position has a coin, and the cards at `x` and `x + K` are swapped if their coins
differ. (The original shuffle reads the coin at the larger position, but translations do not respect that choice.) -/
def swapOrNot (K : Block n) (F : Block n → Bool) : Perm (Block n) :=
  Function.Involutive.toPerm (fun x => if F x = F (x + K) then x else x + K) fun x => by
    by_cases same : F x = F (x + K)
    · simp only [ite_eq_left same]
    · simp only [ite_eq_right same, add_add_cancel, ite_eq_right (Ne.symm same)]

theorem swapOrNot_apply (K : Block n) (F : Block n → Bool) (x : Block n) :
    swapOrNot K F x = if F x = F (x + K) then x else x + K := rfl

/-- Turning over one coin exchanges the two cards of its pair. -/
theorem swapOrNot_turn (K : Block n) (F : Block n → Bool) (z : Block n) :
    swapOrNot K (fun x => F x ^^ decide (x = z)) = swapOrNot K F * swap z (z + K) := by
  refine Equiv.ext fun x => ?_
  obtain rfl | nonzero := eq_or_ne K 0
  · simp [swapOrNot_apply]
  obtain rfl | first := eq_or_ne x z
  · cases h : F x <;> cases h' : F (x + K) <;> simp [swapOrNot_apply, h, h', nonzero]
  obtain rfl | second := eq_or_ne x (z + K)
  · cases h : F z <;> cases h' : F (z + K) <;> simp [swapOrNot_apply, h, h', nonzero]
  · have third : x + K ≠ z := fun e => second (by rw [← e, add_add_cancel])
    simp [swapOrNot_apply, swap_apply_of_ne_of_ne first second, first, third]

/-- The shuffle whose round `j` has the direction `K j` and the coins `F j`. -/
def shuffle : {R : ℕ} → (K : Fin R → Block n) → (F : Fin R → Block n → Bool) → Perm (Block n)
  | 0, _, _ => 1
  | _ + 1, K, F => shuffle (Fin.tail K) (Fin.tail F) * swapOrNot (K 0) (F 0)

/-- Translating all the coins changes the shuffle only by an offset at each end. -/
theorem shuffle_translate (u : Block n) : ∀ {R : ℕ} (K : Fin R → Block n) (F : Fin R → Block n → Bool) (x : Block n),
    shuffle K (fun j z => F j (z + u)) x + u = shuffle K F (x + u)
  | 0, _, _, _ => rfl
  | _ + 1, K, F, x => by
    refine (shuffle_translate u (Fin.tail K) (Fin.tail F) _).trans (congrArg (shuffle (Fin.tail K) (Fin.tail F)) ?_)
    change (if F 0 (x + u) = F 0 (x + K 0 + u) then x else x + K 0) + u =
      if F 0 (x + u) = F 0 (x + u + K 0) then x + u else x + u + K 0
    rw [add_right_comm x u]
    split_ifs <;> rfl

/-- An evaluation reads two coins in each round. -/
theorem degreeIn_shuffle_apply {X : Type} (φ : Block n → ℝ) : ∀ {R : ℕ} (K : Fin R → Block n) (coin : Fin R → Block n → X) (x),
    DegreeIn (fun c : X → Bool => c) (2 * R) fun c => φ (shuffle K (fun j z => c (coin j z)) x)
  | 0, _, _, x => .const (φ x)
  | R + 1, K, coin, x => by
    classical
    have first (y : Block n) : DegreeIn (fun c : X → Bool => c) 2 fun c =>
        if swapOrNot (K 0) (fun z => c (coin 0 z)) x = y then (1 : ℝ) else 0 :=
      .reads {coin 0 x, coin 0 (x + K 0)} (Finset.card_insert_le _ _) fun c c' same => by
        have here : c (coin 0 x) = c' (coin 0 x) := same _ (by simp)
        have there : c (coin 0 (x + K 0)) = c' (coin 0 (x + K 0)) := same _ (by simp)
        exact if_congr (by simp only [swapOrNot_apply, here, there]) rfl rfl
    refine (DegreeIn.sum (s := .univ) fun y _ => (degreeIn_shuffle_apply φ (Fin.tail K) (Fin.tail coin) y).mul (first y)).congr
      fun c => ?_
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl

/-- A polynomial in the table of the shuffle is a polynomial in its coins. -/
theorem degreeIn_shuffle {X : Type} {R d : ℕ} {f : Perm (Block n) → ℝ} (degree : DegreeIn (fun π : Perm (Block n) => ⇑π) d f)
    (K : Fin R → Block n) (coin : Fin R → Block n → X) :
    DegreeIn (fun c : X → Bool => c) (d * (2 * R)) fun c => f (shuffle K fun j z => c (coin j z)) :=
  degreeIn_substitute degree fun x y => degreeIn_shuffle_apply (fun z => if z = y then 1 else 0) K coin x

end TwoWeak.Shuffle
