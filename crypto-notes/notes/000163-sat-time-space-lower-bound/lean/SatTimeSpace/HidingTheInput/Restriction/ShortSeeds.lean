import SatTimeSpace.Statements
import Shared.Algebra.Fields.Defs
import Shared.Algebra.Polynomial.Lagrange
/-!
# An S-wise independent family with short seeds (Section 8.1)

A seed is a polynomial of degree less than S over the field with 2^e elements, and h(i) is `k` bits of
its value at `i`. By interpolation, the values at S points determine the polynomial and are arbitrary.
-/
namespace SatTimeSpace
open Polynomial

/-- If the seeds are the pairs in `A × B`, then each first component has the same share of them. -/
theorem HiddenBits.card_fiber {Seed A B : Type} (split : Seed ≃ A × B) (a : A) :
    Nat.card {seed // (split seed).1 = a} * Nat.card A = Nat.card Seed := by
  have fiber : {seed // (split seed).1 = a} ≃ {a' // a' = a} × B :=
    (split.subtypeEquivOfSubtype (p := (·.1 = a))).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = a)))
  simp [Nat.card_congr fiber, Nat.card_congr split, mul_comm]

theorem short_seeds : ShortSeeds := by
  intro m k S e blocks positions
  rcases Nat.eq_zero_or_pos k with rfl | positive
  · exact ⟨fun _ _ => 0, fun _ values _ => by simp [eq_iff_true_of_subsingleton (α := Fin 1)]⟩
  let K := GaloisField 2 e
  have card : Fintype.card K = 2 ^ e := GaloisField.fintype_card 2 e (by omega)
  obtain ⟨point⟩ : Nonempty (Fin m ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa [card])
  have polynomial : (Fin (S * e) → Bool) ≃ degreeLT K S :=
    Fintype.equivOfCardEq (by rw [card_degreeLT, card, ← pow_mul, mul_comm]; simp)
  have digits : K ≃ Fin (2 ^ k) × Fin (2 ^ (e - k)) :=
    Fintype.equivOfCardEq (by simp [card, ← pow_add, positions])
  refine ⟨fun seed i => (digits ((polynomial seed).1.eval (point i))).1, fun points values size => ?_⟩
  obtain rfl : Fintype.card points = S := by simpa using size
  -- A seed is the same as the leading bits and the other bits of its values at the points.
  let split := polynomial.trans <|
    (degreeLTEvalEquiv (v := fun i : points => point i)
      (point.injective.comp Subtype.val_injective)).toEquiv.trans <|
    (Equiv.piCongrRight fun _ => digits).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← HiddenBits.card_fiber split fun i => values i]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun seed =>
      ⟨fun h => funext fun i => h i i.2, fun h i mem => congrFun h ⟨i, mem⟩⟩)
  · simp

end SatTimeSpace
