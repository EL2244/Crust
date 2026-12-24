import ThreeXors.Background.Library
import ThreeXors.Pads.Tree.SizesOfSegments

/-! # Sizes in the tree

Three inequalities that show that a tree fits on its coordinates, as in the proof of Theorem 18.14. They bound the
number of steps on a segment, the number of coordinates in all segments, and the number of columns that a segment
needs. -/

open scoped Classical

noncomputable section
namespace Pke.WeakPrfs.Lin
open Finset Pke.Keys

/-- Lemma 12.15(a). It bounds the number of steps on a segment, each of which picks t of the t y columns. -/
theorem choose_mul_le_four_mul_pow (t y : ℕ) (ht : 0 < t) : (t * y).choose t ≤ (4 * y) ^ t := by
  refine Nat.le_of_mul_le_mul_left ?_ t.factorial_pos
  calc _ = (t * y).descFactorial t := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ t ^ t * y ^ t := (Nat.descFactorial_le_pow _ _).trans_eq (mul_pow ..)
    _ ≤ (t + t).descFactorial t * y ^ t :=
      Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_sub_le_descFactorial (t + t) t))
    _ ≤ t.factorial * 2 ^ (t + t) * y ^ t := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      gcongr
      exact Nat.choose_le_two_pow _ _
    _ = _ := by rw [mul_pow, ← two_mul, pow_mul]; ring

/-- If the coefficients A, b and c of the recursion for the sizes of the segments are at most a fixed power of ω = 2^j,
then so is the combined size of the first r segments. -/
theorem size_of_segments_le (q e : ℕ) :
    ∀ r, ∃ E, ∀ j A b c, 0 < j → A ≤ 2 ^ (q * j) → b ≤ 2 ^ (q * j) → c ≤ 2 ^ (q * j) →
      total A b c e r ≤ 2 ^ (E * j)
  | 0 => ⟨0, fun _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
  | r + 1 => by
    have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
    obtain ⟨E, h⟩ := size_of_segments_le q e r
    refine ⟨q + (e + 1) * (2 * q + E + 1) + 2, fun j A b c hj hA hb hc => ?_⟩
    have hx := h j A b c hj hA hb hc
    rw [total]
    generalize total A b c e r = x at *
    -- The next segment has at most 2^v columns,
    obtain ⟨v, hv⟩ : ∃ v, v = (2 * q + E + 1) * j := ⟨_, rfl⟩
    have ev : v = q * j + (q * j + E * j + j) := by rw [hv]; ring
    have hy : A * (b + x) ≤ 2 ^ v := by
      rw [ev, pow_add]
      refine Nat.mul_le_mul hA ?_
      have := pow (show q * j ≤ q * j + E * j by omega)
      have := pow (show E * j ≤ q * j + E * j by omega)
      have := pow (show q * j + E * j + 1 ≤ q * j + E * j + j by omega)
      rw [pow_succ] at this; omega
    -- and its size is a fixed power of that.
    have h₁ : c * (A * (b + x)) ^ e ≤ 2 ^ (q * j + v * e) := by
      rw [pow_add, pow_mul 2 v]; exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hy e)
    -- Add it to the segments below.
    have e₁ : (q + (e + 1) * (2 * q + E + 1) + 2) * j = q * j + v * e + v + 2 * j := by rw [hv]; ring
    have := pow (show q * j + v * e ≤ q * j + v * e + v by omega)
    have := pow (show v ≤ q * j + v * e + v by omega)
    have := pow (show E * j ≤ q * j + v * e + v by omega)
    have := pow (show q * j + v * e + v + 2 ≤ q * j + v * e + v + 2 * j by omega)
    rw [pow_add _ _ 2] at this
    rw [e₁]; omega

/-- The number of columns that the identities at a node need (`Shape.Fits.wide`) is at most the number that the segment
has, if x ≤ t S coordinates lie in the segments below it. -/
theorem needed_columns_le {A g k w t x S : ℕ} (hg : 0 < g) (ht : 0 < t) (h : x ≤ t * S) :
    A * (w * t + 8 * (k * (w * t)) + g * x + g + t + 1) ≤ t * (A * g * (w * (8 * k + 1) + 3 + S)) :=
  calc _ ≤ A * (g * (w * t + 8 * (k * (w * t))) + g * (t * S) + g * t + g * t + g * t) := by
        gcongr
        exacts [Nat.le_mul_of_pos_left _ hg, Nat.le_mul_of_pos_right _ ht, Nat.le_mul_of_pos_left _ hg,
          Nat.mul_pos hg ht]
    _ = _ := by ring

end Pke.WeakPrfs.Lin
