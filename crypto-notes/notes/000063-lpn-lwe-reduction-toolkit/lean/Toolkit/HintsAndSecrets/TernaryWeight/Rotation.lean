import Toolkit.HintsAndSecrets.TernaryWeight.SignedShuffle
/-!
# From binary vectors to ternary vectors of fixed weight

Map each pair of bits by `(a, b) ↦ (a + b - 1, a - b)` and each single bit by `a ↦ 2 a - 1`, and append zeros. Every pair and
every single bit yields exactly one nonzero entry, which is `±1`. If `2` is a unit, the linear part has a left inverse.
-/
namespace Toolkit.TernaryWeight
noncomputable section
open Matrix
open Fintype (card)
variable {R : Type} [CommRing R]

section
variable {Pairs Singles Zeros : Type}

/-- The places of the binary vector: the first entries of the pairs, their second entries, and the single entries. -/
abbrev Places (Pairs Singles : Type) := (Pairs ⊕ Pairs) ⊕ Singles

/-- The linear part of the map. -/
def rotate (x : Places Pairs Singles → R) : Places Pairs Singles ⊕ Zeros → R
  | .inl (.inl (.inl i)) => x (.inl (.inl i)) + x (.inl (.inr i))
  | .inl (.inl (.inr i)) => x (.inl (.inl i)) - x (.inl (.inr i))
  | .inl (.inr i) => 2 * x (.inr i)
  | .inr _ => 0

/-- Its constant part. -/
def shift : Places Pairs Singles ⊕ Zeros → R := Sum.elim (Sum.elim (Sum.elim (-1) 0) (-1)) 0

/-- Twice a left inverse of the linear part. -/
def rotateBack (y : Places Pairs Singles ⊕ Zeros → R) : Places Pairs Singles → R
  | .inl (.inl i) => y (.inl (.inl (.inl i))) + y (.inl (.inl (.inr i)))
  | .inl (.inr i) => y (.inl (.inl (.inl i))) - y (.inl (.inl (.inr i)))
  | .inr i => y (.inl (.inr i))

theorem rotate_linear : IsLinearMap R (rotate : _ → Places Pairs Singles ⊕ Zeros → R) where
  map_add x y := by ext (((i | i) | i) | i) <;> simp only [rotate, Pi.add_apply] <;> ring
  map_smul a x := by ext (((i | i) | i) | i) <;> simp only [rotate, Pi.smul_apply, smul_eq_mul] <;> ring

theorem rotateBack_linear : IsLinearMap R (rotateBack : (Places Pairs Singles ⊕ Zeros → R) → _) where
  map_add x y := by ext ((i | i) | i) <;> simp only [rotateBack, Pi.add_apply] <;> ring
  map_smul a x := by ext ((i | i) | i) <;> simp only [rotateBack, Pi.smul_apply, smul_eq_mul] <;> ring

theorem rotateBack_rotate (x : Places Pairs Singles → R) : rotateBack (rotate (Zeros := Zeros) x) = (2 : R) • x := by
  ext ((i | i) | i) <;> simp [rotate, rotateBack, two_mul]

/-- The image of a binary vector has one entry `±1` for each pair and each single entry. -/
theorem rotate_ternary [Nontrivial R] [DecidableEq R] [Fintype Pairs] [Fintype Singles] [Fintype Zeros]
    {x : Places Pairs Singles → R} (binary : IsBinary x) :
    IsTernary (card Pairs + card Singles) (rotate (Zeros := Zeros) x + shift) := by
  generalize image : rotate (Zeros := Zeros) x + shift = y
  have pair (i : Pairs) : y (.inl (.inl (.inl i))) = 0 ∧ IsSign (y (.inl (.inl (.inr i))))
      ∨ IsSign (y (.inl (.inl (.inl i)))) ∧ y (.inl (.inl (.inr i))) = 0 := by
    rcases binary (.inl (.inl i)) with a | a <;> rcases binary (.inl (.inr i)) with b | b <;>
      simp [← image, rotate, shift, IsSign, a, b]
  have single (i : Singles) : IsSign (y (.inl (.inr i))) := by
    rcases binary (.inr i) with a | a <;> norm_num [← image, rotate, shift, IsSign, a]
  have zero (i : Zeros) : y (.inr i) = 0 := by simp [← image, rotate, shift]
  have nonzero {u : R} (sign : IsSign u) : u ≠ 0 := by rcases sign with rfl | rfl <;> simp
  constructor
  · rintro (((i | i) | i) | i)
    exacts [(pair i).imp And.left And.left, (pair i).symm.imp And.right And.right, .inr (single i), .inl (zero i)]
  · have one_of_pair (i : Pairs) :
        ((if y (.inl (.inl (.inl i))) = 0 then 0 else 1) + if y (.inl (.inl (.inr i))) = 0 then 0 else 1) = 1 := by
      rcases pair i with ⟨a, b⟩ | ⟨b, a⟩ <;> simp [a, nonzero b]
    simp only [hammingNorm_eq_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, one_of_pair, nonzero (single _), zero]
    simp

end

/-- The same map as a matrix and a vector, with `k - h` pairs, `2 h - k` single entries and `n - k` zeros. -/
theorem exists_rotation [Nontrivial R] [DecidableEq R] {k n h : ℕ} (two : IsUnit (2 : R))
    (hk : h ≤ k) (kh : k ≤ 2 * h) (kn : k ≤ n) :
    ∃ (M : Matrix (Fin n) (Fin k) R) (L : Matrix (Fin k) (Fin n) R) (v : Fin n → R),
      L * M = 1 ∧ ∀ x, IsBinary x → IsTernary h (M *ᵥ x + v) := by
  obtain ⟨half, unit⟩ := two.exists_left_inv
  let old : Places (Fin (k - h)) (Fin (2 * h - k)) ≃ Fin k := Fintype.equivOfCardEq (by simp; omega)
  let new : Fin n ≃ Places (Fin (k - h)) (Fin (2 * h - k)) ⊕ Fin (n - k) := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨LinearMap.toMatrix' (LinearMap.funLeft R R new ∘ₗ rotate_linear.mk' _ ∘ₗ LinearMap.funLeft R R old),
    LinearMap.toMatrix' (half • LinearMap.funLeft R R old.symm ∘ₗ rotateBack_linear.mk' _ ∘ₗ LinearMap.funLeft R R new.symm),
    shift ∘ new, ?_, fun x binary => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    refine congrArg _ (LinearMap.ext fun x => funext fun j => ?_)
    show half * rotateBack ((rotate (x ∘ old) ∘ new) ∘ new.symm) (old.symm j) = x j
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, rotateBack_rotate]
    simp [← mul_assoc, unit]
  · have image := rotate_ternary (Zeros := Fin (n - k)) (x := x ∘ old) fun _ => binary _
    rw [LinearMap.toMatrix'_mulVec]
    exact ⟨fun j => image.1 (new j), ((hammingNorm_comp_equiv new _).trans image.2).trans (by simp; omega)⟩

end
end Toolkit.TernaryWeight
