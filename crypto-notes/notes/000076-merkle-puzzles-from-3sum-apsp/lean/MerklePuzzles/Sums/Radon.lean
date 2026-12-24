import MerklePuzzles.Sums.Triples

/-!
# Counting zero sums by a transform (Lemma 11.4)

The paper takes the Fourier transform of a list of points with a formal root of unity `Y`. Its coefficient of `Y ^ c` at
the frequency `u` is the number of points on the hyperplane `u · x = c`, and this file works with these numbers
directly. They are computed one coordinate at a time. The transform of a list of sums is the product of the transforms,
which for the coefficients is a convolution in `c`.
-/

namespace MerklePuzzles.Sums
open Finset Function

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] {h : ℕ}

/-- The number of points of the list `p` on the hyperplane `u · x = c`. -/
def transform (p : I → Fin h → F) (u : Fin h → F) (c : F) : ℕ := ∑ i, if u ⬝ᵥ p i = c then 1 else 0

/-! ## One coordinate at a time -/

/-- The transform in the first `t` coordinates. The other coordinates of `z` are still those of a point. -/
def stage (p : I → Fin h → F) (t : ℕ) (z : Fin h → F) (c : F) : ℕ :=
  ∑ i, if (∀ l : Fin h, t ≤ l → p i l = z l) ∧ (∑ l : Fin h, if l.val < t then z l * p i l else 0) = c then 1 else 0

omit [Fintype F] in
/-- At the start, each point is counted where it is. -/
theorem stage_zero (p : I → Fin h → F) (z : Fin h → F) (c : F) :
    stage p 0 z c = ∑ i, if (p i, (0 : F)) = (z, c) then 1 else 0 :=
  sum_congr rfl fun i _ => if_congr (by simp [funext_iff]) rfl rfl

omit [Fintype F] in
/-- At the end, all the coordinates are frequencies. -/
theorem stage_last (p : I → Fin h → F) (u : Fin h → F) (c : F) : stage p h u c = transform p u c :=
  sum_congr rfl fun i _ => if_congr
    ((and_iff_right fun (l : Fin h) (le : h ≤ l.val) => absurd l.2 (not_lt.2 le)).trans (by simp [dotProduct])) rfl rfl

omit [Fintype F] in
theorem stage_le (p : I → Fin h → F) (t : ℕ) (z : Fin h → F) (c : F) : stage p t z c ≤ Fintype.card I := by
  rw [stage, ← card_filter]
  exact card_le_univ _

/-- One step of the fast transform. -/
theorem stage_succ (p : I → Fin h → F) (t : Fin h) (z : Fin h → F) (c : F) :
    stage p (t + 1) z c = ∑ a, stage p t (update z t a) (c - z t * a) := by
  simp only [stage]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  -- A point contributes only to the term in which `a` is its coordinate `t`.
  rw [Fintype.sum_eq_single (p i t) fun a ne => ite_eq_right fun same => ne (by simpa using (same.1 t le_rfl).symm)]
  -- Its inner product with `z` gains the term of this coordinate.
  have split : (∑ l : Fin h, if l.val < t + 1 then z l * p i l else 0) =
      (∑ l : Fin h, if l.val < t then update z t (p i t) l * p i l else 0) + z t * p i t := by
    rw [← Fintype.sum_ite_eq' t fun l => z l * p i l, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by grind
  refine if_congr (and_congr (forall_congr' fun l => by grind) ?_) rfl rfl
  rw [split, eq_sub_iff_add_eq]

/-! ## Sums of points -/

/-- The transform of the list of all sums of a point of `p` and a point of `p'`. -/
theorem transform_add {I' : Type} [Fintype I'] (p : I → Fin h → F) (p' : I' → Fin h → F) (u : Fin h → F) (c : F) :
    transform (fun i : I × I' => p i.1 + p' i.2) u c = ∑ a, transform p u a * transform p' u (c - a) := by
  simp only [transform, sum_mul]
  rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset F))]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (u ⬝ᵥ p i) fun a ne => by rw [ite_eq_right ne.symm, zero_mul], ite_eq_left rfl, one_mul]
  exact sum_congr rfl fun i' _ => if_congr (by rw [dotProduct_add, eq_sub_iff_add_eq']) rfl rfl

variable {ν κ : ℕ}

/-- An entry of a table, together with its place, as one point. -/
def points (W : Table (Fin 3) (Fin ν → F) (Fin κ → F)) (t : Fin 3) (x : Fin ν → F) : Fin (ν + κ) → F :=
  Fin.append x (W (t, x))

omit [Fintype F] [DecidableEq F] in
/-- Three points add up to zero if both their places and their entries do. -/
theorem points_add_eq_zero (W : Table (Fin 3) (Fin ν → F) (Fin κ → F)) (x y z : Fin ν → F) :
    points W 0 x + points W 1 y + points W 2 z = 0 ↔ x + y + z = 0 ∧ W (0, x) + W (1, y) + W (2, z) = 0 := by
  simp [points, funext_iff, Fin.forall_fin_add]

/-- The triples of sum zero are the ways to add one point from each array and get zero. -/
theorem count_zeros_eq (W : Table (Fin 3) (Fin ν → F) (Fin κ → F)) :
    (∑ j, if (triples (Fin ν → F)).sum W j = 0 then 1 else 0) =
      ∑ x : ((Fin ν → F) × (Fin ν → F)) × (Fin ν → F),
        if points W 0 x.1.1 + points W 1 x.1.2 + points W 2 x.2 = 0 then 1 else 0 := by
  simp only [points_add_eq_zero, triples_sum]
  -- The first two places determine the third.
  refine Eq.symm ((Fintype.sum_prod_type _).trans (sum_congr rfl fun j _ => ?_))
  rw [Fintype.sum_eq_single (-(j.1 + j.2)) fun z ne => ite_eq_right fun h => ne (neg_eq_of_add_eq_zero_right h.1).symm]
  exact if_congr (and_iff_right (add_neg_cancel _)) rfl rfl

end MerklePuzzles.Sums
