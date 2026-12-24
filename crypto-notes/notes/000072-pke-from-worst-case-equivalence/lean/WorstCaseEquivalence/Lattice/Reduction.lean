import WorstCaseEquivalence.Background.IntegerMatrices
import WorstCaseEquivalence.Lattice.Components

/-! Reducing rational numbers and matrices modulo `q`. This respects every operation that does not divide by a multiple of `q`. -/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix

variable {n q : ℕ} [Fact q.Prime] {G : Subgroup (Perm (Fin n))}

/-- The denominator of `x` is prime to `q`, and `y` is its value modulo `q`. -/
def IsResidue (x : ℚ) (y : 𝔽 q) : Prop := (x.den : 𝔽 q) ≠ 0 ∧ (x : 𝔽 q) = y

namespace IsResidue
variable {x x' : ℚ} {y y' : 𝔽 q}

protected theorem intCast (a : ℤ) : IsResidue a (a : 𝔽 q) := by simp [IsResidue]
protected theorem natCast (a : ℕ) : IsResidue a (a : 𝔽 q) := by simp [IsResidue]
protected theorem zero : IsResidue 0 (0 : 𝔽 q) := by simp [IsResidue]

theorem inv_natCast {a : ℕ} (h : (a : 𝔽 q) ≠ 0) : IsResidue (a : ℚ)⁻¹ (a : 𝔽 q)⁻¹ := by
  simp [IsResidue, h, show a ≠ 0 by rintro rfl; simp at h]

protected theorem add : IsResidue x y → IsResidue x' y' → IsResidue (x + x') (y + y')
  | ⟨ne, h⟩, ⟨ne', h'⟩ => ⟨ne_zero_of_dvd_ne_zero (by simp [ne, ne']) (Nat.cast_dvd_cast (x.add_den_dvd x')),
    by rw [Rat.cast_add_of_ne_zero ne ne', h, h']⟩

protected theorem mul : IsResidue x y → IsResidue x' y' → IsResidue (x * x') (y * y')
  | ⟨ne, h⟩, ⟨ne', h'⟩ => ⟨ne_zero_of_dvd_ne_zero (by simp [ne, ne']) (Nat.cast_dvd_cast (x.mul_den_dvd x')),
    by rw [Rat.cast_mul_of_ne_zero ne ne', h, h']⟩

protected theorem sum {ι : Type} (s : Finset ι) {x : ι → ℚ} {y : ι → 𝔽 q} (h : ∀ i, IsResidue (x i) (y i)) :
    IsResidue (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

end IsResidue

/-- The rational matrix `X` is `Y` modulo `q`. -/
def IsReduction (X : Square ℚ n) (Y : Square (𝔽 q) n) : Prop := ∀ i j, IsResidue (X i j) (Y i j)

variable (q) in
/-- The denominators of `X` are prime to `q`. -/
def Reducible (X : Square ℚ n) : Prop := ∀ i j, ((X i j).den : 𝔽 q) ≠ 0

theorem castMatrix_permMatrix {R : Type} [CommRing R] (g : Perm (Fin n)) : castMatrix R (permMatrix ℤ g) = permMatrix R g :=
  permMatrix_map (Int.castRingHom R) g

variable {X X' : Square ℚ n} {Y Y' : Square (𝔽 q) n}

namespace IsReduction

theorem reducible (h : IsReduction X Y) : Reducible q X := fun i j => (h i j).1
theorem reduce_eq (h : IsReduction X Y) : reduce q X = Y := Matrix.ext fun i j => (h i j).2

/-- An identity between rational matrices holds modulo `q`. -/
theorem transfer (h : IsReduction X Y) (h' : IsReduction X' Y') (eq : X = X') : Y = Y' := by rw [← h.reduce_eq, eq, h'.reduce_eq]

theorem cast (Z : Square ℤ n) : IsReduction (castMatrix ℚ Z) (castMatrix (𝔽 q) Z) := fun _ _ => .intCast _

theorem perm (g : Perm (Fin n)) : IsReduction (permMatrix ℚ g) (permMatrix (𝔽 q) g) := by
  simpa only [castMatrix_permMatrix] using cast (q := q) (permMatrix ℤ g)

protected theorem zero : IsReduction (0 : Square ℚ n) (0 : Square (𝔽 q) n) := fun _ _ => .zero

protected theorem add (h : IsReduction X Y) (h' : IsReduction X' Y') : IsReduction (X + X') (Y + Y') :=
  fun i j => (h i j).add (h' i j)

protected theorem mul (h : IsReduction X Y) (h' : IsReduction X' Y') : IsReduction (X * X') (Y * Y') :=
  fun i j => IsResidue.sum Finset.univ fun k => (h i k).mul (h' k j)

protected theorem smul {x : ℚ} {y : 𝔽 q} (hx : IsResidue x y) (h : IsReduction X Y) : IsReduction (x • X) (y • Y) :=
  fun i j => hx.mul (h i j)

protected theorem trace (h : IsReduction X Y) : IsResidue X.trace Y.trace := IsResidue.sum Finset.univ fun i => h i i

theorem average (hq : n < q) {f : Perm (Fin n) → Square ℚ n} {f' : Perm (Fin n) → Square (𝔽 q) n}
    (h : ∀ g ∈ G, IsReduction (f g) (f' g)) : IsReduction (groupAverage ℚ G f) (groupAverage (𝔽 q) G f') :=
  .smul (.inv_natCast ((charAbove_of_lt hq).card_ne_zero G)) fun i j => by
    simp only [Matrix.sum_apply]
    exact .sum _ fun g => h g.1 g.2 i j

protected theorem classAverage (hq : n < q) (h : IsReduction X Y) : IsReduction (classAverage G X) (classAverage G Y) :=
  average hq fun _ _ => ((perm _).mul h).mul (perm _)

end IsReduction

theorem Reducible.isReduction (h : Reducible q X) : IsReduction X (reduce q X) :=
  fun i j => ⟨h i j, rfl⟩

theorem Reducible.add (h : Reducible q X) (h' : Reducible q X') : Reducible q (X + X') :=
  (h.isReduction.add h'.isReduction).reducible

theorem Reducible.mul (h : Reducible q X) (h' : Reducible q X') : Reducible q (X * X') :=
  (h.isReduction.mul h'.isReduction).reducible

theorem reduce_add (h : Reducible q X) (h' : Reducible q X') : reduce q (X + X') = reduce q X + reduce q X' :=
  (h.isReduction.add h'.isReduction).reduce_eq

theorem reduce_mul (h : Reducible q X) (h' : Reducible q X') : reduce q (X * X') = reduce q X * reduce q X' :=
  (h.isReduction.mul h'.isReduction).reduce_eq

@[simp] theorem reduce_zero : reduce q (0 : Square ℚ n) = 0 := IsReduction.zero.reduce_eq
@[simp] theorem reduce_one : reduce q (1 : Square ℚ n) = 1 := by
  simpa using (IsReduction.perm (q := q) (1 : Perm (Fin n))).reduce_eq

end WorstCaseEquivalence
