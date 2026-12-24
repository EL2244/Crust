import CircuitBounds.Generators.FastConvolution
/-!
# Multiplication in an extension field

An element of `K[γ]` has its usual coordinates, and *dual* coordinates: the top coordinates of its products with the
powers of `γ`. A product of two elements, and the change from either kind of coordinates to the other, are all given by
Hankel matrices. So one multiplication takes four Hankel products, whatever the minimal polynomial of `γ` is.
-/
noncomputable section
namespace CircuitBounds.Generators
open Finset
variable {Ω K L : Type} [Field K] [Field L] [Algebra K L] (pb : PowerBasis K L)

/-! ## Coordinates -/

/-- The coefficient of `γ ^ i`. -/
def coord (i : ℕ) : L →ₗ[K] K := if lt : i < pb.dim then pb.basis.coord ⟨i, lt⟩ else 0

def dual (w : L) (k : ℕ) : K := coord pb (pb.dim - 1) (w * pb.gen ^ k)

theorem coord_pow {j : ℕ} (lt : j < pb.dim) (i : ℕ) : coord pb i (pb.gen ^ j) = if i = j then 1 else 0 := by
  rw [coord, ← pb.basis_eq_pow ⟨j, lt⟩]
  split
  · simp [Finsupp.single_apply, eq_comm, -PowerBasis.coe_basis]
  · exact (ite_eq_right (by omega)).symm

theorem sum_coord (w : L) : ∑ i ∈ range pb.dim, coord pb i w • pb.gen ^ i = w := by
  rw [sum_range]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (pb.basis.sum_repr w)
  rw [coord, dite_eq_left i.isLt, pb.basis_eq_pow]
  rfl

theorem coeff_minpoly (i : ℕ) :
    (minpoly K pb.gen).coeff i = (if i = pb.dim then 1 else 0) - coord pb i (pb.gen ^ pb.dim) := by
  rw [← pb.minpolyGen_eq, ← pb.basis.sum_repr (pb.gen ^ pb.dim)]
  simp [PowerBasis.minpolyGen, coord_pow pb (Fin.isLt _)]

/-- Multiplication by `γ` is one step of a feedback shift register. -/
theorem coord_mul_gen (w : L) (i : ℕ) :
    coord pb (i + 1) (w * pb.gen) = coord pb i w - coord pb (pb.dim - 1) w * (minpoly K pb.gen).coeff (i + 1) := by
  rw [← sum_coord pb w, sum_mul, map_sum, map_sum, map_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun j mem => ?_
  have lt := mem_range.1 mem
  simp only [smul_mul_assoc, map_smul, ← pow_succ, coord_pow pb lt, smul_eq_mul]
  obtain top | below : j + 1 = pb.dim ∨ j + 1 < pb.dim := by omega
  · simp only [coeff_minpoly, ← top, Nat.add_sub_cancel, ite_true, Nat.add_right_cancel_iff]
    ring
  · simp [coord_pow pb below, show pb.dim - 1 ≠ j by omega]

/-- The minimal polynomial leads from the dual coordinates back to the usual ones. -/
theorem coord_eq_sum_dual (w : L) (i : ℕ) :
    coord pb i w = ∑ k ∈ range pb.dim, dual pb w k * (minpoly K pb.gen).coeff (k + i + 1) := by
  have steps (r : ℕ) : coord pb i w =
      coord pb (r + i) (w * pb.gen ^ r) + ∑ k ∈ range r, dual pb w k * (minpoly K pb.gen).coeff (k + i + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [ih, sum_range_succ, pow_succ, ← mul_assoc, Nat.add_right_comm r 1, coord_mul_gen, dual]
      ring
  rw [steps pb.dim, coord, dite_eq_right (by omega), LinearMap.zero_apply, zero_add]

theorem dual_mul (w z : L) (k : ℕ) : dual pb (w * z) k = ∑ i ∈ range pb.dim, coord pb i w * dual pb z (i + k) := by
  conv_lhs => rw [dual, ← sum_coord pb w, sum_mul, sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, dual, pow_add, mul_comm _ z, mul_assoc]

/-! ## Circuits -/

/-- The coordinates of an element, as wires. -/
abbrev coords (w : Ω → L) : Set (Ω → K) := entries pb.dim fun ω i => coord pb i (w ω)

/-- Its dual coordinates, as wires. -/
abbrev duals (w : Ω → L) : Set (Ω → K) := entries pb.dim fun ω => dual pb (w ω)

variable {pb} {A : Set (Ω → K)} {d cost : ℕ} {w z : Ω → L}

theorem MultipliesHankel.duals_mul (h : MultipliesHankel K d pb.dim cost) (hw : coords pb w ⊆ A)
    (hz : ∀ k < 2 * pb.dim, Reads A 1 fun ω => dual pb (z ω) k) : Builds (Gate d) A cost (duals pb fun ω => w ω * z ω) := by
  simpa only [← dual_mul] using h _ (fun ω => dual pb (z ω)) hw hz

theorem MultipliesHankel.to_duals (h : MultipliesHankel K d pb.dim cost) (hw : coords pb w ⊆ A) :
    Builds (Gate d) A cost (duals pb w) := by
  simpa only [mul_one] using h.duals_mul (z := fun _ => 1) hw fun _ _ => .const _

theorem MultipliesHankel.to_coords (h : MultipliesHankel K d pb.dim cost) (hw : duals pb w ⊆ A) :
    Builds (Gate d) A cost (coords pb w) := by
  simpa only [← coord_eq_sum_dual] using h _ (fun _ k => (minpoly K pb.gen).coeff (k + 1)) hw fun _ _ => .const _

/-- **One multiplication takes four Hankel products.** -/
theorem MultipliesHankel.mul (h : MultipliesHankel K d pb.dim cost) (hw : coords pb w ⊆ A) (hz : coords pb z ⊆ A) :
    Builds (Gate d) A (4 * cost) (coords pb fun ω => w ω * z ω) := by
  -- The matrix of z consists of twice as many dual coordinates as usual.
  have matrix := (h.to_duals hz).union (h.duals_mul (z := fun _ => pb.gen ^ pb.dim) hz fun _ _ => .const _)
  refine (matrix.bind fun S old known =>
    (h.duals_mul (z := z) (hw.trans old) fun k lt => ?_).bind fun _ _ => h.to_coords).le (by omega)
  rw [Set.union_subset_iff] at known
  obtain low | high := lt_or_ge k pb.dim
  · exact .entry known.1 low
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le high
    exact (Reads.entry known.2 (i := k) (by omega)).map id fun ω => by rw [id, dual, dual, pow_add, mul_assoc]

theorem build_add (fanIn : 2 ≤ d) (hw : coords pb w ⊆ A) (hz : coords pb z ⊆ A) :
    Builds (Gate d) A pb.dim (coords pb fun ω => w ω + z ω) :=
  layer fanIn fun _ lt => ((Reads.entry hw lt).map₂ (.entry hz lt) (· + ·)).map id fun _ => map_add ..

/-- A geometric series with `2 ^ l` terms takes `2 l` multiplications, since each squaring doubles its length. -/
theorem MultipliesHankel.geometric (h : MultipliesHankel K d pb.dim cost) (fanIn : 2 ≤ d) (hw : coords pb w ⊆ A)
    (hz : coords pb z ⊆ A) (l : ℕ) :
    Builds (Gate d) A (l * (8 * cost + pb.dim)) (coords pb fun ω => w ω * ∑ j ∈ range (2 ^ l), z ω ^ j) := by
  refine (Builds.iterate (fun t => coords pb (fun ω => w ω * ∑ j ∈ range (2 ^ t), z ω ^ j) ∪ coords pb (z · ^ 2 ^ t))
    l (by simpa using Set.union_subset hw hz) fun t _ S _ known => ?_).subset Set.subset_union_left
  obtain ⟨series, power⟩ := Set.union_subset_iff.1 known
  have longer := (h.mul series power).bind fun _ old product => build_add fanIn (series.trans old) product
  have both := (longer.union (h.mul power power)).le (b := 8 * cost + pb.dim) (by omega)
  have doubled (ω) : w ω * ∑ j ∈ range (2 ^ t + 2 ^ t), z ω ^ j =
      w ω * ∑ j ∈ range (2 ^ t), z ω ^ j + (w ω * ∑ j ∈ range (2 ^ t), z ω ^ j) * z ω ^ 2 ^ t := by
    simp only [sum_range_add, pow_add, ← mul_sum]
    ring
  simpa only [Nat.two_pow_succ t, doubled, pow_add (z _)] using both

end CircuitBounds.Generators
