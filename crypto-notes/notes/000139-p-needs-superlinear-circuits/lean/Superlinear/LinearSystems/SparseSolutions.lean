import Superlinear.LinearSystems.Sparsify

/-! # The sparse system contains the given one (Section 21.4, Step 1)

We read off the equations of the table in `Sparsify.lean`. In a solution, the copies at a vertex are equal, and the
partial sums add up the products along its edges. So the copies solve `C x = y`, and they determine everything else. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Classical

variable {E : ℕ → ℕ → Prop} {N g n i a : ℕ} {C : ℕ → ℕ → F2} {ξ y : ℕ → F2}

/-- From the number of an unknown we recover its vertex, its port and its kind `c`. -/
theorem port_parts (i : ℕ) (ha : a < g) (c : ℕ) {k : ℕ} (hk : k = 3 * (g * i + a) + c) (hc : c < 3 := by omega) :
    k / 3 / g = i ∧ k / 3 % g = a ∧ k % 3 = c := by
  obtain ⟨group, kind⟩ := div_mod_of_lt (g * i + a) hc
  rw [hk, group]
  exact ⟨(div_mod_of_lt i ha).1, (div_mod_of_lt i ha).2, kind⟩

/-- `ξ` solves the sparse system of size `n` that stands for `C x = y`, on the graph `E` with `N` vertices and degree
`g`. -/
structure SparseSolution (E : ℕ → ℕ → Prop) (N g n : ℕ) (C : ℕ → ℕ → F2) (ξ y : ℕ → F2) : Prop where
  graph : HasDegree E N g
  fits : 3 * (g * N) ≤ n
  solves : Solves n (addDiagonal (sparseEntry E N g) (sparseDiagonal E N g C)) ξ (sparseRhs N g y)

namespace SparseSolution
variable (S : SparseSolution E N g n C ξ y)
include S

theorem sumAt_lt (hi : i < N) (ha : a < g) : sumAt g i a < n :=
  (mul_add_lt (mul_add_lt hi ha) (by omega)).trans_le S.fits

theorem productAt_lt (hi : i < N) (ha : a < g) : productAt g i a < n := Nat.lt_of_succ_lt (S.sumAt_lt hi ha)

theorem copyAt_lt (hi : i < N) (ha : a < g) : copyAt g i a < n := Nat.lt_of_succ_lt (S.productAt_lt hi ha)

/-! ## The equations of a port -/

/-- The product is a coefficient times the copy. -/
theorem product_eq (hi : i < N) (ha : a < g) : ξ (productAt g i a) = C (neighbor E i a) i * ξ (copyAt g i a) := by
  have row := S.solves.equation (S.copyAt_lt hi ha)
  simp only [sparseEntry, sparseDiagonal, sparseRhs, port_parts i ha 0 (k := copyAt g i a) rfl, not_le.2 hi, ite_true,
    ite_false, zero_ne_one, false_and, and_false, sum_pick_mul (S.productAt_lt hi ha)] at row
  exact LinearBits.add_eq_zero.1 row

theorem copyRow_eq (hi : i < N) (ha : a < g) :
    ∑ k ∈ range n, copyRow g i a k * ξ k = if a + 1 = g then y i else 0 := by
  simpa only [sparseEntry, sparseDiagonal, sparseRhs, port_parts i ha 1 (k := productAt g i a) rfl, not_le.2 hi, hi,
    ite_true, ite_false, one_ne_zero, true_and, zero_mul, add_zero] using S.solves.equation (S.productAt_lt hi ha)

/-- Consecutive copies are equal. -/
theorem next_copy_eq (hi : i < N) (next : a + 1 < g) : ξ (copyAt g i (a + 1)) = ξ (copyAt g i a) := by
  have ha : a < g := by omega
  have row := S.copyRow_eq hi ha
  simp only [copyRow, ite_eq_right next.ne, add_mul, sum_add_distrib, sum_pick_mul (S.copyAt_lt hi ha),
    sum_pick_mul (S.copyAt_lt hi next)] at row
  exact (LinearBits.add_eq_zero.1 row).symm

/-- The last partial sum is the right-hand side. -/
theorem last_sum_eq (hi : i < N) (last : a + 1 = g) : ξ (sumAt g i a) = y i := by
  have ha : a < g := by omega
  simpa only [copyRow, ite_eq_left last, sum_pick_mul (S.sumAt_lt hi ha)] using S.copyRow_eq hi ha

/-- A partial sum is the one before it, plus the product at the other end of the edge. -/
theorem sum_eq (hi : i < N) (ha : a < g) : ξ (sumAt g i a) =
    (if a = 0 then 0 else ξ (sumAt g i (a - 1))) + ∑ j ∈ beyond E N i a, ξ (productAt g j (port E j i)) := by
  have previous : ∑ k ∈ range n, (if a = 0 then 0 else pick (sumAt g i (a - 1)) k) * ξ k =
      if a = 0 then 0 else ξ (sumAt g i (a - 1)) := by
    split_ifs
    · simp only [zero_mul, sum_const_zero]
    · exact sum_pick_mul (S.sumAt_lt hi (by omega)) ξ
  have across : ∑ k ∈ range n, (∑ j ∈ beyond E N i a, pick (productAt g j (port E j i)) k) * ξ k =
      ∑ j ∈ beyond E N i a, ξ (productAt g j (port E j i)) := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hj, edge, -⟩ := mem_beyond.1 hj
    exact sum_pick_mul (S.productAt_lt hj (S.graph.port_lt (S.graph.symm edge) hi)) ξ
  have row : ∑ k ∈ range n, sumRow E N g i a k * ξ k = 0 := by
    simpa only [sparseEntry, sparseDiagonal, sparseRhs, port_parts i ha 2 (k := sumAt g i a) rfl, not_le.2 hi,
      show 2 ≠ 0 by omega, show 2 ≠ 1 by omega, ite_false, false_and, and_false, zero_mul, add_zero]
      using S.solves.equation (S.sumAt_lt hi ha)
  simp only [sumRow, add_mul, sum_add_distrib, previous, across, sum_pick_mul (S.sumAt_lt hi ha), add_assoc] at row
  exact LinearBits.add_eq_zero.1 row

/-- The unknowns after the last vertex are zero. -/
theorem unused {k : ℕ} (hk : k < n) (late : N ≤ k / 3 / g) : ξ k = 0 := by
  simpa only [sparseEntry, sparseDiagonal, sparseRhs, late, not_lt.2 late, ite_true, ite_false, false_and, zero_mul,
    sum_const_zero, zero_add, one_mul] using S.solves.equation hk

/-! ## The values of the unknowns

The first copy at vertex `i`, which has the number `3 * g * i`, stands for `x i`. -/

theorem copies (hi : i < N) (ha : a < g) : ξ (copyAt g i a) = ξ (3 * g * i) := by
  induction a with
  | zero => rw [copyAt, add_zero, mul_assoc]
  | succ a ih => rw [S.next_copy_eq hi ha, ih (by omega)]

theorem partial_sums (hi : i < N) (ha : a < g) :
    ξ (sumAt g i a) = ∑ b ∈ range (a + 1), ∑ j ∈ beyond E N i b, C i j * ξ (3 * g * j) := by
  have products (b : ℕ) : ∀ j ∈ beyond E N i b, ξ (productAt g j (port E j i)) = C i j * ξ (3 * g * j) := fun j hj => by
    obtain ⟨hj, edge, -⟩ := mem_beyond.1 hj
    have enters := S.graph.port_lt (S.graph.symm edge) hi
    rw [S.product_eq hj enters, neighbor_port (S.graph.symm edge), S.copies hj enters]
  induction a with
  | zero => rw [S.sum_eq hi ha, ite_eq_left rfl, sum_congr rfl (products 0), sum_range_succ, sum_range_zero]
  | succ a ih =>
    rw [S.sum_eq hi ha, ite_eq_right (by omega), sum_congr rfl (products _), sum_range_succ _ (a + 1), ← ih (by omega),
      Nat.add_sub_cancel]

/-- The copies solve `C x = y`, since every nonzero entry of a row lies beyond exactly one port. -/
theorem solves_given (onGraph : ∀ i j, ¬E i j → C i j = 0) : Solves N C (fun i => ξ (3 * g * i)) y := fun i hi => by
  have last : g - 1 + 1 = g := Nat.sub_add_cancel S.graph.pos
  rw [← S.last_sum_eq hi last, S.partial_sums hi (by omega), last]
  simp only [beyond, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  by_cases edge : E i j
  · rw [sum_eq_single_of_mem (port E i j) (mem_range.2 (S.graph.port_lt edge (mem_range.1 hj)))
      fun b _ ne => ite_eq_right fun h => ne h.2.symm, ite_eq_left ⟨edge, rfl⟩]
  · simp [onGraph i j edge]

/-- If `x` is zero, then so are all copies, products and sums. -/
theorem vanishes (zero : ∀ i < N, ξ (3 * g * i) = 0) {k : ℕ} (hk : k < n) : ξ k = 0 := by
  rcases Nat.lt_or_ge (k / 3 / g) N with hi | late
  swap
  · exact S.unused hk late
  have ha := Nat.mod_lt (k / 3) S.graph.pos
  have parts := Nat.div_add_mod (k / 3) g
  generalize k / 3 / g = i at hi parts
  generalize k / 3 % g = a at ha parts
  obtain rfl | rfl | rfl : k = copyAt g i a ∨ k = productAt g i a ∨ k = sumAt g i a := by
    unfold copyAt productAt sumAt
    omega
  · rw [S.copies hi ha, zero i hi]
  · rw [S.product_eq hi ha, S.copies hi ha, zero i hi, mul_zero]
  · rw [S.partial_sums hi ha]
    exact sum_eq_zero fun b _ => sum_eq_zero fun j hj => by rw [zero j (mem_beyond.1 hj).1, mul_zero]

end SparseSolution

/-- **Every system on the graph is contained in a sparse one** that differs from a fixed matrix only on the diagonal. -/
theorem HasDegree.contains (G : HasDegree E N g) (fits : 3 * (g * N) ≤ n) (onGraph : ∀ i j, ¬E i j → C i j = 0) :
    Contains n (addDiagonal (sparseEntry E N g) (sparseDiagonal E N g C)) N C (3 * g) (sparseRhs N g) where
  rhs_zero _ := ite_self _
  solves _ _ solves := SparseSolution.solves_given ⟨G, fits, solves⟩ onGraph
  vanishes _ _ solves zero _ := SparseSolution.vanishes ⟨G, fits, solves⟩ zero

end Superlinear.LinearSystems
