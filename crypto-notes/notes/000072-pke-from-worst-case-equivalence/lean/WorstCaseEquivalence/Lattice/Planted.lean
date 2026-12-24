import WorstCaseEquivalence.Background.UniformNumbers
import WorstCaseEquivalence.Lattice.Coordinates
import WorstCaseEquivalence.Scheme.Efficiency
import WorstCaseEquivalence.Sensitivity.Stripes

/-!
# Planted cells (Section 8.1)

The cell of a matrix `η` lists its coordinates, scaled by `Q` and rounded down. A planted cell is the cell of `ξ + η` for a random
point `ξ` of a lattice.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Matrix Scheme

namespace Coordinates
variable {n : ℕ} {J : Type} [Fintype J] (B : Coordinates n) (t : J → Square ℚ n)

/-- The paper's `cell(η)`. The empty slots get uniform entries. -/
def cell (η : Square ℚ n) : Law (Cell n) :=
  law fun (padding : Cell n) i => if i ∈ B.used then (⌊Q n * B.coord i η⌋ : ZMod (Q n)) else padding i

/-- A multiple of the order of each matrix `t j` in the torus. -/
def order : ℕ := ∏ j, ∏ i, (B.coord i (t j)).den

/-- The cell of `ξ + η`, where `ξ` is a combination of the matrices `t j` with uniform coefficients from `0` to `N`. -/
def randomCell (N : ℕ) (η : Square ℚ n) : Law (Cell n) :=
  (unif (J → ZMod (N + 1))).bind fun r => B.cell (∑ j, ((r j).val : ℚ) • t j + η)

/-- The cell of `ξ + η`, where `ξ` is uniform in the subgroup of the torus that the matrices `t j` generate. -/
def plantedCell (η : Square ℚ n) : Law (Cell n) := B.randomCell t (B.order t - 1) η

variable {B t} {η η' τ : Square ℚ n}

/-- A cell depends only on the point of the torus. -/
theorem cell_congr (h : ∀ i, B.coord i (η - η') ∈ integers) : B.cell η = B.cell η' := by
  refine congrArg law (funext₂ fun _ i => if_congr .rfl ?_ rfl)
  obtain ⟨z, hz⟩ := Subring.mem_bot.1 (h i)
  rw [show Q n * B.coord i η = Q n * B.coord i η' + (Q n * z : ℤ) by push_cast; rw [hz, map_sub]; ring, Int.floor_add_intCast]
  simp

private theorem order_mul_mem {I : Type} [Fintype I] (x : J → I → ℚ) (j : J) (i : I) :
    (((∏ j, ∏ i, (x j i).den) - 1 + 1 : ℕ) : ℚ) * x j i ∈ integers := mul_mem_integers_of_den_dvd <| by
  rw [Nat.sub_add_cancel (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _)]
  exact (Finset.dvd_prod_of_mem (fun i => (x j i).den) (Finset.mem_univ i)).trans
    (Finset.dvd_prod_of_mem (fun j => ∏ i, (x j i).den) (Finset.mem_univ j))

private theorem randomCell_add_period {N : ℕ} (integer : ∀ j i, ((N + 1 : ℕ) : ℚ) * B.coord i (t j) ∈ integers)
    (hτ : τ ∈ Submodule.span ℤ (Set.range t)) (same : ∀ i, B.coord i η' = B.coord i τ) :
    B.randomCell t N (η + η') = B.randomCell t N η := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hτ
  unfold randomCell
  conv_rhs => rw [← law_add_right fun j => (c j : ZMod (N + 1)), law, Law.map_bind]
  refine congrArg _ (funext fun r => cell_congr fun i => ?_)
  simp only [map_sub, map_add, same, map_sum, map_smul, map_zsmul]
  rw [add_comm (B.coord i η), ← add_assoc, add_sub_add_right_eq_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (r j + c j).val ((r j).val + c j) (N + 1)).1 (by simp)
  have hz : ((r j).val + c j - (r j + c j).val : ℚ) = (N + 1 : ℕ) * z := by exact_mod_cast hz
  convert mul_mem (intCast_mem integers z) (integer j i) using 1
  simp only [Pi.add_apply, smul_eq_mul, zsmul_eq_mul]
  linear_combination B.coord i (t j) * hz

/-- Every point of the lattice is a period of the planted cell, and so is every matrix with the same coordinates. -/
theorem plantedCell_add_period (hτ : τ ∈ Submodule.span ℤ (Set.range t)) (same : ∀ i, B.coord i η' = B.coord i τ)
    (η : Square ℚ n) : B.plantedCell t (η + η') = B.plantedCell t η :=
  randomCell_add_period (order_mul_mem fun j i => B.coord i (t j)) hτ same

variable {G : Subgroup (Perm (Fin n))} {E : Square ℚ n} {g : Perm (Fin n)}

/-- A cell is uniform when its point is uniform in the torus, even if only on a grid of side `1 / Q`. -/
theorem IsBasis.cell_uniform (hB : B.IsBasis G E) (η : Square ℚ n) :
    ((unif (Cell n)).bind fun x => B.cell (η + ∑ i, ((x i).val / Q n : ℚ) • B.basis i)) = unif (Cell n) := by
  have floor (x : Cell n) (i) (hi : i ∈ B.used) :
      (⌊Q n * B.coord i (η + ∑ i, ((x i).val / Q n : ℚ) • B.basis i)⌋ : ZMod (Q n)) = ⌊Q n * B.coord i η⌋ + x i := by
    rw [map_add, hB.coord_sum, ite_eq_left hi, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne _)), Int.floor_add_natCast]
    simp
  simp +contextual only [cell, floor]
  -- Each slot gets an independent uniform entry, from `x` or from the padding.
  have slots (x : Cell n) := law_pi_eq_pi fun i (y : ZMod (Q n)) => if i ∈ B.used then ⌊Q n * B.coord i η⌋ + x i else y
  simp only [slots]
  rw [unif_fun]
  refine (Law.pi_bind _ fun i (x : ZMod (Q n)) => law fun y => if i ∈ B.used then ⌊Q n * B.coord i η⌋ + x else y).symm.trans
    (congrArg _ (funext fun i => ?_))
  by_cases hi : i ∈ B.used
  · simp only [ite_eq_left hi, law_const]
    exact law_add_left (⌊Q n * B.coord i η⌋ : ZMod (Q n))
  · simp only [ite_eq_right hi, Law.bind_const]
    rfl

/-- **Lemma 8.1, for one cell.** The inner products `y` of `E g` with the basis are small integers. If `E g` has an integer
inner product with `ξ` and a small one with `η`, then `y` has a small inner product modulo `Q` with the cell of `ξ + η`. -/
theorem IsBasis.exists_stripes (hB : B.IsBasis G E) (hg : g ∈ G) : ∃ y : Fin (n ^ 2) → ℤ, y ≠ 0 ∧ (∀ i, |y i| ≤ n) ∧
    ∀ ξ η : Square ℚ n, (E * permMatrix ℚ g * ξ).trace ∈ integers → |Q n * (E * permMatrix ℚ g * η).trace| ≤ n ^ 3 →
      ∀ c ∈ (B.cell (ξ + η)).support, ∃ r : ℤ, |r| ≤ 2 * n ^ 3 ∧ (r : ZMod (Q n)) = ∑ i, c i * y i := by
  have hE := hB.isComponent
  have small (i) : ∃ y : ℤ, (E * permMatrix ℚ g * B.basis i).trace = y ∧ |y| ≤ n := by
    cases h : B.slot i with
    | none => exact ⟨0, by simp [basis, h]⟩
    | some b => simpa only [basis, h, slotMatrix_some, castMatrix_permMatrix, permMatrix_mul, mul_assoc] using
        hE.exists_trace_eq_int hE.idem (G.mul_mem hg (hB.mem i b h))
  choose y hy le using small
  have expand (η) : (E * permMatrix ℚ g * η).trace = ∑ i, B.coord i η * y i := by
    have project := hE.trace_mul_projection (Y := E * permMatrix ℚ g) ⟨_, groupAlgebra.perm_mem hg, rfl⟩
    rw [← project, (hB.expand η).1, ← hE.projection_of_mem (hB.sum_mem _), project]
    simp only [Finset.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, hy, smul_eq_mul]
  refine ⟨y, fun zero => hE.trace_ne_zero charAbove_rat (by simpa [zero, mul_assoc] using expand (permMatrix ℚ g⁻¹)), le,
    fun ξ η integer noise c hc => ?_⟩
  obtain ⟨z, hz⟩ := Subring.mem_bot.1 integer
  obtain ⟨padding, rfl⟩ := mem_support_law.1 hc
  refine ⟨∑ i, ⌊Q n * B.coord i (ξ + η)⌋ * y i - Q n * z, ?_, ?_⟩
  · have rounding : |∑ i, Int.fract (Q n * B.coord i (ξ + η)) * y i| ≤ n ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ => (n : ℚ)) fun i _ => by
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (mod_cast le i)).trans_eq (by simp; ring)
    have eq : ((∑ i, ⌊Q n * B.coord i (ξ + η)⌋ * y i - Q n * z : ℤ) : ℚ) =
        Q n * (E * permMatrix ℚ g * η).trace - ∑ i, Int.fract (Q n * B.coord i (ξ + η)) * y i := by
      simp only [Int.fract, sub_mul, Finset.sum_sub_distrib, mul_assoc (Q n : ℚ), ← Finset.mul_sum, ← expand]
      rw [mul_add (E * _), trace_add, ← hz]
      push_cast
      ring
    have := (abs_sub _ _).trans (add_le_add noise rounding)
    rw [← eq, ← two_mul] at this
    exact_mod_cast this
  · simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B.used
    · rw [ite_eq_left hi]
    · simp [show y i = 0 by simpa [B.basis_unused hi] using (hy i).symm]

end Coordinates

/-! ## Drawing a planted cell -/

variable {α : Type} {e : α → Tree} {n : α → ℕ} {B : ∀ a, Coordinates (n a)} {η : ∀ a, Square ℚ (n a)}

private theorem btime_coord {i : ∀ a, Fin (n a ^ 2)} (hn : PTime e n) (hB : PTime e B) (hi : PTime e i) (hη : PTime e η) :
    BTime e fun a => (B a).coord (i a) (η a) := btime_trace_mul (X := fun a => (B a).dual (i a)) hn (by polytime) hη

private theorem papprox_cell (hn : PTime e n) (hB : PTime e B) (hη : PTime e η) : PApprox e fun a => (B a).cell (η a) := by
  have hQ := ptime_modulus hn
  obtain ⟨c, hc, eq⟩ : ∃ c : ∀ a, Cell (n a), PTime e c ∧ ∀ a i, (⌊Q (n a) * (B a).coord i (η a)⌋ : ZMod (Q (n a))) = c a i :=
    ⟨fun a i => ⌊Q (n a) * (B a).coord i (η a)⌋, .lam (by polytime) (.intCastBinary hQ.weaken
      (.floorRat (.mulRat (by polytime) (btime_coord hn.weaken hB.weaken .var hη.weaken)))), fun _ _ => rfl⟩
  simp only [Coordinates.cell, eq]
  exact .law (.arrow (by polytime) (puniform_residue hn)) (by polytime)

variable {J : α → Type} [∀ a, Fintype (J a)] [∀ a, Coded (J a)] {t : ∀ a, J a → Square ℚ (n a)}

private theorem ptime_combination {r : ∀ a, J a → Binary ℕ} (hn : PTime e n) (hr : PTime e r) (ht : PTime e t) :
    PTime e fun a => ∑ j, ((r a j).val : ℚ) • t a j := by
  have hJ := ht.listed
  refine ptime_ratMatrix (.fin hn) (.fin hn) ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact .sumRat (by polytime) (.mulRat (by polytime) (btime_ratMatrix_entry (by polytime) (by polytime) (by polytime)))

private theorem papprox_randomCell {N : α → ℕ} (hn : PTime e n) (hN : BTime e N) (hB : PTime e B) (ht : PTime e t)
    (hη : PTime e η) : PApprox e fun a => (B a).randomCell (t a) (N a) (η a) := by
  have coefficient : PApprox e fun a => law fun s : ZMod (N a + 1) => Binary.mk s.val := papprox_uniform_binary hN
  have point := ptime_ratMatrix_add (e := ext e fun a => J a → Binary ℕ) (.fin hn.weaken)
    (ptime_combination hn.weaken .var ht.weaken) hη.weaken
  have cell := papprox_cell hn.weaken hB.weaken point
  have all := PApprox.bind (f := fun a (r : J a → Binary ℕ) => (B a).cell (∑ j, ((r j).val : ℚ) • t a j + η a))
    (coefficient.iid ht.listed) cell
  refine all.congr fun a => ?_
  rw [Law.iid, ← law_pi_eq_pi, law, Law.map_bind, Coordinates.randomCell]

theorem papprox_plantedCell (hn : PTime e n) (hB : PTime e B) (ht : PTime e t) (hη : PTime e η) :
    PApprox e fun a => (B a).plantedCell (t a) (η a) := by
  have coords : BTime (ext (ext e J) fun p => Fin (n p.1 ^ 2)) fun p => (B p.1.1).coord p.2 (t p.1.1 p.1.2) :=
    btime_coord hn.weaken.weaken hB.weaken.weaken .var ht.unlam.weaken
  have order : BTime e fun a => (B a).order (t a) := by unfold Coordinates.order; polytime [ht.listed]
  exact papprox_randomCell hn (order.subNat (.const 1)) hB ht hη

end WorstCaseEquivalence
