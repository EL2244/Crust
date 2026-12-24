import WorstCaseEquivalence.Lattice.Direction
import WorstCaseEquivalence.Lattice.Planted

/-!
# The planted cells on a grid

The grid is so fine that the tiny periods of `exists_directions` lie on it. Their total length is at most `1 / n¹³`, and the noise
is 64 times as wide. Since `Q` is a constant times `n¹³`, the noise is still small enough to leave the stripes of an equivalence.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Scheme
open scoped Nat

namespace Coordinates
variable {n : ℕ} (B : Coordinates n) (q : ℕ)

/-- A multiple of all the denominators that occur in the periods. -/
def fineness : ℕ := n ! ^ 2 * (B.denominator * q) * (n ^ 4 * n ! ^ 4) * 2 ^ (3 * n)

/-- The number of steps of the grid in a length of 1. -/
def resolution : ℕ := n ^ 13 * (Q n * B.fineness q)

/-- The matrix that a displacement on the grid stands for. -/
def onGrid (x : Shift n) : Square ℚ n := of fun i j => x (i, j) / B.resolution q

/-- The planted cells for the lattices that the matrices `t D₁ D₂` generate. A far displacement is a random combination of the
basis. -/
def stripes {Sub J : Type} [Fintype J] (t : Sub → Sub → J → Square ℚ n) : Stripes n Sub where
  width := 64 * (Q n * B.fineness q)
  cell D₁ D₂ x := B.plantedCell (t D₁ D₂) (B.onGrid q x)
  far := law fun (x : Cell n) p => ∑ i, (n ^ 13 * ((x i).val * B.fineness q) : ℕ) * slotMatrix (B.slot i) p.1 p.2

theorem onGrid_add (x y : Shift n) : B.onGrid q (x + y) = B.onGrid q x + B.onGrid q y := by
  ext i j
  simp [onGrid, add_div]

theorem fineness_pos [Fact q.Prime] (pos : 0 < n) : 0 < B.fineness q := by
  have : 0 < B.denominator := Finset.prod_pos fun _ _ => commonDenominator_pos _
  have := (Fact.out : q.Prime).pos
  have := n.factorial_pos
  unfold fineness
  positivity

end Coordinates
open Coordinates

variable {n q : ℕ} [Fact q.Prime] {G : Subgroup (Perm (Fin n))} {E : Square ℚ n} {B : Coordinates n}
  {D : LinearCode (𝔽 q) (Fin n)}

/-- The noise moves a point across the stripes of `E g` by at most `n³ / Q`. -/
private theorem noise_small (hE : IsComponent G E) (large : 2 ^ 30 ≤ n) (g : Perm (Fin n)) {η : Square ℚ n}
    (small : ∀ i j, |η i j| ≤ 128 * n / n ^ 13) : |Q n * (E * permMatrix ℚ g * η).trace| ≤ n ^ 3 := by
  have large : (2 : ℚ) ^ 30 ≤ n := by exact_mod_cast large
  have pos : (0 : ℚ) < n := by linarith
  -- By the Cauchy–Schwarz inequality, the entries of `E` add up to at most `n ^ (3 / 2)`.
  have sum : entrySum E ≤ n ^ 2 / 2 ^ 15 := le_of_sq_le_sq (by
    calc _ ≤ _ := sq_sum_le_card_mul_sum_sq
      _ = n ^ 2 * (E * Eᵀ).trace := by simp [trace_mul_transpose_eq_sum, sq]
      _ ≤ n ^ 2 * n := by rw [hE.mul_transpose_self hE.idem, trace_eq_rank_of_mul_self hE.idem]; gcongr; exact E.rank_le_width
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left large (pow_pos pos 3).le]) (by positivity)
  have trace : |(E * permMatrix ℚ g * η).trace| ≤ entrySum E * (128 * n / n ^ 13) := by
    rw [mul_assoc, ← transpose_transpose (_ * η), trace_mul_transpose_eq_sum, entrySum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, transpose_apply, permMatrix_mul_apply]
    exact mul_le_mul_of_nonneg_left (small _ _) (abs_nonneg _)
  have modulus : (Q n : ℚ) ≤ 256 * n ^ 13 := by
    have : (Q n : ℚ) ≤ 64 * n ^ 13 + 4 := by exact_mod_cast Q_le n
    linarith [one_le_pow₀ (n := 13) (show (1 : ℚ) ≤ n by linarith)]
  rw [abs_mul, Nat.abs_cast]
  refine (mul_le_mul modulus (trace.trans (mul_le_mul_of_nonneg_right sum (by positivity))) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  field_simp
  norm_num

/-- The directions of Proposition 7.4, and those orthogonal to the component, as integer matrices in steps of the grid. -/
private theorem exists_integer_directions (hB : B.IsBasis G E) (pos : 0 < n) (hq : n < q) (many : Constrains G D E) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Square ℚ n), (∀ i, t i ∈ integerMatrices) ∧
      ∑ i, entrySum (t i) ≤ 2 * (Q n * B.fineness q : ℕ) ∧ MeetsEveryPiece G (.span ℚ (Set.range fun i => entriesOf (t i))) ∧
      ∀ i, ∃ period ∈ periodLattice G E D D,
        componentProjection G E ((B.resolution q : ℚ)⁻¹ • t i) = componentProjection G E period := by
  have hE := hB.isComponent
  have fine : 0 < Q n * B.fineness q := Nat.mul_pos (NeZero.pos _) (B.fineness_pos q pos)
  have ne : (B.resolution q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.pow_pos pos) fine).ne'
  obtain ⟨ι, _, t, short, period, meets, integer⟩ := exists_directions hB hq many
  let outside : Operator ℚ n := .id - componentProjection G E
  refine ⟨ι ⊕ Position n, inferInstance,
    Sum.elim (fun i => (B.resolution q : ℚ) • t i) fun p => ((n ! ^ 4 : ℕ) : ℚ) • outside (single p.1 p.2 1), ?_, ?_,
    meets _ (fun i => (Submodule.smul_mem_iff _ ne).1 (Submodule.subset_span ⟨.inl i, rfl⟩)) fun X => ?_, ?_⟩
  · rintro (i | p)
    · exact smul_mem_integerMatrices_of_dvd (integer i) ((((dvd_mul_right _ _).mul_right _).mul_left _).mul_left _)
    have unit : single p.1 p.2 (1 : ℚ) ∈ integerMatrices := mem_integerMatrices.2 ⟨single p.1 p.2 1, by ext; simp [single]⟩
    exact (smul_sub ((n ! ^ 4 : ℕ) : ℚ) (single p.1 p.2 (1 : ℚ)) _).symm.subst
      (sub_mem (smul_mem_integerMatrices (natCast_mem _ _) unit) (hE.denominator_projection unit))
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, entrySum_smul, Nat.abs_cast, ← Finset.mul_sum, two_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left short (Nat.cast_nonneg _)).trans_eq ?_)
      (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd fine (((dvd_mul_left (n ^ 4 * n ! ^ 4) _).mul_right _).mul_left _))))
    · have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
      rw [resolution]
      push_cast
      field_simp
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hE.abs_complement_le p p')
      (Nat.cast_nonneg _)).trans_eq ?_
    simp
    ring
  · show entriesOf (outside X) ∈ _
    rw [← (stdBasis ℚ _ _).sum_repr X]
    simp only [map_sum, map_smul, fun p : Position n => stdBasis_eq_single ℚ p.1 p.2]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _
      (Nat.cast_ne_zero (R := ℚ).2 (pow_ne_zero 4 n.factorial_ne_zero))).1 (Submodule.subset_span ⟨.inr p, rfl⟩))
  · rintro (i | p)
    · simpa only [Sum.elim_inl, inv_smul_smul₀ ne] using period i
    · exact ⟨0, zero_mem _, by simp [outside, hE.projection_eq_self (componentProjection_mem _)]⟩

variable {J : Type} [Fintype J] {t : LinearCode (𝔽 q) (Fin n) → LinearCode (𝔽 q) (Fin n) → J → Square ℚ n}

omit [Fact q.Prime] in
private theorem far_le (B : Coordinates n) (x : Cell n) (p : Position n) :
    ∑ i, (n ^ 13 * ((x i).val * B.fineness q) : ℕ) * slotMatrix (B.slot i) p.1 p.2 ∈
      Set.Icc (0 : ℤ) (n ^ 15 * (64 * (Q n * B.fineness q) : ℕ)) := by
  simp only [slotMatrix, of_apply, mul_ite, mul_one, mul_zero]
  refine ⟨Finset.sum_nonneg fun i _ => by split_ifs <;> omega,
    (Finset.sum_le_sum (g := fun _ => ((n ^ 13 * (64 * Q n * B.fineness q) : ℕ) : ℤ)) fun i _ => ?_).trans_eq (by simp; ring)⟩
  have := Nat.mul_le_mul_left (n ^ 13)
    (Nat.mul_le_mul_right (B.fineness q) (show (x i).val ≤ 64 * Q n by have := (x i).val_lt; omega))
  split_ifs <;> omega

/-- **The planted cells are striped, and some directions run along all the stripes.** -/
theorem stripes_suit (hB : B.IsBasis G E) (large : 2 ^ 30 ≤ n) (hq : n < q) (many : Constrains G D E)
    (generates : ∀ D₁ D₂, Submodule.span ℤ (Set.range (t D₁ D₂)) = periodLattice G E D₁ D₂) : (B.stripes q t).Suit G D := by
  have hE := hB.isComponent
  have pos : 0 < n := by omega
  have n_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have Q_ne : (Q n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have fine_ne : (B.fineness q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (B.fineness_pos q pos).ne'
  refine ⟨?fine, fun y hy p => ?far, fun g _ g' _ x => ?uniform, fun g hg g' hg' => ?striped, ?periods⟩
  case fine =>
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.mul_pos (NeZero.pos _) (B.fineness_pos q pos)))
      (((dvd_mul_left _ _).mul_left _).mul_left _)
  case far =>
    obtain ⟨x, rfl⟩ := mem_support_law.1 hy
    exact far_le B x p
  case uniform =>
    have far (c : Cell n) : (B.onGrid q fun p => ∑ i, (n ^ 13 * ((c i).val * B.fineness q) : ℕ) * slotMatrix (B.slot i) p.1 p.2) =
        ∑ i, ((c i).val / Q n : ℚ) • B.basis i := by
      ext a b
      simp only [onGrid, of_apply, Int.cast_sum, Finset.sum_div, Matrix.sum_apply, Matrix.smul_apply, basis, castMatrix_apply,
        resolution, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Int.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    simp only [stripes, law, Law.map_bind, onGrid_add, far, plantedCell, randomCell, ← add_assoc]
    rw [Law.bind_comm]
    simp only [hB.cell_uniform, Law.bind_const]
  case striped =>
    have mem := G.mul_mem hg' (G.inv_mem hg)
    obtain ⟨y, ne, le, stripe⟩ := hB.exists_stripes mem
    refine ⟨y, ne, le, fun x small c hc => ?_⟩
    obtain ⟨r, -, hc⟩ := Law.mem_support_bind.1 hc
    refine stripe _ _ (hE.trace_period_mem_integers (D₁ := g • D) (D₂ := g' • D) hq mem (by simp [mul_smul])
      ((generates _ _).le (sum_mem fun j _ => ?_))) (noise_small hE large _ fun i j => ?_) c hc
    · rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
    · have : |(x (i, j) : ℚ)| ≤ 2 * n * (64 * (Q n * B.fineness q) : ℕ) := by exact_mod_cast small (i, j)
      rw [onGrid, of_apply, abs_div, Nat.abs_cast]
      refine (div_le_div_of_nonneg_right this (Nat.cast_nonneg _)).trans_eq ?_
      rw [resolution]
      push_cast
      field_simp
      norm_num
  case periods =>
    obtain ⟨ι, _, τ, integer, short, meets, period⟩ := exists_integer_directions hB pos hq many
    choose Z hZ using fun i => mem_integerMatrices.1 (integer i)
    obtain rfl := funext hZ
    refine ⟨ι, inferInstance, fun i p => Z i p.1 p.2, ?_, meets, fun g hg g' hg' i x => ?_⟩
    · simp only [entrySum, castMatrix_apply] at short
      have : ∑ i, ∑ p : Position n, |Z i p.1 p.2| ≤ 2 * (Q n * B.fineness q : ℕ) := by exact_mod_cast short
      dsimp only [stripes]
      omega
    obtain ⟨period, mem, same⟩ := period i
    have move : B.onGrid q (moved g g' fun p => Z i p.1 p.2) =
        permMatrix ℚ g * ((B.resolution q : ℚ)⁻¹ • castMatrix ℚ (Z i)) * permMatrix ℚ g'⁻¹ := by
      ext a b
      rw [mul_permMatrix_apply, permMatrix_mul_apply]
      exact div_eq_inv_mul ..
    simp only [stripes, onGrid_add, move]
    refine plantedCell_add_period ((generates _ _).ge (periodLattice_moved hg hg' mem)) (fun k => ?_) _
    rw [← hB.coord_projection, ← hB.coord_projection k (_ * period * _)]
    simp only [hE.invariant_projection.right _ (G.inv_mem hg'), hE.invariant_projection.left _ hg, same]

end WorstCaseEquivalence
