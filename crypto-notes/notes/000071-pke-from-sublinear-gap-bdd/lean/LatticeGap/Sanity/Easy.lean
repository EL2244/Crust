import LatticeGap.Decoder.Normalize
import LatticeGap.LatticeAlgorithms.DualGaussian
import LatticeGap.Problems.Coordinates
/-!
# The lattice problems are easy at an exponential gap

LLL reduction solves all of them with the factor `2 ^ n` in polynomial time, followed for decoding by the nearest-plane
algorithm.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Finset Matrix LLL

section
variable {n : ℕ} {G : RatMatrix n} {U : Matrix (Fin n) (Fin n) ℤ}

/-- The lattice point that the nearest-plane algorithm finds with the basis `U`, for the target with coordinates `p`. -/
def nearestPoint (G : RatMatrix n) (U : Matrix (Fin n) (Fin n) ℤ) (p : Fin n → ℚ) (j : Fin n) : ℤ :=
  ∑ i, nearestPlane (coefficients (rebase G U))ᵀ
    (fun k => 1 / 2 - ∑ l, (∑ m, p m * (toRat U)⁻¹ m l) * coefficients (rebase G U) l k) i * U i j

/-- It is the right one if every Gram–Schmidt length is more than twice the distance. -/
theorem nearestPoint_eq (hG : IsGram G) (hU : IsUnit U.det) (p : Fin n → ℚ) (y : Fin n → ℤ)
    (near : ∀ k, 4 * normSq G (p - ofInt y) < sqLength (rebase G U) k) : nearestPoint G U p = y := by
  have hH := hG.rebase hU
  have triangular : IsUnitriangular (coefficients (rebase G U)) := hH.unitriangular.inv
  have inverse : toRat U⁻¹ * toRat U = 1 := by rw [← toRat_mul, nonsing_inv_mul U hU, toRat_one]
  have integral : (ofInt (y ᵥ* U⁻¹) : Fin n → ℚ) = ofInt y ᵥ* toRat U⁻¹ :=
    funext fun i => by simp [toRat, vecMul, dotProduct]
  have length : normSq (rebase G U) (p ᵥ* toRat U⁻¹ - ofInt (y ᵥ* U⁻¹)) = normSq G (p - ofInt y) := by
    rw [rebase_eq, normSq_conj, integral, ← sub_vecMul, vecMul_vecMul, inverse, vecMul_one]
  have cell := floor_nearestPlane (A := (coefficients (rebase G U))ᵀ) Fin.rev (fun k => (triangular k).self)
    (fun k l ne le => (triangular l).after k (lt_of_le_of_ne (Fin.rev_le_rev.1 le) ne))
    fun k => 1 / 2 - (p ᵥ* toRat U⁻¹ ᵥ* coefficients (rebase G U)) k
  suffices nearestPlane (coefficients (rebase G U))ᵀ
      (fun k => 1 / 2 - (p ᵥ* toRat U⁻¹ ᵥ* coefficients (rebase G U)) k) = y ᵥ* U⁻¹ by
    rw [← vecMul_one y, ← nonsing_inv_mul U hU, ← vecMul_vecMul, ← this, ← inv_eq_left_inv inverse]
    rfl
  generalize nearestPlane _ _ = z at cell
  generalize p ᵥ* toRat U⁻¹ = p, y ᵥ* U⁻¹ = y, normSq G _ = d at *
  by_contra ne
  obtain ⟨k, hk, last⟩ := exists_max_image {k | z k ≠ y k} id (by simpa [Finset.Nonempty] using Function.ne_iff.1 ne)
  have entry := triangular.vecMul_last (x := ofInt z - ofInt y) (k := k) fun l lt => by
    simpa [sub_eq_zero] using not_not.1 fun h => (last l (by simpa using h)).not_gt lt
  have pos := hH.sqLength_pos k
  have small : ((p - ofInt y) ᵥ* coefficients (rebase G U)) k ^ 2 < (1 / 2) ^ 2 := lt_of_mul_lt_mul_right (by
    linarith [near k, (single_le_sum (fun l _ => mul_nonneg (sq_nonneg _) (hH.sqLength_pos l).le) (mem_univ k)).trans_eq
      ((hH.normSq_eq _).symm.trans length)]) pos.le
  have small := abs_lt.1 (abs_lt_of_sq_lt_sq small (by norm_num))
  have cell := Int.floor_eq_iff.1 (cell k)
  simp only [mulVec_transpose, sub_vecMul, Pi.sub_apply, ofInt_apply, Int.cast_zero] at cell small entry
  have : |((z k - y k : ℤ) : ℚ)| < 1 := by push_cast; exact abs_lt.2 ⟨by linarith [cell.1], by linarith [cell.2]⟩
  exact (mem_filter.1 hk).2 (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this)))

/-- No nonzero lattice vector is shorter than all the Gram–Schmidt vectors. -/
theorem exists_sqLength_le (hG : IsGram G) (hU : IsUnit U.det) {y : Fin n → ℤ} (ne : y ≠ 0) :
    ∃ k, sqLength (rebase G U) k ≤ normSq G (ofInt y) := by
  have hH := hG.rebase hU
  obtain ⟨z, rfl⟩ : ∃ z, z ᵥ* U = y := ⟨y ᵥ* U⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul U hU, vecMul_one]⟩
  obtain ⟨k, hk, last⟩ := exists_max_image {k | z k ≠ 0} id
    (by simpa [Finset.Nonempty] using Function.ne_iff.1 fun zero : z = 0 => ne (by simp [zero]))
  have entry := hH.unitriangular.inv.vecMul_last (x := ofInt z) (k := k) fun l lt => by
    simpa using not_not.1 fun h => (last l (by simpa using h)).not_gt lt
  have one : (1 : ℚ) ≤ z k ^ 2 := mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero (mem_filter.1 hk).2)
  rw [show (ofInt (z ᵥ* U) : Fin n → ℚ) = ofInt z ᵥ* toRat U from funext fun i => by simp [toRat, vecMul, dotProduct],
    ← normSq_conj, ← rebase_eq, hH.normSq_eq]
  refine ⟨k, le_trans ?_ (single_le_sum (fun l _ => mul_nonneg (sq_nonneg _) (hH.sqLength_pos l).le) (mem_univ k))⟩
  rw [coefficients, entry]
  exact le_mul_of_one_le_left (hH.sqLength_pos k).le one

end

namespace IntBasis
variable (B : IntBasis)

private theorem eq_zero (z : Fin B.rank → ℝ) (h : z ᵥ* B.matrix.map (↑) = 0) : z = 0 :=
  funext (Fintype.linearIndependent_iff.1 B.independent z (PiLp.ext fun j => by
    simpa [vecMul, dotProduct, IntBasis.matrix] using congrFun h j))

/-- The Gram matrix of the basis. -/
private def gram : Gram B.rank := .ofRows B.matrix B.eq_zero

/-- The squared Gram–Schmidt lengths after LLL reduction. -/
private def reducedLength : Fin B.rank → ℚ := LLL.sqLength (rebase B.gram.rat (reduce B.gram.rat))

/-- The first vector of the reduced basis. -/
private def first : Fin B.dim → Binary ℤ := B.point fun j => ∑ i, if i.val = 0 then reduce B.gram.rat i j else 0

private theorem vecMul_matrix (z : Fin B.rank → ℤ) (j : Fin B.dim) :
    (ofInt z ᵥ* B.matrix.map ((↑) : ℚ → ℝ)) j = toReal (B.point z) j := by
  simp [vecMul, dotProduct, IntBasis.matrix, IntBasis.point]

private theorem cast_normSq (z : Fin B.rank → ℤ) : (normSq B.gram.rat (ofInt z) : ℝ) = ‖toReal (B.point z)‖ ^ 2 := by
  rw [Gram.cast_normSq, show (fun i => ((ofInt z : Fin _ → ℚ) i : ℝ)) = ofInt z from funext fun i => by simp, gram,
    quad_ofRows]
  simp [dotProduct, vecMul_matrix, EuclideanSpace.real_norm_sq_eq, ← sq]

private theorem first_eq (k : Fin B.rank) : B.first = B.point (reduce B.gram.rat ⟨0, k.pos⟩) :=
  congrArg B.point (funext fun j => (sum_eq_single_of_mem ⟨0, k.pos⟩ (mem_univ _)
    fun _ _ ne => ite_eq_right fun h => ne (Fin.ext h)).trans (ite_eq_left rfl))

private theorem first_ne_zero (k : Fin B.rank) : toReal B.first ≠ 0 := fun zero =>
  B.gram.isGram.isUnit_det_reduce.ne_zero
    (det_eq_zero_of_row_eq_zero _ (congrFun (B.point_eq_zero.1 (B.first_eq k ▸ zero))))

private theorem first_le (k : Fin B.rank) : (2 / 3) ^ B.rank * ‖toReal B.first‖ ^ 2 ≤ B.reducedLength k := by
  rw [B.first_eq k, ← cast_normSq]
  simpa [reducedLength] using (Rat.cast_le (K := ℝ)).2 (B.gram.isGram.first_le_sqLength_reduce k)

private theorem minDist_sq_le (k : Fin B.rank) : (2 / 3) ^ B.rank * minDist B.lattice ^ 2 ≤ B.reducedLength k :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Set.infsep_nonneg (minDist_le (B.point_mem _) (B.first_ne_zero k)) 2)
    (by positivity)).trans (B.first_le k)

private theorem exists_reducedLength_le (pos : 0 < B.rank) : ∃ k, B.reducedLength k ≤ minDist B.lattice ^ 2 := by
  obtain ⟨z, nonzero, shortest⟩ := B.exists_shortest pos
  obtain ⟨k, le⟩ := exists_sqLength_le B.gram.isGram B.gram.isGram.isUnit_det_reduce nonzero
  exact ⟨k, by rw [← shortest, ← cast_normSq]; exact_mod_cast le⟩

private theorem one_le_factor (n : ℕ) : (1 : ℝ) ≤ (2 / 3) ^ n * (2 ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
  exact one_le_pow₀ (by norm_num)

private theorem isShortest_first (pos : 0 < B.rank) (unique : HasUniqueShortest B.lattice (2 ^ B.rank)) :
    IsShortest B.lattice (toReal B.first) := by
  obtain ⟨_, ⟨mem, -, shortest⟩, long⟩ := unique
  obtain ⟨z, rfl⟩ := mem_lattice.1 mem
  obtain ⟨k, le⟩ := B.exists_reducedLength_le pos
  have inside : toReal B.first ∈ B.lattice := B.point_mem _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_singleton (R := ℝ) (x := toReal B.first)).1 <| not_not.1 fun off => by
    have := pow_lt_pow_left₀ (long _ inside off) (by positivity) two_ne_zero
    rw [shortest, mul_pow] at this
    linarith [mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < (2 / 3) ^ B.rank), B.first_le k,
      mul_le_mul_of_nonneg_right (one_le_factor B.rank) (sq_nonneg (minDist B.lattice))]
  refine ⟨inside, B.first_ne_zero k, (minDist_le inside (B.first_ne_zero k)).antisymm' ?_⟩
  -- A vector of a basis is not a proper multiple of a lattice vector.
  have multiple := B.eq_mul_of_point_eq_smul ((congrArg toReal (B.first_eq k)).symm.trans hc.symm)
  have unit : (1 : ℝ) = c * (∑ i, z i * (reduce B.gram.rat)⁻¹ i ⟨0, k.pos⟩ : ℤ) := by
    have := congrArg (fun M : Matrix _ _ ℤ => (M ⟨0, k.pos⟩ ⟨0, k.pos⟩ : ℝ))
      (mul_nonsing_inv _ B.gram.isGram.isUnit_det_reduce)
    simpa [Matrix.mul_apply, multiple, Finset.mul_sum, mul_assoc] using this.symm
  generalize ∑ i, z i * _ = m at unit
  have large : (1 : ℝ) ≤ |(m : ℝ)| := mod_cast Int.one_le_abs fun zero => by simp [zero] at unit
  rw [← hc, norm_smul, shortest, Real.norm_eq_abs]
  refine mul_le_of_le_one_left Set.infsep_nonneg ((le_mul_of_one_le_right (abs_nonneg c) large).trans_eq ?_)
  rw [← abs_mul, ← unit, abs_one]

private theorem exists_reducedLength_le_iff (pos : 0 < B.rank) {d : ℚ}
    (promise : minDist B.lattice ≤ d ∨ 2 ^ B.rank * d < minDist B.lattice) :
    (0 ≤ d ∧ ∃ k, B.reducedLength k ≤ d ^ 2) ↔ minDist B.lattice ≤ d := by
  refine ⟨fun ⟨nonneg, k, le⟩ => promise.resolve_right fun long => ?_, fun short => ⟨?_, ?_⟩⟩
  · have le : (B.reducedLength k : ℝ) ≤ d ^ 2 := mod_cast le
    have := pow_lt_pow_left₀ long (by positivity) two_ne_zero
    rw [mul_pow] at this
    linarith [mul_lt_mul_of_pos_left this (by positivity : (0 : ℝ) < (2 / 3) ^ B.rank), B.minDist_sq_le k,
      mul_le_mul_of_nonneg_right (one_le_factor B.rank) (sq_nonneg (d : ℝ))]
  · exact_mod_cast Set.infsep_nonneg.trans short
  · exact (B.exists_reducedLength_le pos).imp fun _ le =>
      (Rat.cast_le (K := ℝ)).1 (le.trans ((pow_le_pow_left₀ Set.infsep_nonneg short 2).trans_eq (Rat.cast_pow ..).symm))

variable {α : Type} {e : α → Tree} {B : α → IntBasis}

private theorem ptime_gram (hB : PTime e B) : PTime e fun a => (B a).gram :=
  show PTime e fun a (i k : Fin (B a).rank) => Binary.mk
    (∑ j, (((B a).vector i j).val : ℚ) * ((B a).vector k j).val) by polytime

private theorem exists_ptime_reduce (hB : PTime e B) : ∃ U : ∀ a, Fin (B a).rank → Fin (B a).rank → Binary ℤ,
    PTime e U ∧ ∀ a, reduce (B a).gram.rat = .of fun i j => (U a i j).val :=
  have hG := ptime_gram hB
  ⟨_, ptime_reduce (G := fun a => (B a).gram.rat) (by polytime) (by polytime) fun a => (B a).gram.isGram, fun _ => rfl⟩

private theorem ptime_first (hB : PTime e B) : PTime e fun a => (B a).first := by
  obtain ⟨U, hU, eq⟩ := exists_ptime_reduce hB
  simp only [first, eq]
  exact ptime_point hB (by polytime)

private theorem pdec_reducedLength_le {d : α → ℚ} (hB : PTime e B) (hd : BTime e d) :
    PDec e fun a => 0 ≤ d a ∧ ∃ k, (B a).reducedLength k ≤ d a ^ 2 := by
  have hG := ptime_gram hB
  obtain ⟨U, hU, eq⟩ := exists_ptime_reduce hB
  simp only [reducedLength, eq]
  polytime

end IntBasis

namespace Target
variable (t : Target)

/-- The coordinates of the projection of the target onto the span of the basis. -/
private def coordinates : Fin t.basis.rank → Binary ℚ :=
  projection t.basis.matrix t.basis.eq_zero fun j => (t.point j).val

/-- LLL reduction, and then the nearest-plane algorithm. -/
private def babai : Fin t.basis.dim → Binary ℤ :=
  t.basis.point (nearestPoint t.basis.gram.rat (reduce t.basis.gram.rat) fun i => (t.coordinates i).val)

private theorem isClosest_babai {n : ℕ} {d : ℝ} (hn : 2 ≤ n) (rank : t.basis.rank ≤ n) (near : t.IsWithin d)
    (sparse : 2 ^ n * d ≤ minDist t.basis.lattice) : t.IsClosest t.babai := by
  obtain ⟨_, mem, near⟩ := near
  obtain ⟨y, rfl⟩ := IntBasis.mem_lattice.1 mem
  have hd := dist_nonneg.trans near
  have two : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two (by omega)
  rw [babai, nearestPoint_eq t.basis.gram.isGram t.basis.gram.isGram.isUnit_det_reduce _ y fun k => ?_]
  · exact isClosest_of_le mem (by linarith [mul_le_mul_of_nonneg_right two hd])
  rw [← Rat.cast_lt (K := ℝ)]
  refine lt_of_lt_of_le ?_ (t.basis.minDist_sq_le k)
  push_cast
  rw [Gram.cast_normSq]
  have offset_le :
      quad t.basis.gram.real (fun i => ((fun i => (t.coordinates i).val) - ofInt y : Fin _ → ℚ) i) ≤ d ^ 2 := by
    refine le_of_eq_of_le (congrArg _ (funext fun i => by simp [offset, coordinates])) <|
      (quad_offset_projection_le t.basis.matrix t.basis.eq_zero (fun j => (t.point j).val) y).trans
        (le_of_eq_of_le ?_ (pow_le_pow_left₀ dist_nonneg near 2))
    simp [dotProduct, IntBasis.vecMul_matrix, EuclideanSpace.dist_sq_eq, Real.dist_eq, ← sq]
  have pos : 0 < minDist t.basis.lattice ^ 2 := pow_pos (one_pos.trans_le (t.basis.one_le_minDist k.pos)) 2
  have wide : (2 ^ n * d) ^ 2 ≤ _ := pow_le_pow_left₀ (by positivity) sparse 2
  have ratio : (4 : ℝ) < (2 / 3) ^ n * (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
  have shrink : (2 / 3 : ℝ) ^ n ≤ (2 / 3) ^ t.basis.rank := pow_le_pow_of_le_one (by norm_num) (by norm_num) rank
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right shrink pos.le)
  refine lt_of_mul_lt_mul_right (a := (2 ^ n) ^ 2) ?_ (by positivity)
  rw [mul_pow] at wide
  linarith [mul_lt_mul_of_pos_right ratio pos,
    mul_le_mul_of_nonneg_left offset_le (by positivity : (0 : ℝ) ≤ (2 ^ n) ^ 2)]

private theorem ptime_babai {α : Type} {e : α → Tree} {t : α → Target} (ht : PTime e t) :
    PTime e fun a => (t a).babai := by
  have hB : PTime e fun a => (t a).basis := by polytime
  have hG := IntBasis.ptime_gram hB
  have hp : PTime e fun a => (t a).coordinates :=
    show PTime e fun a (i : Fin (t a).basis.rank) => Binary.mk (∑ b, (t a).basis.gram.rat⁻¹ i b *
      ∑ j, (((t a).basis.vector b j).val : ℚ) * ((t a).point j).val) by polytime [btime_inv]
  obtain ⟨U, hU, eq⟩ := IntBasis.exists_ptime_reduce hB
  simp only [babai, eq]
  refine ptime_point hB ?_
  unfold nearestPoint
  polytime [btime_inv]

end Target

/-- **The factor `2 ^ n` is easy,** for each of the four problems. -/
theorem easy_two_pow :
    BDDIsEasy (2 ^ ·) ∧ DecodingIsEasy (2 ^ ·) ∧ UniqueSVPIsEasy (2 ^ ·) ∧ GapSVPIsEasy (2 ^ ·) := by
  have sure {X : Type} {x : X} {E : X → Prop} (h : E x) : 2 / 3 ≤ (Law.pure x).pr E := by norm_num [Law.pr, h]
  have often := (eventually_ge_atTop 2).frequently
  refine ⟨⟨fun p => .pure p.2.1.babai, samplable_iff.2 (.pure (Target.ptime_babai (by ptime))),
      often.mono fun _ hn x h => sure (x.1.isClosest_babai hn h.1 h.2.2.1 h.2.2.2)⟩,
    ⟨fun p => .pure p.2.babai, samplable_iff.2 (.pure (Target.ptime_babai (by ptime))),
      often.mono fun _ hn t h => sure (t.isClosest_babai hn h.1.le h.2 (mul_div_cancel₀ _ (by positivity)).le)⟩,
    ⟨fun p => .pure p.2.first, samplable_iff.2 (.pure (IntBasis.ptime_first (by ptime))), often.mono ?_⟩,
    fun p => .pure (0 ≤ p.2.2.val ∧ ∃ k, p.2.1.reducedLength k ≤ p.2.2.val ^ 2),
      samplable_iff.2 (.pure (.decide (IntBasis.pdec_reducedLength_le (by ptime) (by polytime)))), often.mono ?_⟩
  · rintro _ hn B ⟨rfl, unique⟩
    exact sure (B.isShortest_first (by omega) unique)
  · rintro _ hn ⟨B, d⟩ ⟨rfl, promise⟩
    exact sure (decide_eq_true_iff.trans (B.exists_reducedLength_le_iff (zero_lt_two.trans_le hn) promise))

end LatticeGap
