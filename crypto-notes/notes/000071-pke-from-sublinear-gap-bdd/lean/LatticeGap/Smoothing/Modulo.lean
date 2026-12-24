import LatticeGap.Smoothing.Spanning
import Shared.Algebra.Counting.Subspaces
import Shared.LinearAlgebra.Rank
/-!
# Tuples that drop in rank modulo `q` (Section 10.3)

A tuple whose rank modulo `q` is less than its real rank satisfies a random congruence more often. But it lies in a
sublattice of large index, and that more than makes up for it.
-/
noncomputable section
namespace LatticeGap.Smoothing
open Matrix Module Real

variable {μ : Type} {n j k q : ℕ} [Fact q.Prime] {T K : ℝ}

/-- The Gaussian function at a tuple, divided by `q ^ k` for each dimension that the tuple spans modulo `q`. -/
def discounted [Fintype μ] (q k : ℕ) [Fact q.Prime] (S : Matrix (Fin n) (Fin n) ℝ) (Y : μ → Fin n → ℤ) : ℝ :=
  tupleWeight S Y / (q : ℝ) ^ (k * finrank (ZMod q) (spanOf (ZMod q) Y))

private theorem one_le_modulus : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (Fact.out : q.Prime).pos

theorem isWeight_discounted [Fintype μ] {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hT : 0 < T) :
    IsWeight (discounted (μ := μ) q k (atWidth S T)) :=
  have h := isWeight_tupleWeight (μ := μ) hS hT
  h.of_le (fun Y => div_nonneg (h.nonneg Y) (by positivity)) fun Y =>
    div_le_self (h.nonneg Y) (one_le_pow₀ one_le_modulus)

/-- A sum over the tuples that span a sublattice, in the coordinates of that sublattice. -/
theorem sumOn_spanning_sublattice {B : Matrix (Fin j) (Fin n) ℤ} {X : Submodule ℤ (Fin n → ℤ)} (hB : IsBasisOf B X)
    (g : (μ → Fin n → ℤ) → ℝ) : sumOn g {Y | (∀ a, Y a ∈ X) ∧ finrank ℝ (spanOf ℝ Y) = j} =
      sumOn (fun Z => g fun a => Z a ᵥ* B) (spanning μ j) := by
  refine Eq.trans ?_ (tsum_image g (hB.independent.injective.comp_left (α := μ)).injOn)
  refine congrArg (sumOn g) (Set.ext fun Y => ⟨fun ⟨mem, rank⟩ => ?_, ?_⟩)
  · choose Z hZ using fun a => (hB.mem_iff _).1 (mem a)
    obtain rfl := funext hZ
    exact ⟨Z, (hB.independent.finrank_spanOf Z).symm.trans rank, rfl⟩
  · rintro ⟨Z, rank, rfl⟩
    exact ⟨fun a => (hB.mem_iff _).2 ⟨_, rfl⟩, (hB.independent.finrank_spanOf Z).trans rank⟩

/-- A basis of a primitive sublattice stays independent modulo `q`. -/
theorem independentRows_of_primitive {B : Matrix (Fin j) (Fin n) ℤ} {V : Submodule ℝ (Fin n → ℝ)}
    (hB : IsBasisOf B (pointsOf V)) : IndependentRows (ZMod q) B := by
  refine (vecMul_injective_iff (M := B.map Int.cast)).1 <|
    (injective_iff_map_eq_zero (B.map Int.cast).vecMulLinear).2 fun x (zero : x ᵥ* B.map Int.cast = 0) => ?_
  obtain ⟨z, rfl⟩ : ∃ z : Fin j → ℤ, ofInt z = x := ⟨fun a => (x a).val, funext fun a => by simp⟩
  rw [← ofInt_combination] at zero
  choose y hy using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (congrFun zero i)
  have divided : (ofInt y : Fin n → ℝ) = (q : ℝ)⁻¹ • ofInt (z ᵥ* B) := funext fun i => by
    simp [hy, (one_pos.trans_le (one_le_modulus (q := q))).ne']
  obtain ⟨z', rfl⟩ := (hB.mem_iff y).1 (mem_pointsOf.2 (divided ▸ V.smul_mem _ ((hB.mem_iff _).2 ⟨z, rfl⟩)))
  obtain rfl : z = (q : ℤ) • z' := hB.independent.injective ((funext hy).trans (smul_vecMul (q : ℤ) z' B).symm)
  exact funext fun a => by simp

/-- Each dimension that is lost modulo `q` puts a factor `q` into the determinant. -/
theorem pow_dvd_det {M : Matrix (Fin j) (Fin j) ℤ} {c i : ℕ} (rank : finrank (ZMod q) (spanOf (ZMod q) M) ≤ c)
    (hj : j = i + c) : (q : ℤ) ^ i ∣ M.det := by
  obtain ⟨P, Q, R, rfl⟩ : ∃ (P : Matrix (Fin j) (Fin c) ℤ) (Q : Matrix (Fin c) (Fin j) ℤ)
      (R : Matrix (Fin j) (Fin j) ℤ), M = (q : ℤ) • R + P * Q := by
    obtain ⟨P, Q, h⟩ := rank_le_iff_exists_mul.1
      ((rank_eq_finrank_span_row (M.map (Int.cast : ℤ → ZMod q))).trans_le rank)
    choose R hR using fun a b => (ZMod.intCast_zmod_eq_zero_iff_dvd (M a b - ∑ l, ((P a l).val : ℤ) * (Q l b).val) q).1
      (by simpa [sub_eq_zero, Matrix.mul_apply] using congrFun (congrFun h a) b)
    exact ⟨P.map fun x => x.val, Q.map fun x => x.val, .of R, Matrix.ext fun a b => eq_add_of_sub_eq (hR a b)⟩
  have blocks : fromBlocks (1 : Matrix (Fin j) (Fin j) ℤ) P 0 (1 : Matrix (Fin c) (Fin c) ℤ) *
        fromBlocks ((q : ℤ) • R + P * Q) 0 (-Q) ((q : ℤ) • (1 : Matrix (Fin c) (Fin c) ℤ)) =
      fromBlocks ((q : ℤ) • (1 : Matrix (Fin j) (Fin j) ℤ)) 0 0 (1 : Matrix (Fin c) (Fin c) ℤ) *
        fromBlocks R P (-Q) ((q : ℤ) • (1 : Matrix (Fin c) (Fin c) ℤ)) := by
    simp only [fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_neg, add_neg_cancel_right, zero_add, add_zero, smul_zero, neg_zero]
  have dets := congrArg det blocks
  simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_one, Fintype.card_fin, mul_one,
    one_mul] at dets
  rw [show (q : ℤ) ^ j = q ^ i * q ^ c by rw [hj, pow_add], mul_right_comm] at dets
  exact ⟨_, mul_right_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne q))) dets⟩

variable {S : Matrix (Fin j) (Fin j) ℝ}

theorem det_sublattice_ge (hS : S.PosDef) {M : Matrix (Fin j) (Fin j) ℤ} (hM : IndependentRows ℝ M) {c i : ℕ}
    (rank : finrank (ZMod q) (spanOf (ZMod q) M) ≤ c) (hj : j = i + c) : (q : ℝ) ^ i * √S.det ≤ √(subGram S M).det := by
  have eq : (subGram S M).det = (M.det : ℝ) ^ 2 * S.det := by
    rw [subGram, det_mul, det_mul, det_transpose, Int.cast_det]
    ring
  have ne : M.det ≠ 0 := fun h => (posDef_subGram hS hM).det_pos.ne' (by simp [eq, h])
  rw [eq, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  exact_mod_cast Int.le_of_dvd (abs_pos.2 ne) ((dvd_abs _ _).2 (pow_dvd_det rank hj))

/-- There are at most `4 q ^ (c (j - c))` subspaces of each dimension `c`. -/
private theorem sum_subspaces_le (t : Finset (Submodule (ZMod q) (Fin j → ZMod q))) :
    ∑ C ∈ t, ((q : ℝ) ^ (finrank (ZMod q) C * (j - finrank (ZMod q) C)))⁻¹ ≤ 4 * (j + 1) := by
  have pos := one_pos.trans_le (one_le_modulus (q := q))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun C : Submodule (ZMod q) (Fin j → ZMod q) => finrank (ZMod q) C)
    (t := Finset.range (j + 1)) fun C _ =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using Submodule.finrank_le C))]
  refine (Finset.sum_le_sum (g := fun _ => (4 : ℝ)) fun c _ => ?_).trans_eq (by simp [mul_comm])
  rw [Finset.sum_congr rfl (g := fun _ => ((q : ℝ) ^ (c * (j - c)))⁻¹) fun C hC => by rw [(Finset.mem_filter.1 hC).2],
    Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have count := card_submodule_finrank_le (K := ZMod q) (V := Fin j → ZMod q) c
  rw [ZMod.card, show finrank (ZMod q) (Fin j → ZMod q) = j by simp] at count
  have some (u : Finset (Submodule (ZMod q) (Fin j → ZMod q))) (h : ∀ C ∈ u, finrank (ZMod q) C = c) :
      (u.card : ℝ) ≤ 4 * q ^ (c * (j - c)) := by
    exact_mod_cast (Set.ncard_coe_finset u).ge.trans ((Set.ncard_le_ncard
      (t := {C : Submodule (ZMod q) (Fin j → ZMod q) | finrank (ZMod q) C = c}) h (Set.toFinite _)).trans count)
  exact some _ fun C hC => (Finset.mem_filter.1 hC).2

/-- The discounted mass of the spanning tuples, given Lemma 10.2 with the constant `K`. The tuples are sorted by their
span `C` modulo `q`, and Lemma 10.2 is applied to the preimage of `C`. -/
theorem discounted_spanning_le [Fintype μ] (hS : S.PosDef) (light : theta S ≤ 2) (hT : 0 < T) (hj : j ≤ n) (hK : 0 ≤ K)
    (bound : ∀ S : Matrix (Fin j) (Fin j) ℝ, S.PosDef → theta S ≤ 2 →
      sumOn (tupleWeight (atWidth S T)) (spanning μ j) ≤ K / √S.det ^ (k + n)) :
    sumOn (discounted q k (atWidth S T)) (spanning μ j) ≤ 4 * (j + 1) * (K / q ^ (k * j) / √S.det ^ (k + n)) := by
  have pos := one_pos.trans_le (one_le_modulus (q := q))
  have det : 0 < √S.det := sqrt_pos.2 hS.det_pos
  refine (isWeight_discounted hS hT).le_of_classes (spanOf (ZMod q)) fun t occurs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_subspaces_le t) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun C hC => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin j) (Fin j) ℤ, IsBasisOf M (pointsOf C) := by
    obtain ⟨Y, hY, rfl⟩ := occurs C hC
    refine exists_isBasisOf_of_spans _ (spanOf_le.1 le_rfl) (fun y _ => ?_) hY
    rw [Submodule.eq_top_of_finrank_eq (S := spanOf ℝ Y) (Eq.trans hY (by simp))]
    trivial
  have rank := Submodule.finrank_mono (spanOf_le.2 hM.row_mem)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' (show finrank (ZMod q) C ≤ j by simpa using Submodule.finrank_le C)
  have index := det_sublattice_ge hS hM.independent rank hi
  have mass := bound _ (posDef_subGram hS hM.independent) ((hM.theta_le hS).trans light)
  refine ((isWeight_discounted hS hT).sumOn_le_mul (isWeight_tupleWeight hS hT)
    (Y := {Y | (∀ a, Y a ∈ pointsOf C) ∧ finrank ℝ (spanOf ℝ Y) = j}) (c := ((q : ℝ) ^ (k * finrank (ZMod q) C))⁻¹)
    (by positivity) fun Y hY => ⟨⟨spanOf_le.1 hY.2.le, hY.1⟩, by rw [discounted, hY.2, div_eq_inv_mul]⟩).trans ?_
  rw [sumOn_spanning_sublattice hM]
  simp only [tupleWeight, pointWeight_subGram]
  generalize finrank (ZMod q) C = c at hi
  have exponent : c * i + k * j ≤ k * c + i * (k + n) := by
    have := Nat.mul_le_mul_left i (show c ≤ n by omega)
    rw [hi]
    linarith only [this]
  calc ((q : ℝ) ^ (k * c))⁻¹ * sumOn (tupleWeight (atWidth (subGram S M) T)) (spanning μ j)
      ≤ ((q : ℝ) ^ (k * c))⁻¹ * (K / (q ^ i * √S.det) ^ (k + n)) :=
        mul_le_mul_of_nonneg_left (mass.trans (div_le_div_of_nonneg_left hK (by positivity)
          (pow_le_pow_left₀ (by positivity) index _))) (by positivity)
    _ = K / √S.det ^ (k + n) / q ^ (k * c + i * (k + n)) := by ring
    _ ≤ K / √S.det ^ (k + n) / q ^ (c * i + k * j) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_modulus exponent)
    _ = _ := by rw [show j - c = i by omega]; ring

end LatticeGap.Smoothing
