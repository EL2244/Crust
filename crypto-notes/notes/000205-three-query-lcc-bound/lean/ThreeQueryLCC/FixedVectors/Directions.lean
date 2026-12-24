import ThreeQueryLCC.Guess.CommonDirection
import ThreeQueryLCC.Quadratic.Powers
import ThreeQueryLCC.Quadratic.Transpose

/-!
# Two ways to find a direction

Proposition 10.1 finds one direction in which many members of a quadratic family are large, if their squares have large
traces. We apply it to a power of a matrix with closed loops, and to `A Aᵀ` for a large matrix `A` with few columns.

The results are phrased as bounds: if no direction serves more than `N` members of `S`, then `S` is not much larger than
`N`. One number `B` bounds all the quantities that the paper calls "poly", and no attempt is made to keep its exponents
small.
-/

noncomputable section

namespace ThreeQueryLCC.FixedVectors

open Matrix Finset Real

variable {X m : Type} [Fintype m] {A H H' : X → Matrix m m ℝ} {S S' : Finset X} {β B L N : ℝ}

/-- The paper's `ln(2m) ln(2mN)`. Up to a polynomial factor, this is the number of qubits that are measured to find one
direction. -/
def qubits (m : Type) [Fintype m] (L : ℝ) : ℝ := log (2 * Fintype.card m) * (log (2 * Fintype.card m) + L)

theorem half_le_log_card [Nonempty m] : 1 / 2 ≤ log (2 * Fintype.card m) := by
  have : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
  linarith [log_two_gt_d9, log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * Fintype.card m)]

/-- The absolute constant of Proposition 10.1. -/
def directionConstant : ℝ := exists_common_direction.choose

/-- There is no direction in which `A x` has size `β` for more than `N` elements `x` of `S`. -/
def RarelyLarge (A : X → Matrix m m ℝ) (S : Finset X) (β N : ℝ) : Prop :=
  ∀ w, l2Norm w ≤ 1 → #{x ∈ S | β ≤ l2Norm (A x *ᵥ w)} ≤ N

theorem RarelyLarge.nonneg (h : RarelyLarge A S β N) : 0 ≤ N := (Nat.cast_nonneg _).trans (h 0 (by simp))

theorem RarelyLarge.project (h : RarelyLarge A S β N) (sub : S' ⊆ S) {P : Matrix m m ℝ} (hP : IsStarProjection P) :
    RarelyLarge (fun x => P * A x) S' β N := fun w hw =>
  (h w hw).trans' <| Nat.cast_le.2 <| card_le_card fun x hx => by
    rw [mem_filter] at hx ⊢
    exact ⟨sub hx.1, hx.2.trans (by rw [← mulVec_mulVec]; exact hP.l2Norm_mulVec_le _)⟩

variable [Nonempty m]

/-- Proposition 10.1, for matrices that have not been scaled to norm one. -/
theorem card_le_of_large_trace (hB : directionConstant ≤ B)
    (quadratic : IsQuadratic (fun x : S => H x * H' x) (B ^ 12 * L) B)
    (left : ∀ x ∈ S, (H x).frobeniusNorm ≤ B) (right : ∀ x ∈ S, (H' x).frobeniusNorm ≤ B)
    (large : ∀ x ∈ S, 1 / B ≤ |(H x * H' x * (H x * H' x)).trace|) (rare : RarelyLarge H' S (1 / B ^ 5) N) :
    #S ≤ exp (B ^ 33 * qubits m L) * N := by
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · simpa using mul_nonneg (exp_pos _).le rare.nonneg
  have := nonempty.to_subtype
  obtain ⟨one_le, common⟩ := exists_common_direction.choose_spec
  rw [← directionConstant] at one_le common
  have one_le_B := one_le.trans hB
  have pos : 0 < B := by linarith
  have scaled {A : Matrix m m ℝ} (h : A.frobeniusNorm ≤ B) : (B⁻¹ • A).frobeniusNorm ≤ 1 := by
    rwa [frobeniusNorm_real_smul, abs_of_pos (by positivity), inv_mul_le_iff₀ pos, mul_one]
  obtain ⟨w, T, unit, serves, many⟩ := common (X := S) (H := fun x => B⁻¹ • H x) (H' := fun x => B⁻¹ • H' x)
    (b := 1 / B ^ 5) (L := B ^ 12 * L) (by positivity) le_rfl
    (by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact (quadratic.smul _).mono le_rfl <|
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_B (n := 3))).trans' (le_of_eq (by field_simp)))
    (fun x => scaled (left x x.2)) (fun x => scaled (right x x.2))
    (fun x => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos pos]
      exact le_trans (le_of_eq (by field_simp)) <|
        (mul_le_mul_of_nonneg_left (large x x.2) (by positivity : 0 ≤ B⁻¹ ^ 4)).trans_eq (by ring))
  have few : #T ≤ N := by
    refine (rare w unit.le).trans' (Nat.cast_le.2 (card_le_card_of_injOn Subtype.val (fun x hx => ?_)
      Subtype.val_injective.injOn))
    refine mem_filter.2 ⟨x.2, (div_le_div_iff_of_pos_right pos).1 ?_⟩
    calc 1 / B ^ 5 / B ≤ 1 / B ^ 5 / directionConstant := by gcongr
      _ ≤ 1 * l2Norm ((B⁻¹ • H' x) *ᵥ w) := (serves x hx).trans <| by
          rw [← mulVec_mulVec]
          exact l2Norm_mulVec_le_of_opNorm_le ((opNorm_le_frobeniusNorm _).trans (scaled (left x x.2))) _
      _ = _ := by rw [smul_mulVec, l2Norm_real_smul, abs_of_pos (by positivity)]; ring
  rw [Fintype.card_coe] at many
  refine many.trans (mul_le_mul (exp_le_exp.2 ?_) few (Nat.cast_nonneg _) (exp_pos _).le)
  have size := quadratic.nonneg
  have half := half_le_log_card (m := m)
  rw [qubits]
  generalize log (2 * Fintype.card m) = l at half
  have : l ≤ B ^ 12 * l := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_B)
  calc _ ≤ B / (1 / B ^ 5) ^ 4 * (l * (B ^ 12 * l + B ^ 12 * L)) := by gcongr
    _ = _ := by field_simp

/-- **Case 2** of Section 10.3. If the matrices `A x` are large on a common subspace of small dimension, then many of
their transposes are large in one direction. -/
theorem card_le_of_large_on_subspace {P : Matrix m m ℝ} (hB : directionConstant ≤ B) (three : 3 ≤ B)
    (quadratic : IsQuadratic A L 1) (hP : P.opNorm ≤ 1) (dimension : P.frobeniusNorm ^ 2 ≤ B ^ 11)
    (bounded : ∀ x, (A x * P).frobeniusNorm ^ 2 ≤ B / 3) (large : ∀ x ∈ S, 1 / B ≤ (A x * P).opNorm ^ 4)
    (rare : RarelyLarge (fun x => (A x * P)ᵀ) S (1 / B ^ 5) N) :
    #S ≤ exp (B ^ 33 * qubits m L) * N := by
  have copies : 1 ≤ B ^ 11 := one_le_pow₀ (by linarith)
  have transposed := ((quadratic.transpose P).average_real (sq_nonneg _) copies).mono le_rfl
    (div_le_one_of_le₀ dimension (by linarith))
  have product := (quadratic.mul_const hP).mul transposed zero_le_one (noise := B) fun x => by
    rw [opNorm_transpose]
    linarith [bounded x, pow_le_pow_left₀ (opNorm_nonneg _) (opNorm_le_frobeniusNorm (A x * P)) 2]
  have norm (x) : (A x * P).frobeniusNorm ≤ B := by linarith [bounded x, sq_nonneg ((A x * P).frobeniusNorm - 1)]
  refine card_le_of_large_trace (H := fun x => A x * P) hB ((product.comp Subtype.val).mono ?_ le_rfl)
    (fun x _ => norm x) (fun x _ => (frobeniusNorm_transpose _).trans_le (norm x)) (fun x hx => ?_) rare
  · have : 1 + 2 * B ^ 11 ≤ B ^ 12 := by linarith [mul_le_mul_of_nonneg_left three (zero_le_one.trans copies)]
    linarith [mul_le_mul_of_nonneg_right this quadratic.nonneg]
  · refine (large x hx).trans ((le_abs_self _).trans' ?_)
    generalize A x * P = C
    calc C.opNorm ^ 4 = (C * Cᴴ).opNorm ^ 2 := by rw [opNorm_self_mul_conjTranspose]; ring
      _ ≤ (C * Cᴴ).frobeniusNorm ^ 2 := by gcongr; exact opNorm_le_frobeniusNorm _
      _ = _ := by rw [frobeniusNorm_sq_eq_re_trace, conjTranspose_mul, conjTranspose_conjTranspose]; rfl

/-- **Case 3** of Section 10.3. If the matrices `A x` have closed loops of length `2 a`, then many of them are large in
one direction. -/
theorem card_le_of_closed_loops [DecidableEq m] {a : ℕ} {Λ : ℝ} (hB : directionConstant ≤ B) (ha : 2 ≤ a) (hΛ : 1 ≤ Λ)
    (poly : (2 * a * Λ) ^ 2 ≤ B) (quadratic : IsQuadratic A L 1) (bounded : ∀ x, (A x).frobeniusNorm ^ 2 ≤ B)
    (powers : ∀ x ∈ S, ∀ j ≤ a, (A x ^ j).opNorm ≤ Λ) (large : ∀ x ∈ S, 1 / B ≤ |(A x ^ (2 * a)).trace|)
    (rare : RarelyLarge A S (1 / B ^ 5) N) : #S ≤ exp (B ^ 33 * qubits m L) * N := by
  have sq_le : Λ ^ 2 ≤ B := poly.trans' <| pow_le_pow_left₀ (by linarith)
    (le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ 2 * a))) 2
  have norm (x) : Λ * (A x).frobeniusNorm ≤ B := by linarith [bounded x, sq_nonneg (Λ - (A x).frobeniusNorm)]
  have power := ((quadratic.comp (Subtype.val : S → X)).pow (by omega) hΛ fun x => powers x x.2).mono
    (mul_le_mul_of_nonneg_right (poly.trans (le_self_pow₀ ((one_le_pow₀ hΛ).trans sq_le) (by norm_num : 12 ≠ 0)))
      quadratic.nonneg) sq_le
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
  refine card_le_of_large_trace (H := fun x => A x ^ c * A x) hB (by simpa only [← pow_succ] using power)
    (fun x hx => ?_) (fun x _ => (le_mul_of_one_le_left (by positivity) hΛ).trans (norm x)) (fun x hx => ?_) rare
  · exact (frobeniusNorm_mul_le_opNorm_mul _ _).trans ((norm x).trans' (by gcongr; exact powers x hx c (by omega)))
  · simpa only [← pow_succ, ← pow_add, two_mul] using large x hx

end ThreeQueryLCC.FixedVectors
