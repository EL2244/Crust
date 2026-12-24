import Shared.LinearAlgebra.VonNeumann
import Shared.LinearAlgebra.Means

/-! # Schatten norms

Von Neumann's trace inequality reduces the triangle inequality and Hölder's inequality for matrices to those for the
lists of their singular values. -/

noncomputable section

open Finset RCLike
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 l m n ι : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n] [DecidableEq n] {p q r : ℝ} {k N : ℕ}

private theorem sum_rpow_nonneg (A : Matrix m n 𝕜) (p : ℝ) : 0 ≤ ∑ j, A.singularValues j ^ p :=
  sum_nonneg fun j _ => Real.rpow_nonneg (singularValues_nonneg A j) p

@[simp] theorem schattenNorm_nonneg (A : Matrix m n 𝕜) (p : ℝ) : 0 ≤ A.schattenNorm p :=
  Real.rpow_nonneg (sum_rpow_nonneg A p) _

positivity_lemma schattenNorm_nonneg

theorem schattenNorm_rpow (A : Matrix m n 𝕜) (hp : p ≠ 0) : A.schattenNorm p ^ p = ∑ j, A.singularValues j ^ p := by
  rw [schattenNorm, ← Real.rpow_mul (sum_rpow_nonneg A p), one_div_mul_cancel hp, Real.rpow_one]

theorem schattenNorm_pow (A : Matrix m n 𝕜) (hk : k ≠ 0) : A.schattenNorm k ^ k = ∑ j, A.singularValues j ^ k := by
  simpa only [Real.rpow_natCast] using schattenNorm_rpow A (Nat.cast_ne_zero.2 hk)

theorem schattenNorm_eq_sum_range (A : Matrix m n 𝕜) (hp : p ≠ 0) (hN : Fintype.card n ≤ N) :
    A.schattenNorm p = (∑ i ∈ Finset.range N, A.nthSingularValue i ^ p) ^ (1 / p) := by
  rw [sum_range_nthSingularValue A hN (· ^ p) (Real.zero_rpow hp), schattenNorm]

theorem IsSVD.schattenNorm_eq [Fintype ι] [DecidableEq ι] {A : Matrix m n 𝕜} {U : Matrix m ι 𝕜} {σ : ι → ℝ}
    {V : Matrix n ι 𝕜} (h : A.IsSVD U σ V) (hp : p ≠ 0) : A.schattenNorm p = (∑ i, σ i ^ p) ^ (1 / p) := by
  rw [schattenNorm, h.sum_singularValues (· ^ p) (Real.zero_rpow hp)]

/-! ## Special values of the exponent -/

theorem schattenNorm_one (A : Matrix m n 𝕜) : A.schattenNorm 1 = A.traceNorm := by
  simp only [schattenNorm, div_one, Real.rpow_one, traceNorm]

theorem schattenNorm_two (A : Matrix m n 𝕜) : A.schattenNorm 2 = A.frobeniusNorm := by
  rw [← sq_eq_sq₀ (schattenNorm_nonneg A 2) (frobeniusNorm_nonneg A), ← sum_singularValues_sq]
  exact schattenNorm_pow A two_ne_zero

/-- For an even exponent, the norm is given by a trace. -/
theorem schattenNorm_even_pow (A : Matrix m n 𝕜) (hk : k ≠ 0) :
    A.schattenNorm (2 * k) ^ (2 * k) = re ((Aᴴ * A) ^ k).trace := by
  rw [← sum_singularValues_pow, ← schattenNorm_pow A (by omega), Nat.cast_mul, Nat.cast_ofNat]

theorem PosSemidef.schattenNorm_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hp : p ≠ 0) :
    A.schattenNorm p ^ p = ∑ i, hA.1.eigenvalues i ^ p := by
  rw [Matrix.schattenNorm_rpow A hp, hA.isHermitian.isDiagonalization.sum_singularValues (· ^ p)]
  simp only [abs_of_nonneg (hA.eigenvalues_nonneg _)]

theorem PosSemidef.schattenNorm_pow {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hk : k ≠ 0) :
    A.schattenNorm k ^ k = re (A ^ k).trace := by
  simpa only [Real.rpow_natCast, hA.isHermitian.sum_eigenvalues_pow] using hA.schattenNorm_rpow (Nat.cast_ne_zero.2 hk)

/-- The norms decrease as the exponent grows. -/
theorem schattenNorm_anti (A : Matrix m n 𝕜) (hp : 0 < p) (h : p ≤ q) : A.schattenNorm q ≤ A.schattenNorm p :=
  Real.Lq_le_Lp_of_nonneg _ hp h fun j _ => singularValues_nonneg A j

theorem opNorm_le_schattenNorm (A : Matrix m n 𝕜) (hp : 0 < p) : A.opNorm ≤ A.schattenNorm p :=
  (opNorm_le_iff_singularValues_le (schattenNorm_nonneg A p)).2 fun j => by
    rw [← Real.rpow_le_rpow_iff (singularValues_nonneg A j) (schattenNorm_nonneg A p) hp, schattenNorm_rpow A hp.ne']
    exact single_le_sum (f := fun j => A.singularValues j ^ p) (fun _ _ => by positivity) (mem_univ j)

/-! ## Invariance -/

theorem schattenNorm_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) (hp : p ≠ 0) : Aᴴ.schattenNorm p = A.schattenNorm p := by
  rw [schattenNorm, sum_singularValues_conjTranspose A (· ^ p) (Real.zero_rpow hp), schattenNorm]

theorem schattenNorm_isometry_mul [DecidableEq m] {V : Matrix l m 𝕜} (hV : Vᴴ * V = 1) (A : Matrix m n 𝕜) (p : ℝ) :
    (V * A).schattenNorm p = A.schattenNorm p := by
  rw [schattenNorm, singularValues_isometry_mul hV, schattenNorm]

theorem schattenNorm_smul (a : 𝕜) (A : Matrix m n 𝕜) (hp : p ≠ 0) : (a • A).schattenNorm p = ‖a‖ * A.schattenNorm p := by
  have e : (a • A)ᴴ * (a • A) = ‖a‖ ^ 2 • (Aᴴ * A) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_def, RCLike.conj_mul, ← ofReal_pow,
      real_smul_eq_coe_smul (K := 𝕜)]
  have h : ∑ j, (a • A).singularValues j ^ p = ‖a‖ ^ p * ∑ j, A.singularValues j ^ p := by
    rw [Finset.mul_sum]
    refine ((e ▸ (isDiagonalization_singularValues_sq A).smul _).sum_eigenvalues fun x => √x ^ p).trans
      (sum_congr rfl fun j _ => ?_)
    rw [← mul_pow, Real.sqrt_sq (by positivity), Real.mul_rpow (norm_nonneg a) (singularValues_nonneg A j)]
  rw [schattenNorm, h, Real.mul_rpow (by positivity) (sum_rpow_nonneg A p), ← Real.rpow_mul (norm_nonneg a),
    mul_one_div_cancel hp, Real.rpow_one, schattenNorm]

theorem schattenNorm_real_smul (a : ℝ) (A : Matrix m n 𝕜) (hp : p ≠ 0) : (a • A).schattenNorm p = |a| * A.schattenNorm p := by
  rw [real_smul_eq_coe_smul (K := 𝕜), schattenNorm_smul _ _ hp, norm_ofReal]

theorem schattenNorm_zero (hp : p ≠ 0) : (0 : Matrix m n 𝕜).schattenNorm p = 0 := by
  simpa only [zero_smul, norm_zero, zero_mul] using schattenNorm_smul (0 : 𝕜) (0 : Matrix m n 𝕜) hp

/-! ## The triangle inequality and Hölder's inequality -/

/-- Duality: if `X` obeys von Neumann's inequality with the list `y`, its norm is at most that of `y`. -/
private theorem schattenNorm_le_of_forall [DecidableEq m] {X : Matrix m n 𝕜} (hr : 1 ≤ r) (hN : Fintype.card m ≤ N)
    (y : ℕ → ℝ) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ C : Matrix n m 𝕜, ‖(C * X).trace‖ ≤ ∑ i ∈ Finset.range N, C.nthSingularValue i * y i) :
    X.schattenNorm r ≤ (∑ i ∈ Finset.range N, y i ^ r) ^ (1 / r) := by
  obtain rfl | hr := hr.eq_or_lt
  · simp only [schattenNorm_one, div_one, Real.rpow_one]
    exact traceNorm_le_iff.2 fun C hC => ((re_le_norm _).trans (h C)).trans <|
      sum_le_sum fun i _ => mul_le_of_le_one_left (hy i) ((nthSingularValue_le_opNorm C i).trans hC)
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r - 1 := by linarith
  obtain ⟨U, V, hX⟩ := exists_isSVD X
  obtain ⟨C, hC⟩ : ∃ C : Matrix n m 𝕜, C.IsSVD V (fun j => X.singularValues j ^ (r - 1)) U :=
    ⟨_, hX.right, hX.left, fun _ => by positivity, rfl⟩
  have hT := hX.sum_singularValues (· ^ r) (Real.zero_rpow hr₀.ne')
  have htr : re (C * X).trace = ∑ j, X.singularValues j ^ r := by
    rw [hC.eq, Matrix.mul_assoc, hX.left_mul, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hX.right, Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal, map_sum, hT]
    exact sum_congr rfl fun j _ => by rw [← ofReal_mul, ofReal_re, ← Real.rpow_add_one j.2, sub_add_cancel]
  have hrr : r.HolderConjugate (r / (r - 1)) := Real.HolderConjugate.conjExponent hr
  have key := ((re_le_norm _).trans (h C)).trans (Real.inner_le_Lp_mul_Lq_of_nonneg _
    hrr.symm (fun i _ => nthSingularValue_nonneg C i) fun i _ => hy i)
  rw [← schattenNorm_eq_sum_range C (by positivity) hN, hC.schattenNorm_eq (by positivity), htr] at key
  simp only [← Real.rpow_mul (singularValues_nonneg X _), mul_div_cancel₀ _ hr₁.ne', ← hT] at key
  unfold schattenNorm
  obtain h0 | h0 := (sum_rpow_nonneg X r).eq_or_lt
  · rw [← h0, Real.zero_rpow (by positivity)]
    exact Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hy i) r) _
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ key) (Real.rpow_pos_of_pos h0 _)
  rw [← Real.rpow_add h0, one_div_div, ← add_div, sub_add_cancel, div_self hr₀.ne', Real.rpow_one]

/-- The triangle inequality. -/
theorem schattenNorm_add_le (A B : Matrix m n 𝕜) (hp : 1 ≤ p) :
    (A + B).schattenNorm p ≤ A.schattenNorm p + B.schattenNorm p := by
  have := Classical.decEq m
  have hm := le_max_left (Fintype.card m) (Fintype.card n)
  have hn := le_max_right (Fintype.card m) (Fintype.card n)
  have hy (i : ℕ) : 0 ≤ A.nthSingularValue i + B.nthSingularValue i := by positivity
  refine (schattenNorm_le_of_forall hp hm _ hy fun C => ?_).trans ?_
  · simp only [Matrix.mul_add, trace_add, mul_add, sum_add_distrib]
    exact (norm_add_le _ _).trans (add_le_add (norm_trace_mul_le_sum_nthSingularValue C A hn hm)
      (norm_trace_mul_le_sum_nthSingularValue C B hn hm))
  · rw [schattenNorm_eq_sum_range A (by positivity) hn, schattenNorm_eq_sum_range B (by positivity) hn]
    simpa only [abs_of_nonneg (hy _), abs_of_nonneg (nthSingularValue_nonneg _ _)] using
      Real.Lp_add_le (Finset.range (max (Fintype.card m) (Fintype.card n))) A.nthSingularValue B.nthSingularValue hp

theorem schattenNorm_sum_le (s : Finset ι) (A : ι → Matrix m n 𝕜) (hp : 1 ≤ p) :
    (∑ i ∈ s, A i).schattenNorm p ≤ ∑ i ∈ s, (A i).schattenNorm p := by
  induction s using Finset.cons_induction with
  | empty => rw [sum_empty, sum_empty, schattenNorm_zero (by positivity)]
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (schattenNorm_add_le _ _ hp).trans (add_le_add le_rfl ih)

/-- Hölder's inequality. -/
theorem schattenNorm_mul_le [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (hp : 0 < p) (hq : 0 < q) (hr : 1 ≤ r)
    (h : 1 / p + 1 / q = 1 / r) : (A * B).schattenNorm r ≤ A.schattenNorm p * B.schattenNorm q := by
  have := Classical.decEq l
  have hr₀ : 0 < r := by linarith
  obtain ⟨N, hl, hm, hn⟩ : ∃ N, Fintype.card l ≤ N ∧ Fintype.card m ≤ N ∧ Fintype.card n ≤ N :=
    ⟨Fintype.card l + Fintype.card m + Fintype.card n, by omega⟩
  refine (schattenNorm_le_of_forall hr hl _ (fun _ => by positivity) fun C =>
    norm_trace_mul_mul_le_sum_nthSingularValue C A B hn hl hm).trans ?_
  have key := Real.sum_rpow_mul_rpow_le (Finset.range N) (f := fun i => A.nthSingularValue i ^ p)
    (g := fun i => B.nthSingularValue i ^ q) (a := 1 / p * r) (b := 1 / q * r) (by positivity) (by positivity)
    (by rw [← add_mul, h, one_div_mul_cancel hr₀.ne']) (fun _ _ => by positivity) fun _ _ => by positivity
  rw [Real.rpow_mul (sum_nonneg fun _ _ => by positivity), Real.rpow_mul (sum_nonneg fun _ _ => by positivity),
    ← schattenNorm_eq_sum_range A hp.ne' hm, ← schattenNorm_eq_sum_range B hq.ne' hn,
    ← Real.mul_rpow (schattenNorm_nonneg A p) (schattenNorm_nonneg B q)] at key
  rw [one_div r, Real.rpow_inv_le_iff_of_pos (sum_nonneg fun _ _ => by positivity) (by positivity) hr₀]
  refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) key
  simp only [← Real.rpow_mul (nthSingularValue_nonneg _ _), ← mul_assoc, mul_one_div_cancel hp.ne',
    mul_one_div_cancel hq.ne', one_mul]
  exact Real.mul_rpow (by positivity) (by positivity)

/-- Hölder's inequality for the trace. -/
theorem norm_trace_mul_le_schattenNorm [DecidableEq m] (A : Matrix n m 𝕜) (B : Matrix m n 𝕜) (hp : 0 < p) (hq : 0 < q)
    (h : 1 / p + 1 / q = 1) : ‖(A * B).trace‖ ≤ A.schattenNorm p * B.schattenNorm q :=
  (norm_trace_le_traceNorm _).trans <| schattenNorm_one (A * B) ▸ schattenNorm_mul_le A B hp hq le_rfl (by rw [h, div_one])

/-- Hölder's inequality for many factors: `‖A₁ ⋯ A_r‖_p ≤ ‖A₁‖_{pr} ⋯ ‖A_r‖_{pr}`. -/
theorem schattenNorm_list_prod_le {L : List (Matrix n n 𝕜)} (hL : L ≠ []) (hp : 1 ≤ p) :
    L.prod.schattenNorm p ≤ (L.map fun A => A.schattenNorm (p * L.length)).prod := by
  induction L generalizing p with
  | nil => exact absurd rfl hL
  | cons A L ih =>
    obtain rfl | hL := eq_or_ne L []
    · simp
    have hp₀ : 0 < p := by linarith
    have hlen : (0 : ℝ) < L.length := Nat.cast_pos.2 (List.length_pos_iff.2 hL)
    have h := ih (p := p * (L.length + 1) / L.length) hL (by rw [le_div_iff₀ hlen]; nlinarith)
    rw [div_mul_cancel₀ _ hlen.ne'] at h
    rw [List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    exact (schattenNorm_mul_le A L.prod (by positivity) (by positivity) hp (by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left h (schattenNorm_nonneg A _))

theorem schattenNorm_mul_le_opNorm_mul (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (hp : 1 ≤ p) :
    (A * B).schattenNorm p ≤ A.opNorm * B.schattenNorm p := by
  have := Classical.decEq l
  have := Classical.decEq m
  have hp₀ : p ≠ 0 := by positivity
  obtain ⟨N, hl, hm, hn⟩ : ∃ N, Fintype.card l ≤ N ∧ Fintype.card m ≤ N ∧ Fintype.card n ≤ N :=
    ⟨Fintype.card l + Fintype.card m + Fintype.card n, by omega⟩
  refine (schattenNorm_le_of_forall hp hl (fun i => A.opNorm * B.nthSingularValue i) (fun _ => by positivity) fun C =>
    (norm_trace_mul_mul_le_sum_nthSingularValue C A B hn hl hm).trans (sum_le_sum fun i _ => ?_)).trans_eq ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nthSingularValue_le_opNorm A i) (by positivity))
      (by positivity)
  · simp only [Real.mul_rpow (opNorm_nonneg A) (nthSingularValue_nonneg B _), ← Finset.mul_sum]
    rw [Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => by positivity), ← Real.rpow_mul (opNorm_nonneg A),
      mul_one_div_cancel hp₀, Real.rpow_one, schattenNorm_eq_sum_range B hp₀ hn]

theorem schattenNorm_mul_le_mul_opNorm [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (hp : 1 ≤ p) :
    (A * B).schattenNorm p ≤ A.schattenNorm p * B.opNorm := by
  have := Classical.decEq l
  have hp₀ : p ≠ 0 := by positivity
  have h := schattenNorm_mul_le_opNorm_mul Bᴴ Aᴴ hp
  rwa [← conjTranspose_mul, schattenNorm_conjTranspose _ hp₀, schattenNorm_conjTranspose _ hp₀, opNorm_conjTranspose,
    mul_comm] at h

/-! ## The trace of a power is monotone and convex on positive semidefinite matrices -/

theorem PosSemidef.re_trace_pow_le_re_trace_pow {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (h : A ≤ B) (k : ℕ) :
    re (A ^ k).trace ≤ re (B ^ k).trace := by
  have hB : B.PosSemidef := sub_add_cancel B A ▸ PosSemidef.add h hA
  rw [← hA.isHermitian.sum_eigenvalues_pow, ← hB.isHermitian.sum_eigenvalues_pow,
    ← hA.isHermitian.sum_range_nthEigenvalue (· ^ k), ← hB.isHermitian.sum_range_nthEigenvalue (· ^ k)]
  refine sum_le_sum fun j hj => pow_le_pow_left₀ ?_ (hA.isHermitian.nthEigenvalue_mono h (mem_range.1 hj)) k
  obtain ⟨i, hi⟩ := hA.isHermitian.exists_eigenvalues_eq_nthEigenvalue (mem_range.1 hj)
  exact hi ▸ hA.eigenvalues_nonneg i

theorem re_trace_sum_smul_pow_le {s : Finset ι} {w : ι → ℝ} {A : ι → Matrix n n 𝕜} (h₀ : ∀ i ∈ s, 0 ≤ w i)
    (h₁ : ∑ i ∈ s, w i = 1) (hA : ∀ i ∈ s, (A i).PosSemidef) (k : ℕ) :
    re ((∑ i ∈ s, w i • A i) ^ k).trace ≤ ∑ i ∈ s, w i * re (A i ^ k).trace := by
  obtain rfl | hk := eq_or_ne k 0
  · simp only [pow_zero, ← Finset.sum_mul, h₁, one_mul, le_refl]
  rw [← (posSemidef_sum s fun i hi => (hA i hi).smul (h₀ i hi)).schattenNorm_pow hk]
  calc _ ≤ (∑ i ∈ s, w i * (A i).schattenNorm k) ^ k := by
        refine pow_le_pow_left₀ (schattenNorm_nonneg _ _) ?_ k
        refine (schattenNorm_sum_le _ _ (Nat.one_le_cast.2 (by omega))).trans_eq (sum_congr rfl fun i hi => ?_)
        rw [schattenNorm_real_smul _ _ (Nat.cast_ne_zero.2 hk), abs_of_nonneg (h₀ i hi)]
    _ ≤ _ := Real.pow_arith_mean_le_arith_mean_pow s w _ h₀ h₁ (fun _ _ => schattenNorm_nonneg _ _) k
    _ = _ := sum_congr rfl fun i hi => by rw [(hA i hi).schattenNorm_pow hk]

end Matrix
