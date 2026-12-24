import Nechiporuk.Ceiling.Dimensions
import Nechiporuk.Basic.Rates
import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.MvPolynomial.Basic

/-!
# What one block can contribute, for a multilinear polynomial and for the determinant
-/

noncomputable section

namespace Nechiporuk

open Finset Real Submodule MvPolynomial

variable {ι K : Type} [Fintype ι] [Field K] {r : ℕ}

/-- The polynomial f(Z, y). -/
def specialize (f : MvPolynomial ι K) (Y : Set ι) (y : ι → K) : MvPolynomial ι K := bind₁ (combine Y X fun i => C (y i)) f

/-! ## Multilinear polynomials -/

section Multilinear

variable {f : MvPolynomial ι K}

open Classical in
theorem specialize_eq_sum (hf : f.IsMultilinear) (Y : Set ι) (y : ι → K) : specialize f Y y =
    ∑ S : Finset ι, C (∏ i ∈ S with i ∈ Y, y i) * (C (f.coeff (setExponents S)) * ∏ i ∈ S with i ∉ Y, X i) := by
  rw [specialize]
  conv_lhs => rw [hf.eq_sum]
  simp only [map_sum, map_mul, map_prod, bind₁_X_right, bind₁_C_right, combine_apply, prod_ite]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- As a polynomial in `Y`, it has one coefficient for each subset of `Y`. -/
theorem exists_coefficients (hf : f.IsMultilinear) (Y : Set ι) :
    ∃ g : Finset Y → MvPolynomial ι K, ∀ y, specialize f Y y ∈ span K (Set.range g) := by
  classical
  refine ⟨fun T => ∑ S with S.subtype (· ∈ Y) = T, C (f.coeff (setExponents S)) * ∏ i ∈ S with i ∉ Y, X i, fun y =>
    (mem_span_range_iff_exists_fun K).2 ⟨fun T => ∏ i ∈ T, y i, ?_⟩⟩
  rw [specialize_eq_sum hf, ← sum_fiberwise univ (Finset.subtype (· ∈ Y))]
  refine sum_congr rfl fun T _ => smul_sum.trans (sum_congr rfl fun S hS => ?_)
  rw [← (mem_filter.1 hS).2, smul_eq_C_mul]
  exact congrArg (C · * _) (prod_subtype_eq_prod_filter y)

/-- The products have degree at most `r` in each variable. -/
theorem productBits_le_card_mul_logb (hf : f.IsMultilinear) (Y : Set ι) :
    productBits K (specialize f Y) r ≤ Fintype.card ι * logb 2 (r + 1) := by
  classical
  have multilinear (y) : (specialize f Y y).IsMultilinear :=
    specialize_eq_sum hf Y y ▸ .sum fun _ _ => ((isMultilinear_prod_X _).C_mul _).C_mul _
  refine (logb_natCast_le_logb_natCast one_le_two (finrank_mono (t := restrictDegree ι K r) (span_le.2 ?_))).trans
    (by simp [finrank_restrictDegree, logb_pow])
  exact Set.range_subset_iff.2 fun y => mem_restrictDegree_iff_degreeOf.2 fun i =>
    (degreeOf_prod_le ..).trans ((sum_le_sum fun j _ => multilinear (y j) i).trans (by simp))

/-- A block of τ variables contributes O(τ √n). -/
theorem multilinear_block_le (hf : f.IsMultilinear) {Y : Set ι} (hY : Y.Nonempty) (hr : 1 ≤ r) :
    productBits K (specialize f Y) r / √r ≤ Y.ncard * (5 * √(Fintype.card ι)) := by
  classical
  obtain ⟨g, spanned⟩ := exists_coefficients hf Y
  have card : Fintype.card (Finset Y) = 2 ^ Y.ncard := by simp [← Nat.card_coe_set_eq]
  have n1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 hY.to_type)
  have τ1 : (1 : ℝ) ≤ Y.ncard := Nat.one_le_cast.2 ((Set.ncard_pos (Set.toFinite _)).2 hY)
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have degrees := productBits_le_card_mul_logb (r := r) hf Y
  generalize (Fintype.card ι : ℝ) = n at *
  generalize Y.ncard = τ at *
  have n0 : 0 < n := by linarith
  have r0 : (0 : ℝ) < r := by linarith
  obtain long | short := long_or_short n0 τ
  swap
  · have root : 1 ≤ n ^ (1 / 4 : ℝ) := one_le_rpow n1 (by norm_num)
    refine (productBits_le_sqrt card hr spanned).trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) τ1))
    nlinarith only [short, root, fourthRoot_sq n0.le]
  rw [div_le_iff₀ (sqrt_pos.2 r0)]
  obtain few | many := le_total (r : ℝ) n
  · calc _ ≤ τ * √r * √r := by rw [mul_assoc, mul_self_sqrt r0.le]; exact productBits_le_mul card spanned
      _ ≤ _ := by gcongr τ * ?_ * _; linarith [sqrt_le_sqrt few, sqrt_nonneg n]
  · obtain ⟨t, t1, ht⟩ : ∃ t, 1 ≤ t ∧ √r = t * √n :=
      ⟨√r / √n, (one_le_div (by positivity)).2 (sqrt_le_sqrt many), by field_simp⟩
    have t0 : 0 < t := by linarith
    have square : r = t ^ 2 * n := by rw [← sq_sqrt r0.le, ht, mul_pow, sq_sqrt n0.le]
    have logarithm : logb 2 (r + 1) ≤ 5 * τ * t :=
      calc logb 2 (r + 1) ≤ logb 2 (2 * (t ^ 2 * n)) := logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
        _ = 1 + (2 * logb 2 t + logb 2 n) := by simp [logb_mul, logb_pow, t0.ne', n0.ne']
        _ ≤ _ := by nlinarith only [long, logb_two_le_self (x := t) (by positivity), t1, τ1]
    calc _ ≤ √n ^ 2 * (5 * τ * t) := by rw [sq_sqrt n0.le]; exact degrees.trans (by gcongr)
      _ = _ := by rw [ht]; ring

end Multilinear

/-! ## The determinant -/

section Determinant

variable {A V σ : Type} [CommRing A] [Algebra K A] [Fintype V] [DecidableEq V] [Fintype σ]

theorem det_mem_homogeneous {g : σ → A} {M : Matrix V V A} {d : ℕ} (order : Fintype.card V = d)
    (h : ∀ i j, M i j ∈ span K (Set.range g)) : M.det ∈ homogeneous K g (fun _ => 1) d := by
  rw [Matrix.det_apply, ← mul_one d, ← order]
  exact sum_mem fun p _ => zsmul_mem (prod_mem_homogeneous univ fun i => span_le_homogeneous g (h (p i) i)) _

/-- **Lemma 10.2.** As a function of τ of its entries, a determinant is a form of degree τ + 1 in O(τ²) parameters. We take
the matrix `M` to be invertible, and use det(M + U W) = det M · det(1 + W M⁻¹ U). -/
theorem exists_parameters {M : Matrix V V A} (hM : IsUnit M.det) (Y : Set (V × V)) [Fintype Y] :
    ∃ g : Bool ⊕ Bool × Y × Y → A, ∀ y : V × V → K,
      (Matrix.of fun i j => combine Y (fun e => M e.1 e.2) (fun e => algebraMap K A (y e)) (i, j)).det ∈
        homogeneous K g (fun _ => 1) (1 + Fintype.card Y) := by
  classical
  let g : Bool ⊕ Bool × Y × Y → A := Sum.elim (bif · then M.det else 1) fun ⟨b, p, q⟩ =>
    (bif b then M p.1.1 p.1.2 else 1) * M⁻¹ p.1.2 q.1.1
  have mem (s) : g s ∈ span K (Set.range g) := subset_span ⟨s, rfl⟩
  refine ⟨g, fun y => ?_⟩
  let U : Matrix V Y A := .of fun i p => if p.1.1 = i then 1 else 0
  let W : Matrix Y V A := .of fun p j => if p.1.2 = j then algebraMap K A (y p) - M p.1.1 p.1.2 else 0
  have changed : (Matrix.of fun i j => combine Y (fun e => M e.1 e.2) (fun e => algebraMap K A (y e)) (i, j)) =
      M + U * W := by
    ext i j
    have elsewhere (p : Y) (ne : p.1 ≠ (i, j)) : U i p * W p j = 0 := by
      simp only [U, W, Matrix.of_apply]
      grind
    by_cases h : (i, j) ∈ Y
    · rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_eq_single ⟨_, h⟩ fun p ne =>
        elsewhere p fun e => ne (Subtype.ext e)]
      simp [combine_apply, h, U, W]
    · rw [Matrix.add_apply, Matrix.mul_apply, sum_eq_zero fun p _ => elsewhere p fun e => h (e ▸ p.2)]
      simp [combine_apply, h]
  rw [changed, Matrix.det_add_mul U W hM, Matrix.mul_assoc]
  refine mul_mem_homogeneous (value_mem_homogeneous (value := g) (degree := fun _ => 1) (.inl true))
    (det_mem_homogeneous rfl fun p q => add_mem ?_ ?_)
  · rw [Matrix.one_apply]
    split_ifs
    exacts [mem (.inl false), zero_mem _]
  · simpa [Matrix.mul_apply, U, W, g, sub_mul, Algebra.smul_def] using
      sub_mem (smul_mem _ (y p) (mem (.inr (false, p, q)))) (mem (.inr (true, p, q)))

theorem specialize_det {k : ℕ} (Y : Set (Fin k × Fin k)) (y : Fin k × Fin k → K) :
    specialize (genericMatrix K k).det Y y = (Matrix.of fun i j => combine Y X (fun e => C (y e)) (i, j)).det := by
  rw [specialize, AlgHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => by simp)

/-- A block of τ entries contributes O(τ √k). -/
theorem determinant_block_le {k : ℕ} {Y : Set (Fin k × Fin k)} (hY : Y.Nonempty) (hr : 1 ≤ r) :
    productBits K (specialize (genericMatrix K k).det Y) r / √r ≤ Y.ncard * (12 * √k) := by
  classical
  have hk : 1 ≤ k := hY.elim fun e _ => e.1.pos
  have hτ : 1 ≤ Y.ncard := (Set.ncard_pos (Set.toFinite _)).2 hY
  have enough {N d : ℕ} (h : N * d ≤ 9 * Y.ncard ^ 2 * k) : 4 * √(N * d) ≤ Y.ncard * (12 * √k) := by
    generalize Y.ncard = τ at h
    have : √(N * d) ≤ 3 * τ * √k := sqrt_le_iff.2 ⟨by positivity, by
      rw [mul_pow, mul_pow, sq_sqrt k.cast_nonneg]
      exact_mod_cast h⟩
    linarith
  obtain small | large := le_total Y.ncard k
  · -- A small block has few parameters. They are rational functions.
    let φ := IsScalarTower.toAlgHom K (MvPolynomial (Fin k × Fin k) K) (FractionRing (MvPolynomial (Fin k × Fin k) K))
    have injective : Function.Injective φ := IsFractionRing.injective _ _
    have nonzero : (genericMatrix K k).det ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin k) K
    obtain ⟨g, parameters⟩ := exists_parameters (K := K) (M := φ.mapMatrix (genericMatrix K k))
      (φ.map_det (genericMatrix K k) ▸ ((map_ne_zero_iff φ injective).2 nonzero).isUnit) Y
    rw [← productBits_comp φ injective]
    refine (productBits_le_of_homogeneous (g := g) (Nat.le_add_right 1 (Fintype.card Y)) hr fun y => ?_).trans (enough ?_)
    · convert parameters y using 1
      rw [Function.comp_apply, specialize_det, AlgHom.map_det]
      exact congrArg _ (Matrix.ext fun i j => apply_ite φ _ _ _)
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ← Nat.card_eq_fintype_card (α := Y),
        Nat.card_coe_set_eq]
      calc _ ≤ (4 * Y.ncard ^ 2) * (2 * k) := Nat.mul_le_mul (by nlinarith only [hτ]) (by omega)
        _ ≤ _ := by linarith [Nat.zero_le (Y.ncard ^ 2 * k)]
  · -- For a large block it is enough that the determinant has degree `k` and `k²` variables.
    refine (productBits_le_of_homogeneous (g := fun s : Option (Fin k × Fin k) => s.elim 1 X) hk hr fun y => ?_).trans
      (enough ?_)
    · rw [specialize_det]
      refine det_mem_homogeneous (Fintype.card_fin k) fun i j => ?_
      by_cases h : (i, j) ∈ Y
      · rw [Matrix.of_apply, combine_of_mem h, ← mul_one (C _), ← smul_eq_C_mul]
        exact smul_mem _ _ (subset_span ⟨none, rfl⟩)
      · rw [Matrix.of_apply, combine_of_notMem h]
        exact subset_span ⟨some (i, j), rfl⟩
    · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right k (by nlinarith only [large, hk])

end Determinant

end Nechiporuk
