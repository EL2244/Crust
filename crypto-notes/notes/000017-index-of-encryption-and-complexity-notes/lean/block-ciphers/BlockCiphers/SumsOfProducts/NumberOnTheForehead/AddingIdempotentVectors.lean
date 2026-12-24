import BlockCiphers.SumsOfProducts.NumberOnTheForehead.LinearSplittingAndInterpolation

/-! Over a large enough finite field of characteristic two, a polynomial of bounded degree in `v` times a polynomial
in idempotents `w` is a sum, over nonzero `μ`, of products of two polynomials in `v + μ • w` (`exists_load`). Each
new factor depends linearly on the corresponding old factor. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]

/-- For polynomials of degree at most `d` with a prescribed value at zero and with values in prescribed
spaces, the coefficients can be taken to depend linearly on the value at zero. -/
theorem exists_coeffs {T : Type} (τ : T → K) (W : T → Submodule K R) (d : ℕ) : ∃ P : Submodule K R,
    (∀ f, IsPolyFun d f → (∀ t, f (algebraMap K R (τ t)) ∈ W t) → f 0 ∈ P) ∧
      ∃ ϖ : Fin (d + 1) → R →ₗ[K] R, ∀ u ∈ P, ϖ 0 u = u ∧ ∀ t, ∑ j, τ t ^ j.val • ϖ j u ∈ W t := by
  let L : Submodule K (R × (Fin (d + 1) → R)) :=
    { carrier := {x | x.2 0 = x.1 ∧ ∀ t, ∑ j, τ t ^ j.val • x.2 j ∈ W t}
      zero_mem' := by simp
      add_mem' := fun hx hy => ⟨congrArg₂ (· + ·) hx.1 hy.1, fun t => by
        simpa [Finset.sum_add_distrib] using add_mem (hx.2 t) (hy.2 t)⟩
      smul_mem' := fun c _ hx => ⟨congrArg (c • ·) hx.1, fun t => by
        simpa [Finset.smul_sum, smul_comm c] using (W t).smul_mem c (hx.2 t)⟩ }
  refine ⟨_, ?_, exists_linear_choice L le_rfl⟩
  rintro f ⟨p, hp, hf⟩ hW
  refine ⟨(f 0, fun j => p.coeff j), ⟨by simp [hf, Polynomial.coeff_zero_eq_eval_zero], fun t => ?_⟩, rfl⟩
  have := hW t
  rw [hf, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range] at this
  simpa only [Algebra.smul_def, map_pow, mul_comm] using this

/-- Polynomials in `a + θ b`, viewed as polynomials in `θ`: their coefficients. -/
theorem exists_coeffs_affine {T : Type} (τ : T → K) {W : T → Submodule K R} (h1 : ∀ t, 1 ≤ W t) (U : Submodule K R)
    {a b : ι → R} (hW : ∀ t i, a i + τ t • b i ∈ W t) (d : ℕ) : ∃ ϖ : Fin (d + 1) → R →ₗ[K] R,
      ∀ u ∈ U * aff K a ^ d, ϖ 0 u = u ∧ ∀ t, ∑ j, τ t ^ j.val • ϖ j u ∈ U * W t ^ d := by
  obtain ⟨P, hP, ϖ, hϖ⟩ := exists_coeffs τ (fun t => U * W t ^ d) d
  have hid : IsPolyFun 1 fun θ : R => θ := ⟨.X, Polynomial.natDegree_X_le, by simp⟩
  have hU : U * aff K a ^ d ≤ P := mul_aff_pow_le fun u hu l hl => by
    have poly := isPolyFun_prod (fun i => (IsPolyFun.const 1 (a i)).add (hid.mul_const (b i))) hl
    simpa using hP _ ((poly.const_mul u).mono (mul_one d).le) fun t => Submodule.mul_mem_mul hu <|
      pow_le_pow_left' (aff_le.2 ⟨h1 t, fun i => Algebra.smul_def (τ t) (b i) ▸ hW t i⟩) d (prod_mem_aff_pow hl)
  exact ⟨ϖ, fun u hu => hϖ u (hU hu)⟩

theorem mul_alg_le_mul_aff_pow [Fintype ι] (U : Submodule K R) {w : ι → R} (hw : ∀ i, IsIdempotentElem (w i)) :
    U * (alg K w).toSubmodule ≤ U * aff K w ^ Fintype.card ι :=
  mul_alg_le_of_idempotent hw fun _ hu s => Submodule.mul_mem_mul hu (Finset.prod_map_val s w ▸ prod_mem_aff_pow (l := s.val) s.card_le_univ)

variable [CharP K 2]

/-- Idempotents are fixed by powers of the Frobenius map. -/
theorem add_smul_pow (v : R) {w : R} (hw : IsIdempotentElem w) (μ : Kˣ) (a : ℕ) :
    w + ((μ : K)⁻¹ ^ 2 ^ a) • v ^ 2 ^ a = ((μ : K)⁻¹ ^ 2 ^ a) • (v + (μ : K) • w) ^ 2 ^ a := by
  nontriviality R
  have := charP_of_injective_algebraMap (algebraMap K R).injective 2
  rw [add_pow_char_pow, smul_pow, hw.pow_eq (Nat.two_pow_pos a).ne', smul_add, smul_smul, ← mul_pow,
    inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul, add_comm]

variable [Fintype K] [Fintype Kˣ]

theorem sum_units_pow_mul_inv_pow {i i' : ℕ} (hi : i + 1 < Fintype.card K) (hi' : i' + 1 < Fintype.card K) :
    ∑ μ : Kˣ, (μ : K) ^ i * (μ : K)⁻¹ ^ i' = if i = i' then 1 else 0 := by
  classical
  have hpow (μ : Kˣ) : (μ : K) ^ i * (μ : K)⁻¹ ^ i' = (μ : K) ^ (i + (Fintype.card K - 1 - i')) := by
    rw [pow_add, pow_sub₀ _ μ.ne_zero (by omega), FiniteField.pow_card_sub_one_eq_one _ μ.ne_zero, one_mul, inv_pow]
  have hdvd : Fintype.card K - 1 ∣ i + (Fintype.card K - 1 - i') ↔ i = i' :=
    ⟨fun h => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega); omega, fun h => by
      rw [show i + (Fintype.card K - 1 - i') = Fintype.card K - 1 by omega]⟩
  simp only [hpow]
  convert (FiniteField.sum_pow_units K (i + (Fintype.card K - 1 - i'))).trans (if_congr hdvd (CharTwo.neg_eq 1) rfl)

/-- The constant term obtained on multiplying a polynomial in `μ` of degree less than `Q` by a polynomial
in `μ⁻¹ ^ Q`. -/
theorem sum_units_mul {Q e V : ℕ} (he : e < Q) (hV : 1 ≤ V) (hK : Q * V + 1 < Fintype.card K) (c : Fin (e + 1) → R)
    (c' : Fin (V + 1) → R) :
    ∑ μ : Kˣ, (∑ j, (μ : K) ^ j.val • c j) * ∑ j, ((μ : K)⁻¹ ^ Q) ^ j.val • c' j = c 0 * c' 0 := by
  have hsum (j : Fin (e + 1)) (j' : Fin (V + 1)) :
      ∑ μ : Kˣ, (μ : K) ^ j.val * ((μ : K)⁻¹ ^ Q) ^ j'.val = if (j, j') = (0, 0) then 1 else 0 := by
    have hQ : Q ≤ Q * V := Nat.le_mul_of_pos_right Q hV
    have hj' : Q * j' ≤ Q * V := Nat.mul_le_mul_left Q (Nat.le_of_lt_succ j'.2)
    simp only [← pow_mul]
    rw [sum_units_pow_mul_inv_pow (by omega) (by omega)]
    refine if_congr ⟨fun h => ?_, fun h => by simp_all⟩ rfl rfl
    have h0 : j.val = 0 := Nat.eq_zero_of_dvd_of_lt ⟨_, h⟩ (by omega)
    have h0' : j'.val = 0 := (Nat.mul_eq_zero.1 (h.symm.trans h0)).resolve_left (by omega)
    exact Prod.ext (Fin.ext h0) (Fin.ext h0')
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm, Finset.sum_comm (s := (Finset.univ : Finset Kˣ)),
    ← Finset.sum_smul, hsum]
  simp [ite_and]

theorem exists_load [Fintype ι] (U U' : Submodule K R) (v : ι → R) {w : ι → R} (hw : ∀ i, IsIdempotentElem (w i))
    {a e : ℕ} (he : e < 2 ^ a) (hι : 1 ≤ Fintype.card ι) (hK : 2 ^ a * Fintype.card ι + 1 < Fintype.card K) :
    ∃ π π' : Kˣ → R →ₗ[K] R,
      (∀ μ : Kˣ, ∀ u ∈ U * aff K v ^ e, π μ u ∈ U * aff K (v + (μ : K) • w) ^ e) ∧
      (∀ μ : Kˣ, ∀ u' ∈ U' * (alg K w).toSubmodule,
        π' μ u' ∈ U' * aff K (v + (μ : K) • w) ^ (2 ^ a * Fintype.card ι)) ∧
      ∀ u ∈ U * aff K v ^ e, ∀ u' ∈ U' * (alg K w).toSubmodule, u * u' = ∑ μ, π μ u * π' μ u' := by
  obtain ⟨ϖ, hϖ⟩ := exists_coeffs_affine (fun μ : Kˣ => (μ : K)) (fun μ => one_le_aff (v + (μ : K) • w)) U
    (fun μ i => mem_aff (v + (μ : K) • w) i) e
  obtain ⟨ϖ', hϖ'⟩ := exists_coeffs_affine (fun μ : Kˣ => (μ : K)⁻¹ ^ 2 ^ a)
    (fun μ => aff_pow_mono (v + (μ : K) • w) (Nat.zero_le (2 ^ a))) U' (a := w) (b := fun i => v i ^ 2 ^ a)
    (fun μ i => add_smul_pow (v i) (hw i) μ a ▸
      Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (mem_aff (v + (μ : K) • w) i) _)) (Fintype.card ι)
  replace hϖ' := fun u' hu' => hϖ' u' (mul_alg_le_mul_aff_pow U' hw hu')
  refine ⟨fun μ => ∑ j, (μ : K) ^ j.val • ϖ j, fun μ => ∑ j, ((μ : K)⁻¹ ^ 2 ^ a) ^ j.val • ϖ' j,
    fun μ u hu => ?_, fun μ u' hu' => ?_, fun u hu u' hu' => ?_⟩ <;>
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  · exact (hϖ u hu).2 μ
  · exact (pow_mul (aff K (v + (μ : K) • w)) _ _).symm ▸ (hϖ' u' hu').2 μ
  · rw [sum_units_mul he hι hK, (hϖ u hu).1, (hϖ' u' hu').1]

end Pke.Keys.Forehead
