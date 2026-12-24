import Foundations.Math.Counting
import Foundations.Math.Hasse
import Foundations.Extra

/-! # Strings as polynomials

As in the proof of Lemma 17.7, a string `u` is read as the coefficients of a polynomial in several variables (`toPoly`).
If the exponents are distinct and below `2 ^ n` in each variable, then for each position `p` a linear map recovers
`μ * u p` from `μ ^ 2 ^ n` times this polynomial (`exists_extract`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open MvPolynomial Finset

variable {σ I J : Type} [Fintype σ] [DecidableEq σ]

/-- The exponent vector given by a point of the cube of side `ν`. -/
noncomputable def toExp {ν : ℕ} : (σ → Fin ν) ↪ (σ →₀ ℕ) :=
  ⟨fun v => Finsupp.equivFunOnFinite.symm fun j => v j, fun _ _ h =>
    funext fun j => Fin.ext (DFunLike.congr_fun h j)⟩

omit [DecidableEq σ] in
@[simp] theorem toExp_apply {ν : ℕ} (v : σ → Fin ν) (j : σ) : toExp v j = v j := rfl

omit [DecidableEq σ] in
theorem card_support_toExp {ν : ℕ} (v : σ → Fin ν) : (toExp v).support.card = #{j | (v j : ℕ) ≠ 0} :=
  congrArg card (Finset.ext (by simp))

/-- The set of exponent vectors whose coordinates are all less than `ν`. -/
noncomputable def cube (σ : Type) [Fintype σ] [DecidableEq σ] (ν : ℕ) : Finset (σ →₀ ℕ) :=
  univ.map (toExp (ν := ν))

theorem mem_cube {ν : ℕ} {m : σ →₀ ℕ} : m ∈ cube σ ν ↔ ∀ j, m j < ν := by
  simp only [cube, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨v, hv⟩ j => hv ▸ (v j).2, fun h => ⟨fun j => ⟨m j, h j⟩, Finsupp.ext fun _ => rfl⟩⟩

/-- The points of the cube that have at most `c` nonzero coordinates. They are the orders of the derivatives that the
exposing map lists. -/
abbrev Sparse (σ : Type) [Fintype σ] (ν c : ℕ) : Type := {i : σ → Fin ν // #{j | (i j : ℕ) ≠ 0} ≤ c}

/-- There are few derivatives in at most `c` variables, which keeps the exposing map short. -/
theorem card_sparse_le (ν c : ℕ) : Fintype.card (Sparse σ ν c) ≤ (Fintype.card σ * ν + 1) ^ c := by
  have := card_le_pow_of_injOn (S := (univ : Finset (Sparse σ ν c))) (A := univ ×ˢ range ν) (e := c)
    (fun i => (toExp i.1).graph)
    (((Finsupp.graph_injective _ _).comp toExp.injective).comp Subtype.val_injective).injOn
    (fun i _ p hp => by simp [← (Finsupp.mk_mem_graph_iff.1 hp).1])
    fun i _ => (card_map _).trans_le ((card_support_toExp _).trans_le i.2)
  simpa using this

variable [Fintype I] [Fintype J]

/-- The polynomial of a string: bit `p` serves as the coefficient of `Y ^ x p`. -/
noncomputable def toPoly (x : I → σ →₀ ℕ) : (I → F2) →ₗ[F2] MvPolynomial σ F2 :=
  ∑ p, monomial (x p) ∘ₗ LinearMap.proj p

omit [Fintype σ] [DecidableEq σ] in
theorem toPoly_apply (x : I → σ →₀ ℕ) (u : I → F2) : toPoly x u = ∑ p, monomial (x p) (u p) := by
  simp [toPoly]

omit [Fintype σ] in
/-- The coefficients of the polynomial are the bits of the string. -/
theorem coeff_toPoly {x : I → σ →₀ ℕ} (hx : x.Injective) (u : I → F2) (p : I) : (toPoly x u).coeff (x p) = u p := by
  classical
  simp [toPoly_apply, coeff_sum, coeff_monomial, hx.eq_iff]

/-- A derivative vanishes if its order exceeds the degree in some variable. -/
theorem hasse_toPoly_eq_zero {ν : ℕ} {x : I → σ →₀ ℕ} (hx : ∀ p j, x p j < ν) (u : I → F2) {i : σ →₀ ℕ}
    (hi : i ∉ cube σ ν) : hasse i (toPoly x u) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 (mt mem_cube.2 hi)
  rw [toPoly_apply, map_sum]
  refine sum_eq_zero fun p _ => ?_
  rw [hasse_monomial, mchoose, prod_eq_zero (mem_univ j), mul_zero, map_zero]
  rw [Nat.choose_eq_zero_of_lt ((hx p j).trans_le (not_lt.1 hj)), Nat.cast_zero]

omit [DecidableEq σ] in
/-- A linear map recovers `μ * u p` from `μ ^ 2 ^ n` times the polynomial of `u`. Over F₂ the exponents of `μ ^ 2 ^ n`
are multiples of `2 ^ n`, so the exponents of the product modulo `2 ^ n` tell the bits of `u` apart. -/
theorem exists_extract {n : ℕ} {x : I → σ →₀ ℕ} (hx : x.Injective) (hlt : ∀ p j, x p j < 2 ^ n) (p : I) :
    ∃ ρ : MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2,
      ∀ μ u, ρ (μ ^ 2 ^ n * toPoly x u) = μ * algebraMap F2 _ (u p) := by
  classical
  -- Keep the monomials whose exponents are x p modulo 2 ^ n, and divide the exponents by 2 ^ n.
  let ρ : MvPolynomial σ F2 →ₗ[F2] MvPolynomial σ F2 := (basisMonomials σ F2).constr F2 fun m =>
    if ∀ j, m j % 2 ^ n = x p j then monomial (m.mapRange (· / 2 ^ n) (by simp)) 1 else 0
  have hρ : ∀ e q c, ρ (monomial (2 ^ n • e + x q) c) = if q = p then monomial e c else 0 := fun e q c => by
    have h : ∀ j, (2 ^ n • e + x q) j % 2 ^ n = x q j := fun j => by
      simp [Nat.mod_eq_of_lt (hlt q j)]
    have h' : (2 ^ n • e + x q).mapRange (· / 2 ^ n) (by simp) = e := by
      ext j
      simp [Nat.mul_add_div, Nat.div_eq_of_lt (hlt q j)]
    rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul]
    erw [Module.Basis.constr_basis (basisMonomials σ F2)]
    simp only [h, h', ← Finsupp.ext_iff, hx.eq_iff]
    split_ifs <;> simp [smul_monomial]
  -- Raising to the power 2 ^ n is additive, so it suffices to test monomials μ.
  refine ⟨ρ, fun μ u => ?_⟩
  induction μ using MvPolynomial.induction_on' with
  | monomial e c =>
    simp only [monomial_pow, toPoly_apply, mul_sum, monomial_mul_monomial, map_sum, hρ, ZMod.pow_card_pow,
      sum_ite_eq', mem_univ, ite_true, algebraMap_eq, C_apply, add_zero]
  | add μ μ' h h' => rw [add_pow_char_pow, add_mul, map_add, h, h', add_mul]

end Pke.NormalForm
