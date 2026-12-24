import Mathlib

/-!
# The algebra `R = K[e₁, …, e_d] / (e₁², …, e_d²)`

The monomials that survive in the quotient are the products `e_S` of distinct symbols, so an element has one coefficient
for each set `S`.
-/

noncomputable section

namespace PartitionRank

open Finset
open MvPolynomial (X monomial)

/-- The paper's algebra `R`, with one symbol of square zero for each element of `ι`. -/
def Jet (ι K : Type) [Field K] : Type :=
  MvPolynomial ι K ⧸ Ideal.span (Set.range fun i => (X i ^ 2 : MvPolynomial ι K))
deriving CommRing, Algebra K

namespace Jet

variable {ι K : Type} [Field K]

/-- The class of a polynomial. -/
def mk : MvPolynomial ι K →ₐ[K] Jet ι K := Ideal.Quotient.mkₐ K _

theorem mk_surjective : Function.Surjective (mk : MvPolynomial ι K → Jet ι K) := Ideal.Quotient.mk_surjective

/-- The symbol `e_i`. -/
def e (i : ι) : Jet ι K := mk (X i)

theorem e_sq (i : ι) : (e i ^ 2 : Jet ι K) = 0 :=
  (map_pow mk _ 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))

/-! ## Coefficients -/

/-- The exponents of the monomial `e_S`. -/
def exponent (S : Finset ι) : ι →₀ ℕ := ∑ i ∈ S, .single i 1

variable [DecidableEq ι] (S : Finset ι)

theorem exponent_apply (i : ι) : exponent S i = if i ∈ S then 1 else 0 := by simp [exponent, Finsupp.single_apply]

@[simp] theorem support_exponent : (exponent S).support = S := by ext; simp [exponent_apply]

theorem mk_eq_zero {f : MvPolynomial ι K} : mk f = 0 ↔ ∀ S, f.coeff (exponent S) = 0 := by
  have squares : (Set.range fun i : ι => X i ^ 2) = (monomial · (1 : K)) '' Set.range (Finsupp.single · 2) := by
    simp only [MvPolynomial.X_pow_eq_monomial, ← Set.range_comp, Function.comp_def]
  refine Ideal.Quotient.eq_zero_iff_mem.trans ?_
  simp only [squares, MvPolynomial.mem_ideal_span_monomial_image, Set.exists_range_iff, Finsupp.single_le_iff,
    MvPolynomial.mem_support_iff]
  refine ⟨fun h S => by have := h (exponent S); grind [exponent_apply], fun h s ne => ?_⟩
  contrapose! ne with squarefree
  rw [← h s.support]
  congr 1
  ext i
  grind [exponent_apply]

/-- The coefficient of `e_S`. -/
def coeff : Jet ι K →ₗ[K] K :=
  ((Ideal.span (Set.range fun i : ι => (X i ^ 2 : MvPolynomial ι K))).restrictScalars K).liftQ
    (MvPolynomial.lcoeff K (exponent S)) fun _ h => mk_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2 h) S

theorem coeff_mk (f : MvPolynomial ι K) : coeff S (mk f) = f.coeff (exponent S) := rfl

theorem eq_zero_of_coeff {a : Jet ι K} (h : ∀ S, coeff S a = 0) : a = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  simpa only [mk_eq_zero, coeff_mk] using h

theorem coeff_prod_e (T : Finset ι) : coeff S (∏ i ∈ T, e i : Jet ι K) = if S = T then 1 else 0 := by
  have : ∏ i ∈ T, e i = mk (monomial (exponent T) (1 : K)) := by
    rw [exponent, MvPolynomial.monomial_sum_one, map_prod]; rfl
  simp [this, coeff_mk, (Function.LeftInverse.injective support_exponent).eq_iff, eq_comm]

theorem coeff_one : coeff S (1 : Jet ι K) = if S = ∅ then 1 else 0 := coeff_prod_e S ∅

theorem coeff_e (i : ι) : coeff S (e i : Jet ι K) = if S = {i} then 1 else 0 := by rw [← coeff_prod_e, prod_singleton]

@[simp] theorem coeff_algebraMap (c : K) : coeff S (algebraMap K (Jet ι K) c) = if S = ∅ then c else 0 := by
  simp [Algebra.algebraMap_eq_smul_one, coeff_one]

theorem coeff_mul (a b : Jet ι K) : coeff S (a * b) = ∑ T ∈ S.powerset, coeff T a * coeff (S \ T) b := by
  obtain ⟨f, rfl⟩ := mk_surjective a
  obtain ⟨g, rfl⟩ := mk_surjective b
  simp only [← map_mul, coeff_mk, MvPolynomial.coeff_mul]
  refine (sum_nbij' (fun T => (exponent T, exponent (S \ T))) (·.1.support) ?_ ?_ (by simp) ?_ fun _ _ => rfl).symm
  all_goals
    simp only [HasAntidiagonal.mem_antidiagonal, mem_powerset, subset_iff, Prod.ext_iff, Finsupp.ext_iff,
      Finsupp.add_apply, exponent_apply]
    grind

/-- The coefficients of a product of one factor `a_i + b_i e_i` for each symbol. -/
theorem coeff_prod_linear [Fintype ι] (a b : ι → K) :
    coeff S (∏ i, (b i • e i + algebraMap K _ (a i)) : Jet ι K) = ∏ i, if i ∈ S then b i else a i := by
  have term (T : Finset ι) : (∏ i ∈ T, b i • e i) * ∏ i ∈ Tᶜ, algebraMap K (Jet ι K) (a i) =
      ((∏ i ∈ T, b i) * ∏ i ∈ Tᶜ, a i) • ∏ i ∈ T, e i := by
    simp only [Algebra.smul_def, map_mul, map_prod, prod_mul_distrib]
    ring
  simp only [Fintype.prod_add, term, map_sum, map_smul, smul_eq_mul, coeff_prod_e, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true, prod_ite]
  congr 2 <;> ext <;> simp

/-- The products `e_S` form a basis of `R`. -/
def equivFun [Fintype ι] : Jet ι K ≃ₗ[K] Finset ι → K :=
  .ofBijective (.pi coeff) ⟨(injective_iff_map_eq_zero _).2 fun _ h => eq_zero_of_coeff (congrFun h ·),
    fun c => ⟨∑ T, c T • ∏ i ∈ T, e i, by ext; simp [coeff_prod_e]⟩⟩

instance [Fintype ι] [Finite K] : Finite (Jet ι K) := .of_injective _ (equivFun (ι := ι) (K := K)).injective

/-! ## The maximal ideal -/

/-- The constant term. -/
def const : Jet ι K →ₐ[K] K := .ofLinearMap (coeff ∅) (by simp [coeff_one]) (by simp [coeff_mul])

theorem const_apply (a : Jet ι K) : const a = coeff ∅ a := rfl

@[simp] theorem const_e (i : ι) : const (e i : Jet ι K) = 0 := by simp [const_apply, coeff_e]

variable (ι K)

/-- The maximal ideal `𝔪`. -/
abbrev maximalIdeal : Ideal (Jet ι K) := RingHom.ker (const (ι := ι) (K := K))

variable [Fintype ι]

/-- The maximal ideal is nilpotent, since every term of an element of `𝔪^N` has at least `N` symbols. -/
theorem maximalIdeal_pow : maximalIdeal ι K ^ (Fintype.card ι + 1) = ⊥ := by
  suffices ∀ N, ∀ a ∈ maximalIdeal ι K ^ N, ∀ S : Finset ι, #S < N → coeff S a = 0 from
    eq_bot_iff.2 fun a ha => eq_zero_of_coeff fun S => this _ a ha S (Nat.lt_succ_of_le (card_le_univ S))
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    intro a ha S hS
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) (by simp +contextual)
    refine (coeff_mul ..).trans (sum_eq_zero fun T hT => ?_)
    obtain rfl | proper := (mem_powerset.1 hT).eq_or_lt
    · rw [Finset.sdiff_self, ← const_apply, RingHom.mem_ker.1 hb, mul_zero]
    · rw [ih a ha T (by have := card_lt_card proper; omega), zero_mul]

theorem finrank_maximalIdeal [Finite K] : Module.finrank K (maximalIdeal ι K) + 1 = 2 ^ Fintype.card ι := by
  have := (const (ι := ι) (K := K)).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun c => ⟨algebraMap K _ c, by simp⟩, equivFun.finrank_eq, finrank_top,
    Module.finrank_self, Module.finrank_pi, Fintype.card_finset, add_comm] at this
  exact this

end Jet

end PartitionRank
