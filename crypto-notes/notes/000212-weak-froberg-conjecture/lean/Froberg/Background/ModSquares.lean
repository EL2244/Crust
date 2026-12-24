import Froberg.Background.Forms
/-!
# The ring Rₙ

The squarefree monomials x_T are a basis of Rₙ, so its Hilbert series is (1 + z)^n.
-/
noncomputable section
namespace Froberg.ModSquares
open Module Submodule MvPolynomial

variable {F : Type*} [Field F] {n d : ℕ}

variable (F) in
/-- The variable xⱼ. -/
def var (j : Fin n) : ModSquares F n := mk F n (X j)

variable (F) in
/-- The monomial x_T. -/
def mono (T : Finset (Fin n)) : ModSquares F n := ∏ j ∈ T, var F j

theorem mk_surjective : Function.Surjective (mk F n) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero {p : Poly F n} : mk F n p = 0 ↔ p ∈ Ideal.span (Set.range fun j => (X j : Poly F n) ^ 2) :=
  Ideal.Quotient.eq_zero_iff_mem

@[simp] theorem var_mul_self (j : Fin n) : var F j * var F j = 0 := by
  rw [var, ← map_mul, ← sq]
  exact mk_eq_zero.2 (Ideal.subset_span ⟨j, rfl⟩)

theorem var_mem (j : Fin n) : var F j ∈ forms F n 1 := mem_map_of_mem (isHomogeneous_X F j)

/-- A homomorphism on S descends to Rₙ if it sends the variables to elements of square zero. -/
def descend {A : Type*} [Ring A] [Algebra F A] (φ : Poly F n →ₐ[F] A) (h : ∀ j, φ (X j) * φ (X j) = 0) :
    ModSquares F n →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ φ fun _ hp => Ideal.span_le (I := RingHom.ker φ) |>.2
    (Set.range_subset_iff.2 fun j => by simpa [sq] using h j) hp

@[simp] theorem descend_var {A : Type*} [Ring A] [Algebra F A] (φ : Poly F n →ₐ[F] A) (h) (j : Fin n) :
    descend φ h (var F j) = φ (X j) := rfl

/-! ## The squarefree monomials -/

/-- The exponents of x_T. -/
def exponents (T : Finset (Fin n)) : Fin n →₀ ℕ := ∑ j ∈ T, Finsupp.single j 1

theorem exponents_apply (T : Finset (Fin n)) (j : Fin n) : exponents T j = if j ∈ T then 1 else 0 := by
  simp [exponents, Finsupp.single_apply]

theorem degree_exponents (T : Finset (Fin n)) : (exponents T).degree = T.card := by simp [exponents]

theorem mk_monomial (T : Finset (Fin n)) : mk F n (monomial (exponents T) 1) = mono F T := by
  rw [exponents, monomial_sum_one, map_prod]
  rfl

theorem mono_mem (T : Finset (Fin n)) : mono F T ∈ forms F n T.card :=
  ⟨_, isHomogeneous_monomial 1 (degree_exponents T), mk_monomial T⟩

theorem forms_le {E : Submodule F (ModSquares F n)} (h : ∀ T : Finset (Fin n), T.card = d → mono F T ∈ E) :
    forms F n d ≤ E := by
  refine map_le_iff_le_comap.2 (Poly.forms_le fun μ hμ => show mk F n _ ∈ E from ?_)
  by_cases square : ∃ j, 2 ≤ μ j
  · obtain ⟨j, hj⟩ := square
    rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hj), monomial_add_single, map_mul, map_pow, sq,
      ← var, var_mul_self, mul_zero]
    exact zero_mem E
  · obtain ⟨T, rfl⟩ : ∃ T, μ = exponents T := ⟨μ.support, Finsupp.ext fun j => by
      have := not_exists.1 square j
      simp only [exponents_apply, Finsupp.mem_support_iff]
      split_ifs <;> omega⟩
    rw [mk_monomial]
    exact h T (degree_exponents T ▸ hμ)

/-- The coefficient of x_T is well defined modulo the squares. -/
theorem exists_coeff (T : Finset (Fin n)) :
    ∃ c : ModSquares F n →ₗ[F] F, ∀ U, c (mono F U) = if U = T then 1 else 0 := by
  have vanishes (p : Poly F n) (hp : mk F n p = 0) : p.coeff (exponents T) = 0 := by
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 (mk_eq_zero.1 hp)
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_eq_mul, X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
    rw [Finsupp.single_le_iff, exponents_apply]
    split_ifs <;> omega
  obtain ⟨L, hL⟩ := (mk F n).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  refine ⟨lcoeff F (exponents T) ∘ₗ L, fun U => ?_⟩
  have := vanishes (L (mono F U) - monomial (exponents U) 1)
    (by rw [map_sub, mk_monomial, sub_eq_zero]; exact LinearMap.congr_fun hL _)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at this
  refine this.trans (if_congr ⟨fun h => Finset.ext fun j => ?_, congrArg _⟩ rfl rfl)
  have := DFunLike.congr_fun h j
  rw [exponents_apply, exponents_apply] at this
  grind

theorem linearIndependent_mono : LinearIndependent F (mono F (n := n)) :=
  Fintype.linearIndependent_iff.2 fun g hg T => by
    obtain ⟨c, hc⟩ := exists_coeff (F := F) T
    simpa [hc] using congrArg c hg

instance : Nontrivial (ModSquares F n) := ⟨⟨_, _, (linearIndependent_mono (F := F)).ne_zero ∅⟩⟩

/-! ## The grading -/

instance : ConnectedGrading (forms F n) :=
  .map (mk F n) mk_surjective <| by
    rw [show RingHom.ker (mk F n) = _ from Ideal.ext fun _ => mk_eq_zero]
    exact Ideal.homogeneous_span _ _ (Set.forall_mem_range.2 fun j => ⟨2, isHomogeneous_X_pow j 2⟩)

theorem generates : Generates (forms F n) fun j => LinearMap.mulLeft F (var F j) where
  raises j e _ ha := add_comm 1 e ▸ SetLike.mul_mem_graded (var_mem j) ha
  spans e E h := map_le_iff_le_comap.2 (Poly.generates.spans e _ fun j p hp => by
    simpa [var] using h j _ (mem_map_of_mem hp))

theorem finrank_forms (e : ℕ) : finrank F (forms F n e) = n.choose e := by
  have : forms F n e = span F (Set.range (mono F ∘ (Subtype.val : Finset.univ.powersetCard e → Finset (Fin n)))) :=
    le_antisymm (forms_le fun T hT => subset_span ⟨⟨T, by simp [hT]⟩, rfl⟩)
      (span_le.2 (Set.range_subset_iff.2 fun ⟨T, hT⟩ => by
        obtain rfl := (Finset.mem_powersetCard.1 hT).2
        exact mono_mem T))
  rw [this, finrank_span_eq_card (linearIndependent_mono.comp _ Subtype.val_injective), Fintype.card_coe]
  simp

/-! ## Substitution -/

section
variable {A : Type*} [CommRing A] [Algebra F A]

variable (F) in
/-- The homomorphism that substitutes elements of square zero for the variables. -/
def subst (y : Fin n → A) (h : ∀ j, y j * y j = 0) : ModSquares F n →ₐ[F] A :=
  descend (aeval y) (by simpa using h)

@[simp] theorem subst_var (y : Fin n → A) (h) (j : Fin n) : subst F y h (var F j) = y j := by simp [subst]

theorem subst_mono (y : Fin n → A) (h) (T : Finset (Fin n)) : subst F y h (mono F T) = ∏ j ∈ T, y j := by
  simp [mono]
end

end Froberg.ModSquares
