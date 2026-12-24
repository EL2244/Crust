import SumsOfProducts.Knowledge

/-!
# Sections of polynomials

Every polynomial is `∑ a, Y ^ a * v_a (Y ^ N)` in exactly one way, where `a` runs over the exponents below `N`. The
`v_a` are its sections, and the maps `v ↦ v_a` are the Cartier operators. Over `𝔽₂`, and for a power of two `N`, the
substitution of `Y ^ N` for `Y` is the `N`-th power.
-/

noncomputable section

namespace SumsOfProducts.Referee

open MvPolynomial

/-- The polynomials over `𝔽₂` in `q` variables. -/
abbrev Poly (q : ℕ) := MvPolynomial (Fin q) 𝔽₂

variable {q N N' b : ℕ} {u v : Poly q}

/-- A tuple of numbers below `N`, as the exponents of a monomial. -/
def exponents (a : Fin q → Fin N) : Fin q →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i

@[simp] theorem exponents_apply (a : Fin q → Fin N) (i : Fin q) : exponents a i = a i := rfl

theorem exists_last_digits (s : Fin q →₀ ℕ) : ∃ (t : Fin q →₀ ℕ) (a : Fin q → Fin 2), s = 2 • t + exponents a := by
  refine ⟨s.mapRange (· / 2) rfl, fun i => ⟨s i % 2, by omega⟩, Finsupp.ext fun i => ?_⟩
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, exponents_apply]
  omega

theorem digits_inj {s t : Fin q →₀ ℕ} {a a' : Fin q → Fin N} :
    N • s + exponents a = N • t + exponents a' ↔ s = t ∧ a = a' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  have each (i) : N * s i + a i = N * t i + a' i := by simpa using DFunLike.congr_fun h i
  obtain rfl : a = a' := funext fun i => Fin.ext <| by
    simpa [Nat.mod_eq_of_lt (a i).2, Nat.mod_eq_of_lt (a' i).2] using congrArg (· % N) (each i)
  exact ⟨Finsupp.ext fun i => Nat.eq_of_mul_eq_mul_left (a i).pos (Nat.add_right_cancel (each i)), rfl⟩

theorem exponents_inj {a a' : Fin q → Fin N} : exponents a = exponents a' ↔ a = a' := by
  simpa using digits_inj (s := 0) (t := 0) (a := a) (a' := a')

/-! ## Bounded degrees -/

variable (q) in
/-- The polynomials of degree below `N` in each variable. -/
def box (N : ℕ) : Submodule 𝔽₂ (Poly q) := restrictSupport 𝔽₂ {s | ∀ i, s i < N}

theorem mem_box : v ∈ box q N ↔ ∀ (s : Fin q →₀ ℕ) i, N ≤ s i → v.coeff s = 0 := by
  simp only [box, mem_restrictSupport_iff, Set.subset_def, Finset.mem_coe, mem_support_iff]
  exact ⟨fun h s i large => not_not.1 fun ne => (h s ne i).not_ge large, fun h s ne i => not_le.1 (mt (h s i) ne)⟩

theorem box_mono (h : N ≤ N') : box q N ≤ box q N' := restrictSupport_mono 𝔽₂ fun _ small i => (small i).trans_le h

theorem monomial_mem_box (a : Fin q → Fin N) : monomial (exponents a) 1 ∈ box q N :=
  (monomial_mem_restrictSupport 𝔽₂).2 (.inl fun i => (a i).2)

theorem mul_mem_box {M : ℕ} (hu : u ∈ box q N) (hv : v ∈ box q N') (h : N + N' ≤ M + 1) : u * v ∈ box q M := by
  refine restrictSupport_mono 𝔽₂ ?_ ((restrictSupport_add 𝔽₂ _ _).ge (Submodule.mul_mem_mul hu hv))
  rintro _ ⟨s, hs, t, ht, rfl⟩ i
  show s i + t i < M
  linarith [hs i, ht i]

theorem eq_sum_of_mem_box (hv : v ∈ box q N) :
    v = ∑ a : Fin q → Fin N, v.coeff (exponents a) • monomial (exponents a) (1 : 𝔽₂) := by
  refine MvPolynomial.ext _ _ fun s => ?_
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  by_cases small : ∀ i, s i < N
  · obtain ⟨a, rfl⟩ : ∃ a : Fin q → Fin N, exponents a = s := ⟨fun i => ⟨s i, small i⟩, Finsupp.ext fun _ => rfl⟩
    simp [exponents_inj]
  · obtain ⟨i, large⟩ : ∃ i, N ≤ s i := by simpa using small
    rw [mem_box.1 hv s i large, Finset.sum_eq_zero fun a _ => ?_]
    rw [ite_eq_right, smul_zero]
    rintro rfl
    exact small fun i => (a i).2

/-! ## The Cartier operators -/

/-- The section `v_a`. -/
def cartier (a : Fin q → Fin N) : Poly q →ₗ[𝔽₂] Poly q :=
  (AddMonoidAlgebra.comapDomainAddMonoidHom (N • · + exponents a) fun _ _ h => (digits_inj.1 h).1).toZModLinearMap 2

theorem coeff_cartier (a : Fin q → Fin N) (s : Fin q →₀ ℕ) :
    (cartier a v).coeff s = v.coeff (N • s + exponents a) := rfl

theorem cartier_mem_box (a : Fin q → Fin 2) (hv : v ∈ box q (2 * N)) : cartier a v ∈ box q N := by
  refine mem_box.2 fun s i large => ?_
  rw [coeff_cartier]
  exact mem_box.1 hv _ i (by simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; omega)

theorem cartier_pow_mul_monomial (hN : N = 2 ^ b) (a a' : Fin q → Fin N) (μ : Poly q) :
    cartier a (μ ^ N * monomial (exponents a') 1) = if a' = a then μ else 0 := by
  induction μ using MvPolynomial.induction_on' with
  | monomial s c =>
    have fixed : c ^ N = c := hN ▸ ZMod.pow_card_pow c
    refine MvPolynomial.ext _ _ fun t => ?_
    simp only [coeff_cartier, monomial_pow, monomial_mul_monomial, fixed, mul_one, coeff_monomial, digits_inj]
    by_cases same : a' = a <;> simp [same]
  | add μ ν hμ hν =>
    rw [show (μ + ν) ^ N = μ ^ N + ν ^ N by rw [hN, add_pow_char_pow], add_mul, map_add, hμ, hν]
    split_ifs <;> simp

/-- A Cartier operator takes `μ ^ N * u` to `μ` times one coefficient of `u`. -/
theorem cartier_pow_mul (a : Fin q → Fin (2 ^ b)) (μ : Poly q) (hu : u ∈ box q (2 ^ b)) :
    cartier a (μ ^ 2 ^ b * u) = u.coeff (exponents a) • μ := by
  conv_lhs => rw [eq_sum_of_mem_box hu]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, cartier_pow_mul_monomial rfl]
  simp

/-- Dividing by a monomial and taking the square root is a linear map. -/
theorem exists_square_root (e : Fin q →₀ ℕ) : ∃ φ : Poly q →ₗ[𝔽₂] Poly q, ∀ v, φ (v ^ 2 * monomial e 1) = v := by
  let square : Poly q →ₗ[𝔽₂] Poly q :=
    .mulRight 𝔽₂ (monomial e 1) ∘ₗ (frobenius (Poly q) 2).toAddMonoidHom.toZModLinearMap 2
  have injective : Function.Injective square :=
    (mul_left_injective₀ (monomial_eq_zero.not.2 one_ne_zero)).comp (frobenius_inj (Poly q) 2)
  obtain ⟨φ, inverse⟩ := square.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  exact ⟨φ, LinearMap.congr_fun inverse⟩

/-- The map that applies `L` to each section for `N = 2`. -/
def onSections (L : Poly q →ₗ[𝔽₂] Poly q) : Poly q →ₗ[𝔽₂] Poly q where
  toFun v := ∑ a : Fin q → Fin 2, L (cartier a v) ^ 2 * monomial (exponents a) 1
  map_add' _ _ := by simp only [map_add, CharTwo.add_sq, add_mul, Finset.sum_add_distrib]
  map_smul' c _ := by obtain rfl | rfl := bit_cases c <;> simp

theorem onSections_apply (L : Poly q →ₗ[𝔽₂] Poly q) :
    onSections L v = ∑ a : Fin q → Fin 2, L (cartier a v) ^ 2 * monomial (exponents a) 1 := rfl

theorem cartier_onSections (L : Poly q →ₗ[𝔽₂] Poly q) (a : Fin q → Fin 2) :
    cartier a (onSections L v) = L (cartier a v) := by
  simp only [onSections_apply, map_sum, cartier_pow_mul_monomial (pow_one 2).symm]
  simp

theorem onSections_mem_box {L : Poly q →ₗ[𝔽₂] Poly q} (pos : 0 < N) (hL : ∀ u ∈ box q N, L u ∈ box q N)
    (hv : v ∈ box q (2 * N)) : onSections L v ∈ box q (2 * N) := by
  rw [onSections_apply]
  refine Submodule.sum_mem _ fun a _ => ?_
  have part := hL _ (cartier_mem_box a hv)
  rw [sq]
  exact mul_mem_box (mul_mem_box (M := 2 * N - 1) part part (by omega)) (monomial_mem_box a) (by omega)

end SumsOfProducts.Referee
