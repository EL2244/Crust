import AdditiveBases.LinearForms.Truncated
/-!
# The substitution z ↦ z + s

The paper proves Lemma 6.2 by substituting `z + s` for `z` and comparing coefficients. Here the comparison is made with an
arbitrary linear functional `θ`: `contract θ f` is `f(z + s)` with `θ` applied in the variables `s`. It acts like a differential
operator with constant coefficients, it respects the relations, and it turns a product of linear forms into a combination of
subproducts. Both facts that Theorem 6.1 needs follow from this, without any choice of coordinates.
-/
noncomputable section
namespace AdditiveBases
open Finset Module MvPolynomial
variable {E F : Type*} [Field F] {n : ℕ} {θ : Dual F (MvPolynomial (Fin n) F)} {f g : MvPolynomial (Fin n) F}

/-! ## Functionals -/

/-- The functional `h ↦ θ (g * h)`. -/
def twist (g : MvPolynomial (Fin n) F) (θ : Dual F (MvPolynomial (Fin n) F)) : Dual F (MvPolynomial (Fin n) F) :=
  θ ∘ₗ LinearMap.mulLeft F g

@[simp] theorem twist_apply : twist g θ f = θ (g * f) := rfl

@[simp] theorem twist_one : twist 1 θ = θ := LinearMap.ext fun _ => by simp

theorem twist_mul : twist (f * g) θ = twist g (twist f θ) := LinearMap.ext fun _ => by simp [mul_assoc]

variable (θ) in
/-- The largest ideal on which `θ` vanishes. So `J ≤ annihilator θ` says that `θ` is a functional on the quotient by `J`. -/
def annihilator : Ideal (MvPolynomial (Fin n) F) where
  carrier := {g | ∀ h, θ (g * h) = 0}
  zero_mem' := by simp
  add_mem' hf hg h := by rw [add_mul, map_add, hf, hg, add_zero]
  smul_mem' c g hg h := by rw [smul_eq_mul, mul_comm c, mul_assoc, hg]

theorem twist_eq_zero : twist g θ = 0 ↔ g ∈ annihilator θ := LinearMap.ext_iff

theorem le_annihilator {J : Ideal (MvPolynomial (Fin n) F)} : J ≤ annihilator θ ↔ ∀ f ∈ J, θ f = 0 :=
  ⟨fun h f hf => mul_one f ▸ h hf 1, fun h _ hf g => h _ (J.mul_mem_right g hf)⟩

theorem annihilator_le_twist : annihilator θ ≤ annihilator (twist g θ) :=
  fun f hf h => by rw [twist_apply, mul_left_comm]; exact hf _

/-! ## Contraction -/

/-- `f(z + s)`, as a polynomial in `z` whose coefficients are polynomials in `s`. In that ring `map C f` is `f(z)`, and `C f` is
`f(s)`. -/
def shift : MvPolynomial (Fin n) F →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) F) :=
  eval₂Hom (C.comp C) fun i => C (X i) + X i

theorem shift_linearForm (a : Fin n → F) : shift (linearForm a) = C (linearForm a) + map C (linearForm a) := by
  simp [shift, linearForm_apply, mul_add, sum_add_distrib]

variable (θ f) in
/-- `f(z + s)`, with the functional `θ` applied in the variables `s`. -/
def contract : MvPolynomial (Fin n) F := AddMonoidAlgebra.map θ.toAddMonoidHom (shift f)

theorem coeff_contract (α : Fin n →₀ ℕ) : (contract θ f).coeff α = θ ((shift f).coeff α) := rfl

@[simp] theorem contract_zero_left : contract 0 f = 0 := MvPolynomial.ext _ _ fun _ => rfl

theorem contract_add : contract θ (f + g) = contract θ f + contract θ g :=
  MvPolynomial.ext _ _ fun _ => by simp [coeff_contract]

/-- The product rule, for a factor with `g(z + s) = g(s) + g(z)`. -/
theorem contract_mul (additive : shift g = C g + map C g) :
    contract θ (g * f) = contract (twist g θ) f + g * contract θ f := by
  refine MvPolynomial.ext _ _ fun α => ?_
  rw [coeff_contract, map_mul, additive, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, map_add,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul, coeff_mul]
  simp [coeff_contract, coeff_map, C_mul']

/-- A product of linear forms contracts to a combination of its subproducts. -/
theorem contract_formProduct [DecidableEq E] (v : E → Fin n → F) (T : Finset E) :
    contract θ (formProduct v T) = ∑ U ∈ T.powerset, θ (formProduct v U) • formProduct v (T \ U) := by
  have expand : shift (formProduct v T) = ∑ U ∈ T.powerset, C (formProduct v U) * map C (formProduct v (T \ U)) := by
    simp only [formProduct, map_prod, shift_linearForm, prod_add]
  refine MvPolynomial.ext _ _ fun α => ?_
  rw [coeff_contract, expand, coeff_sum, coeff_sum, map_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [coeff_C_mul, coeff_map, mul_comm, C_mul', map_smul, coeff_smul]
  exact mul_comm _ _

variable {p k : ℕ} [Fact p.Prime] [CharP F p] {A A' : Set (Fin n → F)} {v : E → Fin n → F} {T T' : Finset E}

/-- A functional on the truncated algebra acts on that algebra, because all the relations are additive. -/
theorem contract_mem_relations (hθ : relations (p ^ k) A ≤ annihilator θ) (hf : f ∈ relations (p ^ k) A) :
    contract θ f ∈ relations (p ^ k) A := by
  suffices ∀ h, contract θ (f * h) ∈ relations (p ^ k) A by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem g hg =>
    have additive : shift g = C g + map C g := by
      rcases hg with ⟨a, -, rfl⟩ | ⟨i, rfl⟩
      exacts [shift_linearForm a, by simp [shift, add_pow_char_pow]]
    intro h
    rw [contract_mul additive, twist_eq_zero.2 (hθ (Ideal.subset_span hg)), contract_zero_left, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span hg)
  | zero => simp [contract]
  | add f g _ _ hf hg => intro h; rw [add_mul, contract_add]; exact add_mem (hf h) (hg h)
  | smul g f _ hf => intro h; rw [smul_eq_mul, mul_comm g, mul_assoc]; exact hf _

/-! ## The two facts -/

/-- **Nonzero products combine.** A product of members of `A'` that is nonzero modulo `A`, times a product that is nonzero
modulo `A'`, is nonzero modulo `A`. A suitable contraction removes the second product and leaves the first. -/
theorem formProduct_mul_notMem (le : A ⊆ A') (inside : ∀ e ∈ T, v e ∈ A')
    (first : formProduct v T ∉ relations (p ^ k) A) (second : formProduct v T' ∉ relations (p ^ k) A') :
    formProduct v T * formProduct v T' ∉ relations (p ^ k) A := by
  classical
  -- Take a functional modulo `A'` that is 1 on the second product and sees only that product's degree.
  obtain ⟨θ₀, kills, one⟩ :=
    LinearMap.exists_extend_of_notMem (p := (relations (p ^ k) A').restrictScalars F) 0 second (1 : F)
  let θ := θ₀ ∘ₗ homogeneousComponent #T'
  have hθ : relations (p ^ k) A' ≤ annihilator θ :=
    le_annihilator.2 fun f hf => LinearMap.congr_fun kills ⟨_, homogeneousComponent_mem_relations hf #T'⟩
  have removes : contract θ (formProduct v T') = 1 := by
    rw [contract_formProduct, sum_eq_single_of_mem T' (mem_powerset_self T') fun U hU ne => ?_]
    · simp [θ, homogeneousComponent_of_mem (isHomogeneous_formProduct v T'), one, formProduct_empty]
    · simp [θ, homogeneousComponent_of_mem (isHomogeneous_formProduct v U),
        (card_lt_card (lt_of_le_of_ne (mem_powerset.1 hU) ne)).ne']
  have leaves : ∀ f, contract θ (formProduct v T * f) = formProduct v T * contract θ f := by
    refine prod_induction _ (fun g => ∀ f, contract θ (g * f) = g * contract θ f) (fun g h hg hh f => ?_) (by simp)
      fun e he f => ?_
    · rw [mul_assoc, hg, hh, mul_assoc]
    · simp [contract_mul (shift_linearForm _), twist_eq_zero.2 (hθ (linearForm_mem_relations (inside e he)))]
  refine fun zero => first ?_
  simpa [leaves, removes] using contract_mem_relations ((relations_mono le).trans hθ) zero

/-- **The subproducts of a product that is stuck.** Suppose that modulo `A` the product over `T` is nonzero, but no member of
`A'` can join it. Then every product `m` of members of `A'` is a combination of its subproducts, in the sense that a
functional modulo `A` that vanishes on the subproducts vanishes on `m`. -/
theorem apply_eq_zero_of_stuck (nonzero : formProduct v T ∉ relations (p ^ k) A)
    (stuck : ∀ a ∈ A', linearForm a * formProduct v T ∈ relations (p ^ k) A)
    (hθ : relations (p ^ k) A ≤ annihilator θ) (vanishes : ∀ U ⊆ T, θ (formProduct v U) = 0)
    {m : MvPolynomial (Fin n) F} (hm : m ∈ Submonoid.closure (linearForm '' A')) : θ m = 0 := by
  classical
  -- All that we use is that `θ` contracts the product to zero.
  replace vanishes : contract θ (formProduct v T) ∈ relations (p ^ k) A := by
    rw [contract_formProduct]
    exact sum_mem fun U hU => by simp [vanishes U (mem_powerset.1 hU)]
  -- By the product rule, that stays true when `θ` is twisted by members of `A'`.
  have twisted : contract (twist m θ) (formProduct v T) ∈ relations (p ^ k) A := by
    induction hm using Submonoid.closure_induction generalizing θ with
    | mem _ h =>
      obtain ⟨a, ha, rfl⟩ := h
      have := contract_mem_relations hθ (stuck a ha)
      rwa [contract_mul (shift_linearForm a), Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ vanishes)] at this
    | one => rwa [twist_one]
    | mul f g _ _ hf hg => rw [twist_mul]; exact hg (hθ.trans annihilator_le_twist) (hf hθ vanishes)
  -- But the part of top degree in that contraction is `θ m` times the product itself.
  have top : homogeneousComponent #T (contract (twist m θ) (formProduct v T)) = θ m • formProduct v T := by
    rw [contract_formProduct, map_sum, sum_eq_single_of_mem ∅ (empty_mem_powerset T) fun U hU ne => ?_]
    · simp [homogeneousComponent_of_mem (isHomogeneous_formProduct v T), formProduct_empty]
    · simp [homogeneousComponent_of_mem (isHomogeneous_formProduct v (T \ U)),
        (card_lt_card (sdiff_ssubset (mem_powerset.1 hU) (nonempty_iff_ne_empty.2 ne))).ne']
  by_contra ne
  have := Submodule.smul_of_tower_mem _ (θ m)⁻¹ (homogeneousComponent_mem_relations twisted #T)
  exact nonzero (by rwa [top, inv_smul_smul₀ ne] at this)

end AdditiveBases
