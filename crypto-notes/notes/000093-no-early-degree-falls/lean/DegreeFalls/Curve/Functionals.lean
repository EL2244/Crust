import DegreeFalls.Curve.Alternating
import DegreeFalls.Regularity.Grading

/-!
# The dual of the exterior algebra (Section 6.3, Step 3)

To a value `t` belongs the linear form `∑ tⁱ xᵢ` in the variables of one colour. A linear functional on the exterior
algebra, applied to a product of such forms, gives an alternating polynomial in their values. Every polynomial that is a
sum over all permutations arises in this way, and the polynomial determines the functional in its degree.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset Λ
open MvPolynomial (X C eval degreeOf)

variable {K : Type} [Field K] {size d : Colour → ℕ}

/-! ## Linear forms and their products -/

/-- The linear form `∑ tⁱ xᵢ` in the `size χ` variables of the colour `χ`. -/
def linearForm (size : Colour → ℕ) (χ : Colour) (t : K) : Λ K (Coloured size) :=
  ∑ i : Fin (size χ), t ^ i.val • var ⟨χ, i⟩

/-- The product of `d χ` linear forms of each colour `χ`, with the values `η`. -/
def productAt (size : Colour → ℕ) (η : Coloured d → K) : Λ K (Coloured size) := ∏ v, linearForm size v.1 (η v)

/-- The grading by the degrees in the three colours. -/
def colourDegree (v : Coloured size) : Colour → ℕ := Pi.single v.1 1

theorem degree_colourDegree (s : Finset (Coloured size)) (χ : Colour) :
    degree colourDegree s χ = #{v ∈ s | v.1 = χ} := by
  simp only [degree, Finset.sum_apply, colourDegree, Pi.single_apply, card_filter, eq_comm (a := χ)]

theorem degree_colourDegree_univ : degree colourDegree (univ : Finset (Coloured d)) = d := by
  funext χ
  rw [degree, Finset.sum_apply, Fintype.sum_sigma]
  simp only [colourDegree, sum_const]
  simp [Pi.single_apply]

theorem linearForm_mem_forms {G : Type} [AddCommMonoid G] (δ : Colour → G) (χ : Colour) (t : K) :
    linearForm size χ t ∈ forms K (fun v => δ v.1) (δ χ) :=
  sum_mem fun i _ => Submodule.smul_mem _ _ (var_mem_forms (fun v : Coloured size => δ v.1) ⟨χ, i⟩)

theorem linearForm_mem_colour (χ : Colour) (t : K) : linearForm size χ t ∈ forms K colourDegree (Pi.single χ 1) :=
  linearForm_mem_forms (fun χ => (Pi.single χ 1 : Colour → ℕ)) χ t

theorem linearForm_mul_self [CharP K 2] (χ : Colour) (t : K) : linearForm size χ t * linearForm size χ t = 0 :=
  mul_self_of_mem_forms (linearForm_mem_forms (fun _ => 1) χ t) Nat.one_ne_zero

theorem productAt_permute (σ : ∀ χ, Equiv.Perm (Fin (d χ))) (η : Coloured d → K) :
    productAt size (permute σ η) = productAt size η :=
  Equiv.prod_comp (Equiv.sigmaCongrRight σ) fun v => linearForm size v.1 (η v)

/-! ## From functionals to polynomials and back -/

/-- The *polynomial of a functional* gives its values on the products of linear forms. -/
theorem exists_polynomial (φ : Λ K (Coloured size) →ₗ[K] K) (d : Colour → ℕ) :
    ∃ Φ : MvPolynomial (Coloured d) K, (∀ v, degreeOf v Φ ≤ size v.1 - 1) ∧ ∀ η, eval η Φ = φ (productAt size η) := by
  refine ⟨∑ i : ∀ v : Coloured d, Fin (size v.1), C (φ (∏ v, var ⟨v.1, i v⟩)) * ∏ v, X v ^ (i v).val,
    fun v => MvPolynomial.degreeOf_finsetSum_le fun i _ => ?_, fun η => ?_⟩
  · refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans <| (MvPolynomial.degreeOf_prod_le _ _ _).trans <|
      (sum_le_sum fun v' _ => MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    simpa [MvPolynomial.degreeOf_X] using Nat.le_sub_one_of_lt (i v).isLt
  · simp only [productAt, linearForm, Fintype.prod_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.prod_smul, map_smul, smul_eq_mul, mul_comm]
    simp only [map_mul, map_prod, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- A product of combinations of elements of square zero is a permanent times their product. -/
private theorem prod_sum_smul {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra K R] (a : Matrix ι ι K)
    {e : ι → R} (square : ∀ j, e j * e j = 0) : ∏ l, ∑ j, a l j • e j = a.permanent • ∏ j, e j := by
  have repeated (f : ι → ι) (hf : f ∉ univ.image fun τ : Equiv.Perm ι => ⇑τ.symm) : ∏ l, a l (f l) • e (f l) = 0 := by
    obtain ⟨l, l', same, ne⟩ := Function.not_injective_iff.1 fun inj : f.Injective =>
      hf (mem_image.2 ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj)).symm, mem_univ _, rfl⟩)
    have := prod_dvd_prod_of_subset {l, l'} univ (fun l => e (f l)) (subset_univ _)
    rw [prod_pair ne, same, square, zero_dvd_iff] at this
    rw [Finset.prod_smul, this, smul_zero]
  rw [Fintype.prod_sum, ← sum_subset (subset_univ _) fun f _ => repeated f,
    sum_image fun _ _ _ _ h => Equiv.symm_bijective.injective (DFunLike.coe_injective h), Matrix.permanent, sum_smul]
  refine sum_congr rfl fun τ _ => ?_
  rw [← Finset.prod_smul, ← Equiv.prod_comp τ]
  simp only [Equiv.symm_apply_apply]

/-- Give each of `d χ` new variables of each colour an exponent. Replacing each `xₗ` by the sum of the new variables
that have its colour and the exponent `l` picks out these powers in the linear forms. -/
private theorem exists_substitution [CharP K 2] (i : ∀ χ, Fin (d χ) → Fin (size χ)) :
    ∃ θ : Λ K (Coloured size) →ₐ[K] Λ K (Coloured d),
      ∀ (χ : Colour) (t : K), θ (linearForm size χ t) = ∑ j : Fin (d χ), t ^ (i χ j).val • var ⟨χ, j⟩ := by
  let image (χ : Colour) (l : Fin (size χ)) : Λ K (Coloured d) := ∑ j : Fin (d χ), if i χ j = l then var ⟨χ, j⟩ else 0
  have linear (χ : Colour) (l : Fin (size χ)) : image χ l ∈ forms K (fun _ : Coloured d => 1) 1 := by
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    exacts [var_mem_forms (fun _ : Coloured d => 1) ⟨χ, j⟩, zero_mem _]
  have square (x : Coloured size) := mul_self_of_mem_forms (linear x.1 x.2) Nat.one_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : Λ K (Coloured size) →ₐ[K] Λ K (Coloured d), ∀ χ l, θ (var ⟨χ, l⟩) = image χ l :=
    ⟨lift _ square, fun χ l => lift_var _ square ⟨χ, l⟩⟩
  refine ⟨θ, fun χ t => ?_⟩
  simp only [linearForm, map_sum, map_smul, hθ, image, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => (sum_eq_single_of_mem (i χ j) (mem_univ _) fun l _ ne => ?_).trans ?_
  · rw [ite_eq_right ne.symm, smul_zero]
  · rw [ite_eq_left rfl]

/-- The functional that belongs to the permutations of the monomial with the exponents `i`. It makes that substitution
and takes the coefficient of the product of all the new variables. -/
private theorem exists_functional_monomial [CharP K 2] (i : ∀ v : Coloured d, Fin (size v.1)) :
    ∃ φ : Λ K (Coloured size) →ₗ[K] K, ∀ η, φ (productAt size η) = ∑ σ, ∏ v, permute σ η v ^ (i v).val := by
  obtain ⟨θ, linear⟩ := exists_substitution (K := K) (size := size) (d := d) fun χ j => i ⟨χ, j⟩
  refine ⟨coeff univ ∘ₗ θ.toLinearMap, fun η => ?_⟩
  have : θ (productAt size η) = (∑ σ, ∏ v, permute σ η v ^ (i v).val) • monomial univ := by
    have oneColour (χ : Colour) := prod_sum_smul (.of fun l j => η ⟨χ, l⟩ ^ (i ⟨χ, j⟩).val)
      (e := fun j => (var ⟨χ, j⟩ : Λ K (Coloured d))) fun _ => var_mul_self _
    simp only [productAt, monomial, permute, map_prod, linear, Fintype.prod_sigma]
    refine (prod_congr rfl fun χ _ => oneColour χ).trans ?_
    simp only [Matrix.permanent, Matrix.of_apply]
    rw [Finset.prod_smul, Fintype.prod_sum]
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, this, map_smul, coeff_monomial, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- The sum of all permutations of a polynomial of low enough degree is the polynomial of a functional. -/
theorem exists_functional [CharP K 2] {G : MvPolynomial (Coloured d) K} (deg : ∀ v, degreeOf v G < size v.1) :
    ∃ φ : Λ K (Coloured size) →ₗ[K] K, ∀ η, φ (productAt size η) = alternate G η := by
  choose! φ hφ using fun s (hs : s ∈ G.support) => exists_functional_monomial (K := K) (size := size)
    fun v => ⟨s v, (MvPolynomial.monomial_le_degreeOf v hs).trans_lt (deg v)⟩
  refine ⟨∑ s ∈ G.support, G.coeff s • φ s, fun η => ?_⟩
  simp only [alternate, MvPolynomial.eval_eq', LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun s hs => by rw [hφ s hs, mul_sum]

/-! ## The polynomial determines the functional -/

/-- There are no components of negative degree. -/
theorem component_shift_eq_zero {χ : Colour} (zero : d χ = 0) (u : Λ K (Coloured size)) :
    component colourDegree (shift {d} (Pi.single χ 1)) u = 0 := by
  refine part_eq_zero (supported_mono ?_ (mem_supported_univ u))
  intro s _ (h : degree colourDegree s + Pi.single χ 1 = d)
  simp [← h] at zero

variable [Infinite K]

/-- The products of linear forms span their degree. -/
private theorem apply_monomial_eq_zero (R : Finset (Coloured d)) (φ : Λ K (Coloured size) →ₗ[K] K)
    (vanishes : ∀ η : Coloured d → K, φ (∏ v ∈ R, linearForm size v.1 (η v)) = 0) (s : Finset (Coloured size))
    (deg : degree colourDegree s = degree colourDegree R) : φ (monomial s) = 0 := by
  induction R using Finset.induction_on generalizing φ s with
  | empty =>
    obtain rfl : s = ∅ := by simpa [degree, colourDegree, eq_empty_iff_forall_notMem] using deg
    exact vanishes 0
  | insert v R hv ih =>
    obtain ⟨⟨χ, i⟩, hx⟩ : Finset.Nonempty {x ∈ s | x.1 = v.1} := by
      rw [← card_pos, ← degree_colourDegree, deg, degree_colourDegree]
      exact card_pos.2 ⟨v, by simp⟩
    obtain ⟨hx, rfl : χ = v.1⟩ := mem_filter.1 hx
    rw [degree, degree, ← add_sum_erase _ _ hx, sum_insert hv] at deg
    -- The rest of the monomial is annihilated together with any linear form, and these span the variables.
    have linear (t : K) : φ (linearForm size v.1 t * monomial (s.erase ⟨v.1, i⟩)) = 0 := by
      refine ih (φ ∘ₗ LinearMap.mulLeft K (linearForm size v.1 t)) (fun η => ?_) _ (add_left_cancel deg)
      have := vanishes (Function.update η v t)
      rwa [prod_insert hv, Function.update_self,
        prod_congr rfl fun v' h => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h hv)]] at this
    simp only [linearForm, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul] at linear
    rw [monomial, ← mul_prod_erase _ _ hx]
    exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      ((Infinite.natEmbedding K).injective.comp Fin.val_injective) fun _ => linear _) i

/-- If the polynomial of `φ` vanishes whenever some variables have given values, then in its degree `φ` annihilates the
multiples of the product of their linear forms. -/
theorem apply_component_eq_zero {φ : Λ K (Coloured size) →ₗ[K] K} (fixed : Finset (Coloured d)) (η₀ : Coloured d → K)
    (vanishes : ∀ η : Coloured d → K, (∀ v ∈ fixed, η v = η₀ v) → φ (productAt size η) = 0) (u : Λ K (Coloured size)) :
    φ (component colourDegree {d} (u * ∏ v ∈ fixed, linearForm size v.1 (η₀ v))) = 0 := by
  rw [component_mul (prod_mem_forms (fun v : Coloured d => linearForm_mem_colour v.1 (η₀ v)) fixed)]
  refine map_eq_of_supported (φ ∘ₗ LinearMap.mulRight K _) 0 (part_mem_supported _ u)
    fun s (hs : degree colourDegree s + degree colourDegree fixed = d) => ?_
  refine apply_monomial_eq_zero fixedᶜ _ (fun η => ?_) s (add_right_cancel (hs.trans ?_))
  · have := vanishes (fun v => if v ∈ fixed then η₀ v else η v) fun v hv => ite_eq_left hv
    rwa [productAt, ← prod_compl_mul_prod fixed, prod_congr rfl fun v hv => by rw [ite_eq_right (mem_compl.1 hv)],
      prod_congr (rfl : fixed = _) fun v hv => by rw [ite_eq_left hv]] at this
  · exact ((sum_compl_add_sum fixed _).trans degree_colourDegree_univ).symm

end
end DegreeFalls.Curve
