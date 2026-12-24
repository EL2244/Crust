import SumsOfProducts.Degrees.Spaces

/-!
# Sums over all nonzero scalars (Lemmas 13.5 and 13.6)

In a large finite field of characteristic two, summing over the nonzero scalars `μ` cancels every small power of `μ` but
the zeroth. So a polynomial in a vector is a sum of polynomials in deformed vectors, and a product of polynomials in two
vectors `v` and `w` is a sum of products of polynomials in the one vector `v + μ w`.
-/

noncomputable section

namespace SumsOfProducts.Degrees

variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R] {δ δ' : ℕ} {f g : k → R}

/-! ## Polynomials in a scalar -/

variable (k R) in
/-- The functions of a scalar that are polynomials of degree at most `δ` with coefficients in `R`. -/
def curves (δ : ℕ) : Submodule k (k → R) := Submodule.span k {f | ∃ j ≤ δ, ∃ c : R, (fun θ : k => θ ^ j • c) = f}

theorem curves_mono (h : δ ≤ δ') : curves k R δ ≤ curves k R δ' :=
  Submodule.span_mono fun _ ⟨j, hj, e⟩ => ⟨j, hj.trans h, e⟩

theorem const_mem_curves (c : R) : (fun _ => c) ∈ curves k R δ :=
  Submodule.subset_span ⟨0, Nat.zero_le _, c, by simp⟩

theorem add_mem_curves (hf : f ∈ curves k R δ) (hg : g ∈ curves k R δ) : (fun θ => f θ + g θ) ∈ curves k R δ :=
  Submodule.add_mem _ hf hg

theorem sum_mem_curves {s : Finset ι} {f : ι → k → R} (h : ∀ i, f i ∈ curves k R δ) :
    (fun θ => ∑ i ∈ s, f i θ) ∈ curves k R δ := by
  rw [← Finset.sum_fn]
  exact Submodule.sum_mem _ fun i _ => h i

theorem mul_mem_curves (hf : f ∈ curves k R δ) (hg : g ∈ curves k R δ') :
    (fun θ => f θ * g θ) ∈ curves k R (δ + δ') := by
  have product : curves k R δ * curves k R δ' ≤ curves k R (δ + δ') := by
    refine Submodule.span_mul_span_le.2 ?_
    rintro _ ⟨j, hj, c, rfl⟩ _ ⟨j', hj', c', rfl⟩
    refine Submodule.subset_span ⟨j + j', by omega, c * c', funext fun θ => ?_⟩
    rw [Pi.mul_apply, smul_mul_smul_comm, pow_add]
  exact product (Submodule.mul_mem_mul hf hg)

theorem smul_mem_curves (hf : f ∈ curves k R δ) : (fun θ => θ • f θ) ∈ curves k R (δ + 1) := by
  have scalar : (fun θ : k => θ ^ 1 • (1 : R)) ∈ curves k R 1 := Submodule.subset_span ⟨1, le_rfl, 1, rfl⟩
  simpa only [pow_one, mul_smul_comm, mul_one] using mul_mem_curves hf scalar

/-- Every member of `U 0` starts a curve of degree `δ` that runs through the spaces `U θ`. -/
def Deforms (δ : ℕ) (U : k → Submodule k R) : Prop := ∀ u ∈ U 0, ∃ f ∈ curves k R δ, f 0 = u ∧ ∀ θ, f θ ∈ U θ

theorem Deforms.mul {U U' : k → Submodule k R} (h : Deforms δ U) (h' : Deforms δ' U') :
    Deforms (δ + δ') fun θ => U θ * U' θ := by
  intro u hu
  refine Submodule.mul_induction_on hu (fun x hx y hy => ?_) ?_
  · obtain ⟨f, hf, rfl, mem⟩ := h x hx
    obtain ⟨g, hg, rfl, mem'⟩ := h' y hy
    exact ⟨_, mul_mem_curves hf hg, rfl, fun θ => Submodule.mul_mem_mul (mem θ) (mem' θ)⟩
  · rintro _ _ ⟨f, hf, rfl, mem⟩ ⟨g, hg, rfl, mem'⟩
    exact ⟨_, add_mem_curves hf hg, rfl, fun θ => Submodule.add_mem _ (mem θ) (mem' θ)⟩

/-- Substituting curves of degree `δ` in a polynomial of degree `e` gives a curve of degree `δ e`. -/
theorem deforms_polynomials {v : k → ι → R} (hv : ∀ i, (fun θ => v θ i) ∈ curves k R δ) (U : Submodule k R) (e : ℕ) :
    Deforms (δ * e) fun θ => U * aff k (v θ) ^ e := by
  have affine : Deforms δ fun θ => aff k (v θ) := by
    intro u (hu : u ∈ Submodule.span k _)
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain rfl | ⟨i, rfl⟩ := hu
      · exact ⟨_, const_mem_curves 1, rfl, fun _ => one_mem_aff⟩
      · exact ⟨_, hv i, rfl, fun θ => mem_aff (v θ) i⟩
    | zero => exact ⟨_, const_mem_curves 0, rfl, fun _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl, mem⟩ := hx
      obtain ⟨g, hg, rfl, mem'⟩ := hy
      exact ⟨_, add_mem_curves hf hg, rfl, fun θ => Submodule.add_mem _ (mem θ) (mem' θ)⟩
    | smul c x _ hx =>
      obtain ⟨f, hf, rfl, mem⟩ := hx
      exact ⟨c • f, Submodule.smul_mem _ c hf, rfl, fun θ => Submodule.smul_mem _ c (mem θ)⟩
  induction e with
  | zero =>
    simp only [pow_zero]
    exact fun u hu => ⟨_, const_mem_curves u, rfl, fun _ => hu⟩
  | succ e ih => simpa only [pow_succ, mul_assoc, Nat.mul_succ] using ih.mul affine

/-! ## Cancellation -/

variable [Fintype k] [DecidableEq k] [CharP k 2]

/-- Equation (13.4), for the exponent `a - b`. -/
theorem sum_pow_mul_inv_pow {a b : ℕ} (ha : a + 1 < Fintype.card k) (hb : b + 1 < Fintype.card k) :
    ∑ μ : kˣ, (μ : k) ^ a * (μ : k)⁻¹ ^ b = if a = b then 1 else 0 := by
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (show b ≤ Fintype.card k - 1 by omega)
  have positive (μ : kˣ) : (μ : k) ^ a * (μ : k)⁻¹ ^ b = (μ : k) ^ (a + c) := by
    have fermat := FiniteField.pow_card_sub_one_eq_one (μ : k) μ.ne_zero
    rw [hc, pow_add] at fermat
    rw [inv_pow, inv_eq_of_mul_eq_one_right fermat, pow_add]
  rw [Fintype.sum_congr _ _ positive, FiniteField.sum_pow_units, hc]
  by_cases e : a = b
  · rw [ite_eq_left e, ite_eq_left (e ▸ dvd_rfl), CharTwo.neg_eq]
  · rw [ite_eq_right e, ite_eq_right fun h => by have := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega); omega]

/-- If the powers in `f` are below `Q`, only the two constant terms of `f μ * g (μ⁻¹ ^ Q)` survive the sum. -/
theorem sum_mul_curves {Q : ℕ} (hf : f ∈ curves k R δ) (hg : g ∈ curves k R δ') (below : δ < Q)
    (large : δ + 1 < Fintype.card k) (large' : Q * δ' + 1 < Fintype.card k) :
    ∑ μ : kˣ, f μ * g ((μ : k)⁻¹ ^ Q) = f 0 * g 0 := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem f g hf hg =>
    obtain ⟨j, hj, c, rfl⟩ := hf
    obtain ⟨j', hj', c', rfl⟩ := hg
    simp only [smul_mul_smul_comm, ← pow_mul]
    rw [← Finset.sum_smul, sum_pow_mul_inv_pow (by omega) (by have := Nat.mul_le_mul_left Q hj'; omega)]
    congr 1
    obtain _ | j' := j'
    · by_cases e : j = 0 <;> simp [e]
    · rw [ite_eq_right (by rw [Nat.mul_succ]; omega), pow_succ, mul_zero, mul_zero]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h h' => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h, h']
  | add_right _ _ _ _ _ _ h h' => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h, h']
  | smul_left _ _ _ _ _ h => simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, h]
  | smul_right _ _ _ _ _ h => simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, h]

/-- **Lemma 13.5** (interpolation). A polynomial in `v 0` is a sum of polynomials in the `v θ` with `θ ≠ 0`. -/
theorem interpolate {v : k → ι → R} {U : Submodule k R} {e : ℕ} {u : R} (hv : ∀ i, (fun θ => v θ i) ∈ curves k R δ)
    (large : δ * e + 1 < Fintype.card k) (hu : u ∈ U * aff k (v 0) ^ e) :
    ∃ f : k → R, (∀ θ, f θ ∈ U * aff k (v θ) ^ e) ∧ ∑ θ : kˣ, f θ = u := by
  obtain ⟨f, hf, rfl, mem⟩ := deforms_polynomials hv U e u hu
  refine ⟨f, mem, ?_⟩
  simpa only [mul_one] using sum_mul_curves hf (const_mem_curves (δ := 0) 1) (Nat.lt_succ_self _) large (by omega)

/-- **Lemma 13.6.** The product of a polynomial in `v` and a function of the bits `w` is a sum of products of two
polynomials in the digest `v + μ w`. The degree of the first does not rise. -/
theorem merge_vectors {V a e : ℕ} {v w : Fin V → R} {U U' : Submodule k R} {u u' : R}
    (hw : ∀ i, IsIdempotentElem (w i)) (hV : 0 < V) (below : e < 2 ^ a) (large : 2 ^ a * V + 1 < Fintype.card k)
    (hu : u ∈ U * aff k v ^ e) (hu' : u' ∈ U' * alg k w) :
    ∃ f f' : k → R, (∀ μ, f μ ∈ U * aff k (v + μ • w) ^ e) ∧
      (∀ μ ≠ 0, f' μ ∈ U' * aff k (v + μ • w) ^ (2 ^ a * V)) ∧ ∑ μ : kˣ, f μ * f' μ = u * u' := by
  have line (x y : Fin V → R) (i) : (fun θ : k => (x + θ • y) i) ∈ curves k R 1 :=
    add_mem_curves (const_mem_curves (x i)) (smul_mem_curves (const_mem_curves (y i)))
  obtain ⟨f, hf, rfl, mem⟩ := deforms_polynomials (line v w) U e u (by simpa using hu)
  obtain ⟨g, hg, rfl, mem'⟩ := deforms_polynomials (line w fun i => v i ^ 2 ^ a) U' V u'
    (by simpa using mul_le_mul_right (alg_le_aff_pow hw) U' hu')
  rw [one_mul] at hf hg
  have := Nat.le_mul_of_pos_right (2 ^ a) hV
  refine ⟨f, fun μ => g (μ⁻¹ ^ 2 ^ a), mem, fun μ hμ => ?_, sum_mul_curves hf hg below (by omega) large⟩
  -- Raising to the power `2 ^ a` is additive and fixes bits.
  have frobenius (i) : (μ⁻¹ • (v + μ • w) i) ^ 2 ^ a = w i + μ⁻¹ ^ 2 ^ a • v i ^ 2 ^ a := by
    nontriviality R
    have := charP_of_injective_algebraMap (algebraMap k R).injective 2
    rw [Pi.add_apply, Pi.smul_apply, smul_add, inv_smul_smul₀ hμ, add_pow_char_pow, smul_pow,
      (hw i).pow_eq (Nat.two_pow_pos a).ne', add_comm]
  rw [pow_mul]
  refine mul_le_mul_right (pow_le_pow_left' (aff_le one_le_aff_pow fun i => ?_) V) U' (mem' _)
  have known := Submodule.pow_mem_pow _ (Submodule.smul_mem _ μ⁻¹ (mem_aff (k := k) (v + μ • w) i)) (2 ^ a)
  rwa [frobenius] at known

end SumsOfProducts.Degrees
