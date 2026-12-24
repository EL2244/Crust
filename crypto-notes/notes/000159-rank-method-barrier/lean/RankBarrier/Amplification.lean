import RankBarrier.Statements
import RankBarrier.Amplification.Progress
import RankBarrier.Background.PolynomialMaps

/-!
# Nearly all of the rank, for matrices of any degree (Section 5)

Adding an element of the cone need not raise the rank, so progress is measured by the exponents of `N(f + tz)` along a
generic line. They sum to at most `aR`. So while more than `δR` of the rank is missing, more than `δR/2` exponents are
positive and smaller than `2a/δ` (`many_small_exponents`). By Proposition 5.2 (`small_exponents_le`), some element of the
cone then lowers the total deficit substantially. That deficit starts below `2a²R/δ`, which bounds the number of steps.
-/

namespace RankBarrier

open Finset

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] {a : ℕ} {δ v : ℝ}

/-! ## The factor `κ` -/

private theorem one_le_degree_div_gap (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) : 1 ≤ a / δ :=
  (one_le_div hδ).2 (hδ'.le.trans (Nat.one_le_cast.2 ha))

theorem four_le_kappa (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) : 4 ≤ kappa F a δ := by
  have := one_le_degree_div_gap ha hδ hδ'
  unfold kappa
  split_ifs
  · linarith [one_le_pow₀ (n := 2) this]
  · linarith [one_le_pow₀ (n := 4) this]

theorem kappa_le (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) : kappa F a δ ≤ 64 * (a / δ) ^ 4 := by
  unfold kappa
  split_ifs
  · linarith [pow_le_pow_right₀ (one_le_degree_div_gap ha hδ hδ') (by norm_num : 2 ≤ 4), sq_nonneg (a / δ)]
  · exact le_rfl

/-! ## The greedy sum -/

/-- If a step from `X` lowers a potential by `η` wherever the goal is not yet met, then few steps reach the goal. -/
theorem exists_sum_of_descent {X : Set V} {goal : V → Prop} (potential : V → ℕ) {η : ℝ} (hη : 0 < η)
    (step : ∀ f, ¬ goal f → ∃ x ∈ X, potential (f + x) + η ≤ potential f) (f : V) :
    ∃ g ∈ sums (potential f / η) X, goal (f + g) := by
  induction hk : potential f using Nat.strong_induction_on generalizing f with | _ k ih => ?_
  subst hk
  by_cases done : goal f
  · exact ⟨0, zero_mem_sums, by rwa [add_zero]⟩
  obtain ⟨x, hx, lower⟩ := step f done
  obtain ⟨g, hg, reached⟩ := ih _ ((Nat.cast_lt (α := ℝ)).1 (by linarith)) (f + x) rfl
  refine ⟨g + x, sums_mono ?_ subset_rfl (add_mem_sums (by positivity) hg hx), by rwa [add_comm g, ← add_assoc]⟩
  rwa [le_div_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne', one_mul]

section Square

variable {h R J : ℕ} {N : Matrix (Fin R) (Fin R) (MvPolynomial (Fin h) F)} {f g : Fin h → F} {X : Set (Fin h → F)}

/-- If more than `δR` of the rank is missing, there is no room for most of the missing units to have large exponents. -/
theorem many_small_exponents (hδ : 0 < δ) (hJ : 2 * a / δ ≤ J + 1) (area : deficit (onGenericLine N f) (J + 1) ≤ a * R)
    (missing : (N.map (MvPolynomial.eval f)).rank < (1 - δ) * R) :
    δ * R / 2 < (∑ j ∈ Icc 1 J, exponentsEqual (onGenericLine N f) j : ℕ) := by
  have all := (Nat.cast_le (α := ℝ)).2 (card_le_rank_add_exponents (onGenericLine N f) J)
  rw [rank_onGenericLine_zero, Fintype.card_fin, Nat.cast_add, Nat.cast_add] at all
  have area : ((J + 1) * exponentsAtLeast (onGenericLine N f) (J + 1) : ℝ) ≤ a * R := by
    exact_mod_cast (mul_exponentsAtLeast_le _ _).trans area
  have large : exponentsAtLeast (onGenericLine N f) (J + 1) ≤ δ * R / 2 :=
    le_of_mul_le_mul_left (a := (J + 1 : ℝ))
      (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).1 hJ) (Nat.cast_nonneg R)]) (by positivity)
  linarith

variable [Infinite F]

/-- The two cases of Proposition 5.2 are those of `κ`. -/
theorem small_exponents_le {γ : ℝ} (cone : IsCone F X) (ratio : RankRatioLE F X .univ v) (hv : 0 ≤ v) (hγ : 0 ≤ γ)
    (pos : J ≠ 0) (hJ : J < 2 * a / δ) (gain : ∀ x ∈ X, totalDeficit N J f ≤ totalDeficit N J (f + x) + γ) :
    (∑ j ∈ Icc 1 J, exponentsEqual (onGenericLine N f) j : ℕ) * (2 * a / δ) ^ 2 ≤ kappa F a δ * v * γ := by
  unfold kappa
  split_ifs with char
  · have := small_exponents_le_of_large_char cone ratio hv gain (char.imp_right fun le => Nat.cast_lt.1 (hJ.trans_le le))
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans_eq (by ring)
  · have : Fact (ringChar F).Prime := ⟨CharP.char_prime_of_ne_zero F (not_or.1 char).1⟩
    have := small_exponents_le_of_pos_char cone ratio hv hγ gain pos (ringChar F)
    have := this.trans (by gcongr : _ ≤ 4 * (2 * a / δ) ^ 2 * (v * γ))
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans_eq (by ring)

/-- Theorem 5.1 for a square matrix that is invertible at some point `g`. -/
theorem amplification_square (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) (hv : 0 < v) (hR : 0 < R) (cone : IsCone F X)
    (ratio : RankRatioLE F X .univ v) (degree : ∀ b c, (N b c).totalDegree ≤ a)
    (hg : (N.map (MvPolynomial.eval g)).det ≠ 0) :
    ∃ f ∈ sums (kappa F a δ * v) X, (1 - δ) * R ≤ (N.map (MvPolynomial.eval f)).rank := by
  have hκ : 0 < kappa F a δ := lt_of_lt_of_le (by norm_num) (four_le_kappa ha hδ hδ')
  have area (f j) : deficit (onGenericLine N f) j ≤ a * R := by
    simpa using deficit_le (det_onGenericLine_ne_zero N f hg)
      (fun b c => (natDegree_onGenericLine_le N f b c).trans (degree b c)) j
  -- The exponents up to `J = ⌈2a/δ⌉ - 1` count as small.
  obtain ⟨J, pos, below, above⟩ : ∃ J : ℕ, J ≠ 0 ∧ J < 2 * a / δ ∧ 2 * a / δ ≤ J + 1 := by
    have : 1 < ⌈2 * a / δ⌉₊ := Nat.lt_ceil.2 (by rw [mul_div_assoc]; push_cast; linarith [one_le_degree_div_gap ha hδ hδ'])
    exact ⟨⌈2 * a / δ⌉₊ - 1, by omega, Nat.lt_ceil.1 (by omega), by rw [← Nat.cast_succ, ← Nat.ceil_le]; omega⟩
  -- Each step gains `η`, the fraction `1/(κv)` of the largest possible total deficit.
  obtain ⟨η, hη, steps⟩ : ∃ η, 0 < η ∧ kappa F a δ * v * η = 2 * a / δ * (a * R) :=
    ⟨2 * a / δ * (a * R) / (kappa F a δ * v), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have step (f) (missing : ¬ (1 - δ) * R ≤ (N.map (MvPolynomial.eval f)).rank) :
      ∃ x ∈ X, totalDeficit N J (f + x) + η ≤ totalDeficit N J f := by
    by_contra! stuck
    have few := small_exponents_le cone ratio hv.le hη.le pos below fun x hx => (stuck x hx).le
    have many := mul_lt_mul_of_pos_right (many_small_exponents hδ above (area f _) (not_le.1 missing))
      (by positivity : 0 < (2 * a / δ) ^ 2)
    exact (many.trans_le few).ne (by rw [steps]; field_simp)
  obtain ⟨f, hf, reached⟩ := exists_sum_of_descent (totalDeficit N J) hη step 0
  refine ⟨f, sums_mono ?_ subset_rfl hf, by rwa [zero_add] at reached⟩
  have start : totalDeficit N J 0 ≤ J * (a * R) := (sum_le_sum fun j _ => area 0 j).trans (by simp)
  rw [div_le_iff₀ hη, steps]
  exact (Nat.cast_le.2 start).trans (by push_cast; gcongr)

end Square

/-- **Theorem 5.1.** Pass to a square submatrix of maximal rank. -/
theorem amplification : Statements.Amplification := by
  intro F _ _ h a δ v ha hδ hδ' hv X cone ratio N
  obtain ⟨g, -, max⟩ := exists_max_of_bounded (Set.univ_nonempty (α := Fin h → F)) N.rank fun _ _ => Matrix.rank_le_width _
  suffices ∃ f ∈ sums (kappa F a δ * v) X, (1 - δ) * N.rank g ≤ N.rank f from this.imp fun f hf =>
    ⟨hf.1, fun g' => (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (max g' trivial)) (by linarith)).trans hf.2⟩
  rcases Nat.eq_zero_or_pos (N.rank g) with zero | pos
  · exact ⟨0, zero_mem_sums, by simp [zero]⟩
  obtain ⟨rows, cols, minor⟩ := Matrix.le_rank_iff_exists_minor.1 (le_refl (N.rank g))
  obtain ⟨f, hf, large⟩ := amplification_square (N := N.entries.submatrix rows cols) (g := g) ha hδ hδ' (by linarith) pos
    cone ratio (fun _ _ => N.degree_le _ _) minor
  exact ⟨f, hf, large.trans (Nat.cast_le.2 (Matrix.rank_submatrix_le (N.entries.map (MvPolynomial.aeval f)) rows cols))⟩

/-! ## From a cone to a barrier -/

/-- Theorem 5.1 without coordinates, for a finite-dimensional subspace `W` of any vector space. The matrix `N` has degree at
most `a` in the coefficients of any linear combination. -/
theorem amplify [Infinite F] (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) (hv : 1 ≤ v) {W : Submodule F V}
    [FiniteDimensional F W] {X : Set V} (cone : IsCone F X) (subset : X ⊆ W) (ratio : RankRatioLE F X W v) {p q : ℕ}
    (N : V → Matrix (Fin p) (Fin q) F) (degree : ∀ (h : ℕ) (L : (Fin h → F) →ₗ[F] V), IsPolyMap a fun ξ => N (L ξ)) :
    ∃ f ∈ sums (kappa F a δ * v) X, ∀ g ∈ W, (1 - δ) * (N g).rank ≤ (N f).rank := by
  -- Choose coordinates `π` on `W`, with inverse `L`.
  let e := (Module.finBasis F W).equivFun
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend e.toLinearMap
  have coordinates (g : W) : π g = e g := LinearMap.congr_fun hπ g
  let L := W.subtype ∘ₗ e.symm.toLinearMap
  have inverse (g) (hg : g ∈ W) : L (π g) = g := by simp [L, coordinates ⟨g, hg⟩]
  choose entry small value using fun i j => (degree _ L).hasDegreeLE (Matrix.entryLinearMap F F i j)
  let N' : PolyMatrix F _ a := ⟨p, q, .of entry, small⟩
  have same (ξ) : N'.rank ξ = (N (L ξ)).rank := congrArg Matrix.rank (Matrix.ext fun i j => (value i j ξ).symm)
  have onto : .univ ⊆ π '' W := fun ξ _ => ⟨e.symm ξ, (e.symm ξ).2, by rw [coordinates, e.apply_symm_apply]⟩
  obtain ⟨ξ, hξ, large⟩ :=
    amplification F _ a δ v ha hδ hδ' hv _ (cone.image π) ((ratio.image π).mono subset_rfl onto le_rfl) N'
  refine ⟨L ξ, sums_mono le_rfl ?_ (map_mem_sums L hξ), fun g hg => by simpa only [same, inverse g hg] using large (π g)⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rwa [inverse x (subset hx)]

/-- A matrix of degree `a`, evaluated at a polynomial map of degree `e`, is a polynomial map of degree `ae`. -/
theorem PolyMatrix.isPolyMap {κ : Type} {e : ℕ} (N : PolyMatrix F ι a) {c : (κ → F) → ι → F}
    (hc : ∀ i, HasDegreeLE (c · i) e) : IsPolyMap (a * e) fun ξ => N.entries.map (MvPolynomial.aeval (c ξ)) := by
  refine IsPolyMap.comp (Φ := fun c => N.entries.map (MvPolynomial.aeval c)) ?_ hc
  refine (IsPolyMap.sum (s := univ) fun i _ => .sum (s := univ) fun j _ =>
    .term (.of_eval (N.degree_le i j)) (Matrix.single i j (1 : F))).congr fun c => ?_
  simpa [MvPolynomial.aeval_eq_eval] using (Matrix.matrix_eq_sum_single (N.entries.map (MvPolynomial.eval c))).symm

/-- What a model of computation has to supply: a cone `X` of rank ratio at most `v` in the finite-dimensional space `W`,
such that sums of `κv` of its elements are easy. -/
structure IsEasyCone (a : ℕ) (δ : ℝ) (W : Set (AddMonoidAlgebra F ι)) (Easy : AddMonoidAlgebra F ι → Prop)
    (X : Set (AddMonoidAlgebra F ι)) (v : ℝ) : Prop where
  subspace : ∃ S : Submodule F (AddMonoidAlgebra F ι), FiniteDimensional F S ∧ W = S
  isCone : IsCone F X
  subset : X ⊆ W
  one_le : 1 ≤ v
  ratio : RankRatioLE F X W v
  easy : ∀ f ∈ sums (kappa F a δ * v) X, Easy f

/-- **Every barrier of the paper comes from an easy cone.** -/
theorem IsEasyCone.barrier [Infinite F] {W X : Set (AddMonoidAlgebra F ι)} {Easy : AddMonoidAlgebra F ι → Prop}
    (h : IsEasyCone a δ W Easy X v) (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1) : Barrier a δ W Easy := fun N => by
  obtain ⟨S, _, rfl⟩ := h.subspace
  obtain ⟨f, hf, large⟩ := amplify ha hδ hδ' h.one_le h.isCone h.subset h.ratio
    (fun f => N.entries.map (MvPolynomial.aeval f.coeff)) fun _ L => (N.isPolyMap (c := fun ξ => (L ξ).coeff) fun u =>
      (Finsupp.lapply u ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap ∘ₗ L).hasDegreeLE).mono (mul_one a).le
  exact ⟨f, sums_subset h.subset hf, h.easy f hf, large⟩

end RankBarrier
