import RankBarrier.Amplification.Exponents
import RankBarrier.Background.Subspaces

/-!
# The limit of the graph (Section A.2)

`limitGraph M j` is the space `G_j`, the limit at `t = 0` of the graph of `t^(-j) M(t)`. It consists of the pairs
`(u(0), w(0))` with `M u = t^j w`. This file has the linear algebra behind Lemma A.1, for any matrix of polynomials:

* the exponents equal to `j` keep `G_j` from being a direct sum of its two halves;
* when `M` is deformed, all of `G_j` persists, except for as many dimensions as the deformation gains modulo `t^j`;
* the linear equations of `G_j` remain valid over any algebra.
-/

noncomputable section

namespace RankBarrier

open Matrix Polynomial Module Filter

variable {S T K m n : Type} [CommRing S] [CommRing T] [Field K] [Fintype n] {j : ℕ}

/-- The pairs `(u, w)` of vectors of polynomials with `M u = t^j w`. -/
def scaledGraph (M : Matrix m n S[X]) (j : ℕ) : Submodule S (n ⊕ m → S[X]) where
  carrier := {y | M *ᵥ (y ∘ .inl) = (X ^ j : S[X]) • (y ∘ .inr)}
  zero_mem' := (mulVec_zero M).trans (smul_zero _).symm
  add_mem' {y y'} h h' := (mulVec_add M (y ∘ .inl) (y' ∘ .inl)).trans (by rw [h, h', ← smul_add]; rfl)
  smul_mem' c y h := (mulVec_smul M c (y ∘ .inl)).trans (by rw [h, smul_comm]; rfl)

/-- The limit `G_j` of the graph of `t^(-j) M(t)`. -/
def limitGraph (M : Matrix m n S[X]) (j : ℕ) : Submodule S (n ⊕ m → S) := (scaledGraph M j).map atZero

/-- A substitution that replaces `t` with `ct` multiplies the second half of `G_j` by `c^j`. -/
theorem substitute_mem_limitGraph {M : Matrix m n S[X]} {g : n ⊕ m → S} (hg : g ∈ limitGraph M j) (Φ : S[X] →+* T[X])
    {c : T} (hc : Φ X = C c * X) {φ : S → T} (hφ : ∀ s, (Φ (C s)).coeff 0 = φ s) :
    Sum.elim (fun b => φ (g (.inl b))) (fun b => c ^ j * φ (g (.inr b))) ∈ limitGraph (M.map Φ) j := by
  obtain ⟨y, hy, rfl⟩ := hg
  have value (p : S[X]) : (Φ p).coeff 0 = φ (p.coeff 0) := by
    conv_lhs => rw [← divX_mul_X_add p]
    rw [map_add, map_mul, hc]
    simp [hφ]
  refine ⟨Sum.elim (Φ ∘ y ∘ .inl) fun b => C (c ^ j) * Φ (y (.inr b)), _root_.funext fun b => ?_, ?_⟩
  · refine (Φ.map_mulVec M (y ∘ .inl) b).symm.trans ?_
    rw [show M *ᵥ (y ∘ .inl) = _ from hy]
    simp [hc]
    ring
  · ext (b | b)
    · exact value _
    · exact (coeff_C_mul _).trans (congrArg _ (value _))

/-- The projection `π` to the second half. -/
def secondHalf : (n ⊕ m → K) →ₗ[K] n ⊕ m → K where
  toFun g := Sum.elim 0 (g ∘ .inr)
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp

/-- If `(u₀, 0)` lies in `G_j`, then `u₀` is the initial value of a solution modulo `t^(j+1)`. -/
theorem mem_initialValues_succ {M : Matrix m n K[X]} {g : n ⊕ m → K} (hg : g ∈ limitGraph M j)
    (zero : ∀ b, g (.inr b) = 0) : g ∘ .inl ∈ initialValues M (j + 1) := by
  obtain ⟨y, hy, rfl⟩ := hg
  choose w hw using fun b => X_dvd_iff.2 (zero b)
  refine mem_initialValues.2 ⟨y ∘ .inl, w, Eq.trans hy ?_, rfl⟩
  ext1 b
  simp [hw b, pow_succ, mul_assoc]

variable [Fintype m]

/-- **Lemma A.1(a).** The map from `G_j` to the quotient by `G_j` that `π` induces has rank at least `n_j`. -/
theorem exponentsEqual_add_finrank_le (M : Matrix m n K[X]) (j : ℕ) :
    exponentsEqual M j + finrank K (limitGraph M j ⊓ (limitGraph M j).comap secondHalf : Submodule K _) ≤
      finrank K (limitGraph M j) := by
  set G := limitGraph M j
  let first := LinearMap.funLeft K K (Sum.inl : n → n ⊕ m)
  have all : initialValues M j ≤ G.map first := fun _ h =>
    let ⟨u, w, hu, e⟩ := mem_initialValues.1 h
    ⟨_, ⟨Sum.elim u w, hu, rfl⟩, e⟩
  have split : (G ⊓ G.comap secondHalf).map first ≤ initialValues M (j + 1) := by
    rintro _ ⟨g, ⟨hg, hπ⟩, rfl⟩
    convert mem_initialValues_succ (G.sub_mem hg hπ) fun _ => sub_self _ using 1
    exact _root_.funext fun _ => (sub_zero _).symm
  have : exponentsAtLeast M j ≤ _ := Submodule.finrank_mono all
  have : _ ≤ exponentsAtLeast M (j + 1) := Submodule.finrank_mono split
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker first) (inf_le_left : G ⊓ G.comap secondHalf ≤ G))
  have := Submodule.finrank_map_add_finrank_inf_ker first G
  have := Submodule.finrank_map_add_finrank_inf_ker first (G ⊓ G.comap secondHalf)
  have := exponentsEqual_add_exponentsAtLeast M j
  omega

/-- Since `π` is symmetric, the same holds for the linear equations of `G_j`. -/
theorem exponentsEqual_add_finrank_perp_le (M : Matrix m n K[X]) (j : ℕ) :
    exponentsEqual M j + finrank K ((limitGraph M j).perp ⊓ (limitGraph M j).perp.comap secondHalf : Submodule K _) ≤
      finrank K (limitGraph M j).perp := by
  have := exponentsEqual_add_finrank_le M j
  generalize limitGraph M j = G at *
  have le : G.perp ⊓ G.perp.comap secondHalf ≤ (G ⊔ G.map secondHalf).perp := by
    rw [Submodule.perp_sup]
    refine inf_le_inf_left _ ?_
    rintro φ hφ _ ⟨g, hg, rfl⟩
    simpa [dotProduct, secondHalf] using hφ g hg
  have := Submodule.finrank_add_finrank_le_of_le_perp le
  have := Submodule.finrank_add_finrank_perp G
  have := finrank_sup_map_add_finrank_inf_comap secondHalf G G
  omega

/-- The linear equations of `G_j` hold for the solutions with coefficients in any `K`-algebra. To see this, apply a linear
functional to all coefficients. -/
theorem dotProduct_eq_zero_of_mem_limitGraph_map {M : Matrix m n K[X]} {φ : n ⊕ m → K} (hφ : φ ∈ (limitGraph M j).perp)
    (σ : K →+* T) {g : n ⊕ m → T} (hg : g ∈ limitGraph (M.map (Polynomial.map σ)) j) : ∑ i, σ (φ i) * g i = 0 := by
  letI := σ.toAlgebra
  obtain ⟨y, hy, rfl⟩ := hg
  by_contra ne
  obtain ⟨l, one, -⟩ := Submodule.exists_dual_eq_one_of_notMem (S := (⊥ : Submodule K T)) (mt (Submodule.mem_bot K).1 ne)
  have linear (c : K) (x : T) : l (σ c * x) = c * l x := l.map_smul c x
  have (p : T[X]) : ∃ q : K[X], ∀ k, q.coeff k = l (p.coeff k) := by
    induction p using Polynomial.induction_on' with
    | add _ _ ih ih' => exact let ⟨q, h⟩ := ih; let ⟨q', h'⟩ := ih'; ⟨q + q', by simp [h, h']⟩
    | monomial k x => exact ⟨monomial k (l x), by simp [coeff_monomial, apply_ite l]⟩
  choose Λ hΛ using this
  have solves : Λ ∘ y ∈ scaledGraph M j := _root_.funext fun b => Polynomial.ext fun k => by
    have := congrArg (fun p => l (p.coeff k)) (congrFun hy b)
    simp only [Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul'] at this ⊢
    simpa [mulVec, dotProduct, finsetSum_coeff, coeff_mul, hΛ, linear, apply_ite l] using this
  have := Submodule.mem_perp'.1 hφ _ ⟨_, solves, rfl⟩
  simp only [dotProduct, atZero_apply, Function.comp_apply, hΛ, ← linear, ← map_sum] at this
  exact zero_ne_one (this.symm.trans one)

/-! ## Deformations

The coefficients of `M` are now polynomials in a second variable `τ`. -/

/-- The member `M_τ` of the family. -/
def specializeAt (M : Matrix m n K[X][X]) (τ : K) : Matrix m n K[X] := M.map (Polynomial.map (evalRingHom τ))

/-- The pairs `(u(0, 0), w(0, 0))` for which `M u = t^j w` holds identically in `τ`. -/
def persistentGraph (M : Matrix m n K[X][X]) (j : ℕ) : Submodule K (n ⊕ m → K) :=
  ((limitGraph M j).restrictScalars K).map atZero

omit [Fintype m] in
/-- A solution at `τ = 0` persists if it does so modulo `t^j`. -/
theorem atZero_mem_persistentGraph {M : Matrix m n K[X][X]} {y : n ⊕ m → K[X]} (hy : y ∈ scaledGraph (specializeAt M 0) j)
    (persists : jet j (y ∘ .inl) ∈ limitKernel (toeplitz M j)) : atZero y ∈ persistentGraph M j := by
  obtain ⟨c, hc, agree⟩ := persists
  obtain ⟨u, rfl, -⟩ := exists_jet_eq c
  obtain ⟨w, hw⟩ := jet_mem_kernelModulo.1 hc
  let ε : K[X][X] →+* K[X] := mapRingHom (evalRingHom 0)
  have coeff_ε (p : K[X][X]) (k : ℕ) : (ε p).coeff k = (p.coeff k).coeff 0 := by simp [ε, coeff_zero_eq_eval_zero]
  have ε_X : ε X = X := map_X _
  have ε_const (p : K[X]) : ε (p.map C) = p := by ext k; simp [coeff_ε]
  -- Correct `u` by a multiple of `t^j`, so that it agrees with `y` at `τ = 0`.
  obtain ⟨r, hr⟩ := (jet_eq_zero_iff (j := j) (u := y ∘ .inl - ε ∘ u)).1 <| _root_.funext fun x => by
    simpa [coeff_ε, sub_eq_zero] using (agree x).symm
  let y' : n ⊕ m → K[X][X] := Sum.elim (u + (X ^ j : K[X][X]) • fun b => (r b).map C) (w + M *ᵥ fun b => (r b).map C)
  have hy' : M *ᵥ (y' ∘ .inl) = (X ^ j : K[X][X]) • (y' ∘ .inr) := by
    simp only [y', Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_add, mulVec_smul, hw, smul_add]
  have left : ε ∘ y' ∘ .inl = y ∘ .inl := _root_.funext fun b => by
    simpa [y', ε_X, ε_const] using (eq_add_of_sub_eq' (congrFun hr b)).symm
  have right (b : m) : ε (y' (.inr b)) = y (.inr b) := by
    have := ε.map_mulVec M (y' ∘ .inl) b
    rw [left, hy', show M.map ε *ᵥ (y ∘ .inl) = _ from hy] at this
    simpa [ε_X, X_ne_zero] using this
  refine ⟨_, ⟨y', hy', rfl⟩, _root_.funext fun i => (coeff_ε _ 0).symm.trans (congrArg (coeff · 0) ?_)⟩
  exact Sum.rec (motive := fun i => ε (y' i) = y i) (congrFun left) right i

/-- The codimension of the persistent part of `G_j` is at most that of the persistent part of the kernel modulo `t^j`. -/
theorem finrank_limitGraph_add_finrank_limitKernel_le (M : Matrix m n K[X][X]) (j : ℕ) :
    finrank K (limitGraph (specializeAt M 0) j) + finrank K (limitKernel (toeplitz M j)) ≤
      finrank K (persistentGraph M j) + deficit (specializeAt M 0) j := by
  set G := limitGraph (specializeAt M 0) j
  -- Choose a solution for each element of `G`, linearly, and let `ψ` reduce it modulo `t^j`.
  obtain ⟨lift, solves, value⟩ := exists_linear_lift atZero (scaledGraph (specializeAt M 0) j)
  let ψ : G →ₗ[K] n × Fin j → K := jet j ∘ₗ LinearMap.funLeft K K[X] Sum.inl ∘ₗ lift
  have inside : LinearMap.range ψ ⊔ limitKernel (toeplitz M j) ≤ kernelModulo (specializeAt M 0) j := by
    refine sup_le (by rintro _ ⟨g, rfl⟩; exact jet_mem_kernelModulo.2 ⟨_, solves g⟩) ?_
    rintro c ⟨u, hu, e⟩
    obtain rfl : evalRingHom 0 ∘ u = c := _root_.funext fun x => (coeff_zero_eq_eval_zero _).symm.trans (e x)
    refine LinearMap.mem_ker.2 (_root_.funext fun x => ?_)
    rw [mulVecLin_apply, specializeAt, ← toeplitz_map, ← RingHom.map_mulVec, hu]
    exact map_zero _
  have persists : ((limitKernel (toeplitz M j)).comap ψ).map G.subtype ≤ persistentGraph M j := by
    rintro _ ⟨g, hg, rfl⟩
    exact (value g ▸ atZero_mem_persistentGraph (solves g) hg : (g : n ⊕ m → K) ∈ _)
  have : _ ≤ deficit (specializeAt M 0) j := Submodule.finrank_mono inside
  have := (Submodule.finrank_map_subtype_eq G _).ge.trans (Submodule.finrank_mono persists)
  have := Submodule.finrank_comap ψ (limitKernel (toeplitz M j))
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ψ) (limitKernel (toeplitz M j))
  have := LinearMap.finrank_range_add_finrank_ker ψ
  omega

/-- **All of `G_j` persists, up to the generic gain in rank modulo `t^j`.** -/
theorem eventually_finrank_limitGraph_le (M : Matrix m n K[X][X]) (j : ℕ) : ∀ᶠ τ in cofinite,
    finrank K (limitGraph (specializeAt M 0) j) + deficit (specializeAt M τ) j ≤
      finrank K (persistentGraph M j) + deficit (specializeAt M 0) j := by
  filter_upwards [eventually_card_le_rank_add_limitKernel (toeplitz M j)] with τ hτ
  rw [show (toeplitz M j).map (eval τ) = toeplitz (specializeAt M τ) j from toeplitz_map M (evalRingHom τ)] at hτ
  have : _ + deficit (specializeAt M τ) j = _ := rank_add_finrank_ker (toeplitz (specializeAt M τ) j)
  have := finrank_limitGraph_add_finrank_limitKernel_le M j
  omega

end RankBarrier
