import Froberg.TwoConstructions.ModuleToMap.MatricesOnLine
import Froberg.Dual.Semicontinuity
/-!
# A general tuple Yₗ(t)

The paper takes one general tuple, and checks each of its properties at a convenient special tuple. Here the special
tuples are mixed: a general point of the line through two tuples has the good properties of both.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
open AffineMap (lineMap lineMap_apply_module)
universe u

variable {F : Type u} [Field F]
variable {M M' : Type u} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
variable {n g : ℕ} {Λ : Type}

theorem isPolynomial_lineMap (a b : End F M) : IsPolynomial fun s : F => lineMap a b s := by
  simpa only [lineMap_apply_module] using IsPolynomial.segment a b

theorem lowersDegree_lineMap {G : ℕ → Submodule F M} {a b : End F M} (ha : LowersDegree G a) (hb : LowersDegree G b)
    (s : F) : LowersDegree G (lineMap a b s) := lineMap_apply_module a b s ▸ (ha.smul _).add (hb.smul s)

theorem commute_lineMap {f a b : End F M} (ha : Commute f a) (hb : Commute f b) (s : F) : Commute f (lineMap a b s) :=
  lineMap_apply_module a b s ▸ (ha.smul_right _).add_right (hb.smul_right s)

theorem intertwines_shiftSum {G : ℕ → Submodule F M} {Θ : M →ₗ[F] M'} {β : Type} [Fintype β] (up : β → ℕ → ℕ)
    (ω : β → F) {Y : β → End F M} {Y' : β → End F M'} (h : ∀ b, Intertwines G Θ (Y b) (Y' b)) :
    Intertwines (fun s => vectors ℕ (G s)) (diag ℕ Θ) (shiftSum up fun b => ω b • Y b)
      (shiftSum up fun b => ω b • Y' b) := by
  refine ⟨lowersDegree_shiftSum up fun b => (h b).1.smul (ω b), fun s φ hφ => funext fun a => ?_⟩
  rw [diag_apply, shiftSum_apply, shiftSum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, (h b).2 s _ (mem_vectors.1 hφ _), diag_apply]

/-- A quotient of `r` copies of a tuple has at most `r` times as many solutions. -/
theorem solutionDim_le_of_embeds {G : ℕ → Submodule F M} {G' : ℕ → Submodule F M'} {r : ℕ} {Θ : M →ₗ[F] (Fin r → M')}
    {Y : Λ → Fin (g + 1) → End F M} {Y' : Λ → Fin (g + 1) → End F M'}
    (hE : Embeds G (fun s => vectors (Fin r) (G' s)) Θ) (hI : ∀ l b, Intertwines G Θ (Y l b) (diag (Fin r) (Y' l b)))
    (D : ℕ) [FiniteDimensional F (G' D)] (o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) (ω : Λ → Fin (g + 1) → F) :
    solutionDim (G D) Y o c S d ω ≤ r * solutionDim (G' D) Y' o c S d ω := by
  unfold solutionDim
  rw [← dim_vectors_fin]
  let θ : Fin r → M →ₗ[F] M' := fun w => (LinearMap.proj w : (Fin r → M') →ₗ[F] M') ∘ₗ Θ
  have hθ : ∀ w l b, Intertwines G (θ w) (Y l b) (Y' l b) := fun w l b =>
    ⟨(hI l b).1, fun s m hm => congrFun ((hI l b).2 s m hm) w⟩
  refine dim_le_of_injective (LinearMap.pi fun w => diag ℕ (θ w)) (fun φ hφ w hw => ?_)
    fun φ hφ e => funext fun a => (hE D _ (hφ.1.1 a)).2 (funext fun w => congrFun (congrFun e w) a)
  exact mem_moduloPowers_of_intertwines (G := fun s => vectors ℕ (G s)) (Θ := diag ℕ (θ w)) (s := D) (m := φ)
    (fun l _ => intertwines_shiftSum _ (ω l) (hθ w l)) ⟨mem_vectors.2 hφ.1.1, hφ.2⟩
    ⟨fun a => (hE D _ (hφ.1.1 a)).1 w hw, fun a ha => by rw [diag_apply, hφ.1.2 a ha, map_zero]⟩

/-- A general tuple has the fewest solutions. -/
theorem eventually_solutionDim_le (T : Submodule F M) [FiniteDimensional F T] (Y : F → Λ → Fin (g + 1) → End F M)
    (hY : ∀ l b, IsPolynomial fun s => Y s l b) (o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) (ω : Λ → Fin (g + 1) → F)
    (s₀ : F) : ∀ᶠ s in cofinite, solutionDim T (Y s) o c S d ω ≤ solutionDim T (Y s₀) o c S d ω :=
  eventually_dim_moduloPowers_le (supportedOn (Finset.Ico o (o + c)) T) S
    (fun s l => polyMap fun b => ω l b • Y s l b)
    (fun l _ => IsPolynomial.shiftSum _ fun b => (hY l b).const_smul (ω l b)) d s₀

/-- Generating the source is an open condition. -/
theorem eventually_generatesSource (T : Submodule F M) [FiniteDimensional F T] (x : Fin n → End F M)
    (Y : F → Fin (g + 1) → End F M) (hY : ∀ b, IsPolynomial fun s => Y s b) (p : Fin n → F) (s₀ : F)
    (h : ∀ φ ∈ supportedOn (Finset.range (2 * g)) T, (∀ j, ∀ a < g, x j (φ (a + g)) = p j • x j (φ a)) →
      (∀ a < g, ∑ b : Fin (g + 1), Y s₀ b (φ (a + b.1)) = 0) → φ = 0) :
    ∀ᶠ s in cofinite, ∀ φ ∈ supportedOn (Finset.range (2 * g)) T,
      (∀ j, ∀ a < g, x j (φ (a + g)) = p j • x j (φ a)) →
      (∀ a < g, ∑ b : Fin (g + 1), Y s b (φ (a + b.1)) = 0) → φ = 0 := by
  let π : ℕ → (ℕ → M) →ₗ[F] M := fun a => LinearMap.proj a
  obtain ⟨T', hfd, hT'⟩ : ∃ T' : Submodule F (ℕ → M), FiniteDimensional F T' ∧ ∀ φ, φ ∈ T' ↔
      φ ∈ supportedOn (Finset.range (2 * g)) T ∧ ∀ j, ∀ a < g, x j (φ (a + g)) = p j • x j (φ a) :=
    ⟨jointKernel (supportedOn (Finset.range (2 * g)) T) fun i : Fin n × Fin g =>
      x i.1 ∘ₗ π (i.2.1 + g) - p i.1 • (x i.1 ∘ₗ π i.2.1), inferInstance,
      fun φ => ⟨fun h => ⟨h.1, fun j a ha => sub_eq_zero.1 (h.2 (j, ⟨a, ha⟩))⟩,
        fun h => ⟨h.1, fun i => sub_eq_zero.2 (h.2 i.1 i.2.1 i.2.2)⟩⟩⟩
  let f (s : F) (a : Fin g) : (ℕ → M) →ₗ[F] M := π a.1 ∘ₗ polyMap (Y s)
  have h0 : jointKernel T' (f s₀) ≤ ⊥ := fun φ hφ => (Submodule.mem_bot F).2
    (h φ ((hT' φ).1 hφ.1).1 ((hT' φ).1 hφ.1).2 fun a ha => hφ.2 ⟨a, ha⟩)
  filter_upwards [eventually_dim_jointKernel_le T' f (fun a φ _ =>
    ((IsPolynomial.shiftSum (fun (b : Fin (g + 1)) a => a + b.1) hY).app (.const φ)).map (π a.1)) s₀]
    with s hs φ hφ hx hy
  have e := eq_bot_of_dim_le (hs.trans ((dim_mono h0).trans dim_bot.le))
  exact (Submodule.mem_bot F).1 (e.le ⟨(hT' φ).2 ⟨hφ, hx⟩, fun a => hy a.1 a.2⟩)

/-- Through two tuples runs a line `J`. Its general point satisfies every bound on the solutions that either of them
does, and makes the source free if the first one does. -/
theorem MatricesOnLine.mix (L L' : MatricesOnLine F n Λ g) : ∃ J : F → MatricesOnLine F n Λ g,
    (∀ (D o c : ℕ) (S : Finset Λ) (d : Λ → ℕ) (ω : Λ → Fin (g + 1) → F) (b : ℝ),
      solutionDim (L.G D) L.Y o c S d ω ≤ b * dim (L.G 0) ∨ solutionDim (L'.G D) L'.Y o c S d ω ≤ b * dim (L'.G 0) →
      ∀ᶠ s in cofinite, solutionDim ((J s).G D) (J s).Y o c S d ω ≤ b * dim ((J s).G 0)) ∧
    ∀ (i : Λ) (p : Fin n → F), L.GeneratesSource i p → ∀ᶠ s in cofinite, (J s).GeneratesSource i p := by
  obtain ⟨r, c, hr, hc, hΘ⟩ := exists_tensor L'.free
  obtain ⟨r', Θ, hr', hE, hI⟩ := hΘ L.M L.G L.x L.free.isGenerated
  have hdim : dim (vectors (Fin r) (L.G 0)) = r * dim (L.G 0) := dim_vectors_fin r _
  have hmix : ∀ l b f, Commute (diag (Fin r) (L.Y l b)) (matrixOf (c f) L.x) :=
    fun l b f => commute_diag_matrixOf _ fun j => ((L.isLinearMatrix l b).2 j).symm
  -- The Kronecker sums on the tensor product.
  obtain ⟨Y, polynomial, at_zero, at_one, linear, commute⟩ : ∃ Y : F → Λ → Fin (g + 1) → End F (Fin r → L.M),
      (∀ l b, IsPolynomial fun s => Y s l b) ∧ (∀ l b, Y 0 l b = diag (Fin r) (L.Y l b)) ∧
      (∀ l b, Y 1 l b = matrixOf (c (L'.Y l b)) L.x) ∧
      (∀ s l b, IsLinearMatrix (fun s => vectors (Fin r) (L.G s)) (fun j => diag (Fin r) (L.x j)) (Y s l b)) ∧
      ∀ s l l', l ≠ l' → ∀ b b', Commute (Y s l b) (Y s l' b') :=
    ⟨fun s l b => lineMap (diag (Fin r) (L.Y l b)) (matrixOf (c (L'.Y l b)) L.x) s,
      fun l b => isPolynomial_lineMap _ _, by simp, by simp, fun s l b =>
        ⟨lowersDegree_lineMap (lowersDegree_diag _ (L.isLinearMatrix l b).1)
          (lowersDegree_matrixOf _ L.free.isGenerated.lowers) s,
        fun j => commute_lineMap (commute_diag _ ((L.isLinearMatrix l b).2 j))
          (commute_diag_matrixOf _ (L.free.isGenerated.commute j)) s⟩,
      fun s l l' e b b' => commute_lineMap
        (commute_lineMap (commute_diag _ (L.commute l l' e b b').symm) (hmix l' b' _) s).symm
        (commute_lineMap (hmix l b _).symm (hc _ _ (L'.isLinearMatrix l' b') (L'.isLinearMatrix l b)
          (L'.commute l l' e b b').symm L.M L.x L.free.isGenerated.commute) s).symm s⟩
  have hpos : 0 < dim (vectors (Fin r) (L.G 0)) := by
    rw [hdim, hr]
    exact mul_pos L'.pos L.pos
  refine ⟨fun s => ⟨Fin r → L.M, fun s => vectors (Fin r) (L.G s), fun j => diag (Fin r) (L.x j), Y s,
    L.free.copies (Fin r), linear s, commute s, hpos⟩, fun D o c' S d ω b h => ?_, fun i p h => ?_⟩
  · obtain ⟨s₀, hs₀⟩ : ∃ s₀, solutionDim (vectors (Fin r) (L.G D)) (Y s₀) o c' S d ω ≤
        b * dim (vectors (Fin r) (L.G 0)) := by
      rw [hdim]
      rcases h with h | h
      · refine ⟨0, (solutionDim_le_of_embeds (G := fun s => vectors (Fin r) (L.G s)) (G' := L.G) (r := r)
          (Θ := LinearMap.id) (Y := Y 0) (Y' := L.Y) (fun _ _ hm => ⟨hm, id⟩)
          (fun l b => ⟨(linear 0 l b).1, fun _ m _ => LinearMap.congr_fun (at_zero l b) m⟩) D o c' S d ω).trans ?_⟩
        have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
        linarith
      · refine ⟨1, (solutionDim_le_of_embeds (Y := Y 1) (Y' := L'.Y) hE
          (fun l b => by rw [at_one]; exact hI _ (L'.isLinearMatrix l b)) D o c' S d ω).trans ?_⟩
        rw [hr, hr']
        have := mul_le_mul_of_nonneg_left h L.pos.le
        linarith
    exact (eventually_solutionDim_le (vectors (Fin r) (L.G D)) Y polynomial o c' S d ω s₀).mono
      fun s hs => hs.trans hs₀
  · refine eventually_generatesSource (vectors (Fin r) (L.G 2)) (fun j => diag (Fin r) (L.x j)) (fun s => Y s i)
      (polynomial i) p 0 fun φ hφ hx hy => funext fun a => funext fun w => ?_
    refine congrFun (h (fun a => φ a w) ⟨fun a => mem_vectors.1 (hφ.1 a) w, fun a ha => congrFun (hφ.2 a ha) w⟩
      (fun j a ha => congrFun (hx j a ha) w) fun a ha => ?_) a
    have := congrFun (hy a ha) w
    simp only [Finset.sum_apply, at_zero, diag_apply] at this
    exact this

/-- Finitely many bounds on the solutions that can be met separately can be met together. -/
theorem solutionDim_together [Infinite F] {g : ℕ} (L₀ : MatricesOnLine F n Λ g) {ι : Type} (A : Finset ι) (D : ℕ)
    (S : Finset Λ) (d : Λ → ℕ) (o c : ι → ℕ) (ω : ι → Λ → Fin (g + 1) → F) (b : ι → ℝ)
    (h : ∀ t ∈ A, ∃ L : MatricesOnLine F n Λ g, solutionDim (L.G D) L.Y (o t) (c t) S d (ω t) ≤ b t * dim (L.G 0)) :
    ∃ L : MatricesOnLine F n Λ g, ∀ t ∈ A, solutionDim (L.G D) L.Y (o t) (c t) S d (ω t) ≤ b t * dim (L.G 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨L₀, fun t ht => (Finset.notMem_empty t ht).elim⟩
  | insert a A _ ih =>
    obtain ⟨L, hL⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨L', hL'⟩ := ih fun t ht => h t (Finset.mem_insert_of_mem ht)
    obtain ⟨J, hJ, _⟩ := L.mix L'
    obtain ⟨s, hs⟩ := ((Filter.eventually_all_finset (insert a A)).2 fun t ht => hJ D (o t) (c t) S d (ω t) (b t) (by
      rcases Finset.mem_insert.1 ht with e | ht
      · rw [e]; exact Or.inl hL
      · exact Or.inr (hL' t ht))).exists
    exact ⟨J s, hs⟩

/-- Weights can be made part of the matrices. -/
theorem absorb_weights {g : ℕ} (L : MatricesOnLine F n Λ g) {D o c : ℕ} {S : Finset Λ} {d : Λ → ℕ}
    {ω : Λ → Fin (g + 1) → F} {b : ℝ} (h : solutionDim (L.G D) L.Y o c S d ω ≤ b * dim (L.G 0)) :
    ∃ L' : MatricesOnLine F n Λ g, solutionDim (L'.G D) L'.Y o c S d (fun _ _ => 1) ≤ b * dim (L'.G 0) := by
  have e : solutionDim (L.G D) (fun l b => ω l b • L.Y l b) o c S d (fun _ _ => 1) =
      solutionDim (L.G D) L.Y o c S d ω := by
    simp only [solutionDim, one_smul]
  exact ⟨⟨L.M, L.G, L.x, fun l b => ω l b • L.Y l b, L.free,
    fun l b => ⟨(L.isLinearMatrix l b).1.smul _, fun j => ((L.isLinearMatrix l b).2 j).smul_right _⟩,
    fun l l' hne b b' => ((L.commute l l' hne b b').smul_right _).smul_left _, L.pos⟩,
    e.le.trans h⟩

end Froberg.Dual
