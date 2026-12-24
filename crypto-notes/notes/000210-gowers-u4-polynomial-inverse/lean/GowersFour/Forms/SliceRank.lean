import GowersFour.Background.PrimeField
/-! # A trilinear form of small analytic rank vanishes on large subspaces (Appendix A) -/

noncomputable section

open BigOperators Module LinearMap
open Finset hiding range

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G X Z : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
  [AddCommGroup X] [Module (ZMod p) X] [Finite X] [AddCommGroup Z] [Module (ZMod p) Z] [Finite Z]

/-- A submodular function of subspaces has a largest minimizer. -/
theorem exists_largest_minimizer (Ψ : Submodule (ZMod p) X → ℝ) (submodular : ∀ H K, Ψ (H ⊔ K) + Ψ (H ⊓ K) ≤ Ψ H + Ψ K) :
    ∃ H, (∀ K, Ψ H ≤ Ψ K) ∧ ∀ K, Ψ K ≤ Ψ H → K ≤ H := by
  obtain ⟨H, least, largest⟩ := Set.exists_max_image {H | ∀ K, Ψ H ≤ Ψ K} dim (Set.toFinite _) (Finite.exists_min Ψ)
  refine ⟨H, least, fun K hK => left_eq_sup.1 (Submodule.eq_of_le_of_finrank_le le_sup_left ?_)⟩
  exact Nat.cast_le.1 (largest (H ⊔ K) fun L => by linarith [submodular H K, least (H ⊓ K), least L])

/-- **Lemma A.1.** The noncommutative rank of a space of matrices is at most twice their average rank. The subspace that
is nearest on average to the graphs of the `M y` is invariant under the shears that permute those graphs. -/
theorem exists_shrunk_subspace (M : G →ₗ[ZMod p] X →ₗ[ZMod p] Z) :
    ∃ (X₀ : Submodule (ZMod p) X) (Z₀ : Submodule (ZMod p) Z),
      (∀ y, ∀ x ∈ X₀, M y x ∈ Z₀) ∧ codim X₀ + dim Z₀ ≤ 2 * 𝔼 y, rank (M y) := by
  let graph (y : G) : X →ₗ[ZMod p] X × Z := LinearMap.id.prod (M y)
  obtain ⟨H, least, largest⟩ := exists_largest_minimizer (fun H => dim H - 2 * 𝔼 y, dim (H.comap (graph y))) fun H K => by
    have := univ.expect_le_expect fun y _ =>
      (dim_sup_add_dim_inf (H.comap (graph y)) (K.comap (graph y))).ge.trans (add_le_add
        (dim_mono _ ((H ⊔ K).comap (graph y)) (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right)))
        (dim_mono _ ((H ⊓ K).comap (graph y)) le_rfl))
    rw [expect_add_distrib, expect_add_distrib] at this
    linarith [dim_sup_add_dim_inf H K]
  have invariant (y : G) {x : X} {z : Z} (h : (x, z + M y x) ∈ H) : (x, z) ∈ H := by
    let shear := (fst _ X Z).prod (snd _ X Z + M y ∘ₗ fst _ X Z)
    have injective : Function.Injective shear := fun u v e => by
      obtain ⟨(e₁ : u.1 = v.1), (e₂ : u.2 + M y u.1 = v.2 + M y v.1)⟩ := Prod.mk.inj e
      exact Prod.ext e₁ (by rwa [e₁, add_left_inj] at e₂)
    have permutes (y' : G) : (H.comap shear).comap (graph y') = H.comap (graph (y' + y)) := by
      simp only [graph, map_add]
      rfl
    refine largest (H.comap shear) ?_ h
    simp only [permutes, mean_add_right y fun y' => dim (H.comap (graph y'))]
    exact sub_le_sub_right (Nat.cast_le.2 ((Submodule.finrank_map_of_injective injective _).ge.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _)))) _
  refine ⟨H.comap (graph 0), (H ⊓ ker (fst _ X Z)).map (snd _ X Z), fun y x (hx : (x, M 0 x) ∈ H) => ?_, ?_⟩
  · exact ⟨(x, M y x) - (x, M 0 x), ⟨H.sub_mem (invariant (-y) (by simpa using hx)) hx, sub_self x⟩, by simp⟩
  have same : 𝔼 y, dim (H.comap (graph y)) ≤ dim (H.comap (graph 0)) :=
    expect_le univ_nonempty fun y _ => dim_mono _ _ fun x (hx : (x, M y x) ∈ H) =>
      invariant y (z := M 0 x) (by simpa using hx)
  have compare : 𝔼 y, (finrank (ZMod p) X - rank (M y)) ≤ 𝔼 y, dim ((range (graph 0)).comap (graph y)) :=
    expect_le_expect fun y _ => by
      rw [← codim_ker, codim, sub_sub_cancel]
      exact dim_mono _ _ fun x (hx : M y x = 0) => ⟨x, Prod.ext rfl (show M 0 x = M y x by simp [hx])⟩
  rw [expect_sub_distrib, Fintype.expect_const] at compare
  have size : dim (range (graph 0)) ≤ finrank (ZMod p) X := Nat.cast_le.2 (graph 0).finrank_range_le
  have shadow := dim_mono (H.comap (graph 0)) (H.map (fst _ X Z)) fun x hx => ⟨_, hx, rfl⟩
  unfold codim
  linarith [least (range (graph 0)), dim_map_add_dim_inf_ker (fst _ X Z) H, dim_map_le (snd _ X Z) (H ⊓ ker (fst _ X Z))]

/-- Among the pairs with `T x y = 0`, the mean rank of `T x` is at most the analytic rank. -/
theorem mean_rank_le (T : TrilinearForm p G) [∀ x y, Decidable (T x y = 0)] {s : ℝ}
    (h : Large p s (𝔼 x, Pr[y, T x y = 0])) : (𝔼 x, 𝔼 y, if T x y = 0 then rank (T x) - s else 0) ≤ 0 := by
  have each (x) : (𝔼 y, if T x y = 0 then rank (T x) - s else 0) * Real.log p ≤ (p : ℝ) ^ (-s) - Pr[y, T x y = 0] := by
    have convex := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log p * (rank (T x) - s)))
      (prime_rpow_pos (p := p) (-rank (T x))).le
    rw [← Real.rpow_def_of_pos prime_pos, ← Real.rpow_add prime_pos, ← add_sub_assoc, neg_add_cancel, zero_sub] at convex
    rw [← ex_unif_eq_expect, Law.ex_ite, pr_apply_eq_zero]
    linarith
  have mean := univ.expect_le_expect fun x _ => each x
  rw [← expect_mul, expect_sub_distrib, Fintype.expect_const] at mean
  exact le_of_mul_le_mul_right (mean.trans ((sub_nonpos.2 h).trans (zero_mul _).ge)) (Real.log_pos one_lt_prime)

set_option maxSynthPendingDepth 3 in
/-- **Proposition 9.1.** A form of analytic rank at most `s` vanishes on a product of three subspaces whose codimensions
sum to at most `3 s`. -/
theorem exists_vanishing_product (T : TrilinearForm p G) {s : ℝ} (h : Large p s (𝔼 x, Pr[y, T x y = 0])) :
    ∃ V₁ V₂ V₃ : Submodule (ZMod p) G, codim V₁ + codim V₂ + codim V₃ ≤ 3 * s ∧
      ∀ a ∈ V₁, ∀ b ∈ V₂, ∀ c ∈ V₃, T a b c = 0 := by
  classical
  -- Pass to a kernel, which is an entire subspace on which the average rank is small.
  let excess (x : G) := (uniformOn (ker (T x))).ex fun y => (rank (T x) - s) + 2 * (rank (T.flip y) - s)
  have mean : 𝔼 x, (p : ℝ) ^ (-codim (ker (T x))) * excess x = (𝔼 x, 𝔼 y, if T x y = 0 then rank (T x) - s else 0) +
      2 * 𝔼 x, 𝔼 y, if T.flip y x = 0 then rank (T.flip y) - s else 0 := by
    simp only [excess, mean_subspace]
    simp only [mul_expect, ← expect_add_distrib]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by by_cases e : T x y = 0 <;> simp [e]
  have first := mean_rank_le T h
  have second := (expect_comm _ _ _).trans_le (mean_rank_le T.flip (h.trans (mean_pr_comm _).le))
  obtain ⟨x, -, typical⟩ := exists_le_of_expect_le univ_nonempty mean.le
  have small : excess x ≤ 0 :=
    le_of_mul_le_mul_left (typical.trans (by linarith)) (prime_rpow_pos (p := p) (-codim (ker (T x))))
  obtain ⟨V₁, Z₀, shrunk, sizes⟩ := exists_shrunk_subspace (T.flip ∘ₗ (ker (T x)).subtype)
  have annihilator : codim Z₀.dualCoannihilator = dim Z₀ := by
    simp [codim, dim, ← Subspace.finrank_add_finrank_dualCoannihilator_eq Z₀]
  refine ⟨V₁, ker (T x), Z₀.dualCoannihilator, ?_, fun a ha b hb c hc =>
    (Submodule.mem_dualCoannihilator c).1 hc _ (shrunk ⟨b, hb⟩ a ha)⟩
  rw [← ex_unif_eq_expect] at sizes
  change _ ≤ 2 * (uniformOn (ker (T x))).ex fun y => rank (T.flip y) at sizes
  simp only [excess, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at small
  linarith [codim_ker (T x)]

/-- The intersection of the three subspaces serves in all three arguments. -/
theorem exists_vanishing_subspace (T : TrilinearForm p G) {s : ℝ} (h : Large p s (𝔼 x, Pr[y, T x y = 0])) :
    ∃ V : Submodule (ZMod p) G, codim V ≤ 3 * s ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, T a b c = 0 := by
  obtain ⟨V₁, V₂, V₃, big, vanish⟩ := exists_vanishing_product T h
  exact ⟨V₁ ⊓ V₂ ⊓ V₃, by linarith [codim_inf_le (V₁ ⊓ V₂) V₃, codim_inf_le V₁ V₂],
    fun a ha b hb c hc => vanish a ha.1.1 b hb.1.2 c hc.2⟩

omit [Fintype G] in
/-- A vector differs from its projection to `V` by `codim V` terms. -/
theorem exists_expansion [Finite G] (V : Submodule (ZMod p) G) :
    ∃ (k : ℕ) (π : G →ₗ[ZMod p] G) (ℓ : Fin k → LinearForm p G) (e : Fin k → G),
      k = codim V ∧ (∀ a, π a ∈ V) ∧ ∀ a, a = π a + ∑ i, ℓ i a • e i := by
  let basis := finBasis (ZMod p) (G ⧸ V)
  choose e lift using fun i => V.mkQ_surjective (basis i)
  refine ⟨_, LinearMap.id - ∑ i, (basis.coord i ∘ₗ V.mkQ).smulRight (e i), fun i => basis.coord i ∘ₗ V.mkQ, e, ?_,
    fun a => ?_, fun a => by simp⟩
  · rw [codim, dim, ← V.finrank_quotient_add_finrank, Nat.cast_add, add_sub_cancel_right]
  · refine V.ker_mkQ.le (mem_ker.2 ?_)
    simpa [map_sum, lift, sub_eq_zero, -Submodule.mkQ_apply] using (basis.sum_repr (V.mkQ a)).symm

/-- **Proposition 9.1, the slice rank.** The form is a sum of at most `3 s` products, each of a linear form in one argument
and a bilinear form in the other two. -/
theorem slice_rank_le (T : TrilinearForm p G) {s : ℝ} (h : Large p s (𝔼 x, Pr[y, T x y = 0])) :
    ∃ (k₁ k₂ k₃ : ℕ) (ℓ₁ : Fin k₁ → LinearForm p G) (ℓ₂ : Fin k₂ → LinearForm p G) (ℓ₃ : Fin k₃ → LinearForm p G)
      (B₁ : Fin k₁ → BilinearForm p G) (B₂ : Fin k₂ → BilinearForm p G) (B₃ : Fin k₃ → BilinearForm p G),
      k₁ + k₂ + k₃ ≤ 3 * s ∧
        ∀ a b c, T a b c = ∑ i, ℓ₁ i a * B₁ i b c + ∑ i, ℓ₂ i b * B₂ i a c + ∑ i, ℓ₃ i c * B₃ i a b := by
  obtain ⟨V₁, V₂, V₃, big, vanish⟩ := exists_vanishing_product T h
  obtain ⟨k₁, π₁, ℓ₁, e₁, h₁, mem₁, split₁⟩ := exists_expansion V₁
  obtain ⟨k₂, π₂, ℓ₂, e₂, h₂, mem₂, split₂⟩ := exists_expansion V₂
  obtain ⟨k₃, π₃, ℓ₃, e₃, h₃, mem₃, split₃⟩ := exists_expansion V₃
  refine ⟨k₁, k₂, k₃, ℓ₁, ℓ₂, ℓ₃, fun i => T (e₁ i), fun i => T.flip (e₂ i) ∘ₗ π₁,
    fun i => linearOfAdd (fun a => (T (π₁ a)).flip (e₃ i) ∘ₗ π₂) fun _ _ => by ext; simp, by linarith, fun a b c => ?_⟩
  have first := congrArg (T · b c) (split₁ a)
  have second := congrArg (T (π₁ a) · c) (split₂ b)
  have third := congrArg (T (π₁ a) (π₂ b)) (split₃ c)
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    vanish _ (mem₁ a) _ (mem₂ b) _ (mem₃ c)] at first second third
  simp only [linearOfAdd_apply, comp_apply, flip_apply]
  linear_combination first + second + third

end GowersFour
