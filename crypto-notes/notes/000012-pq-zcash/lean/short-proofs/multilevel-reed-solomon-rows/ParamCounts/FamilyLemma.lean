import ParamCounts.ParametricInterpolation
import ParamCounts.PieceLifting
import ParamCounts.PieceCuts
/-! The family lemma from interpolation, lifting and cuts. -/
open Finset Polynomial
open scoped Classical
namespace SeedParamCount
variable {K τ D ι : Type} [Field K] [Fintype τ] [Fintype D]

lemma family_inf [Infinite K] {x : D → K} (hx : Function.Injective x) {W : D → MvPolynomial τ K}
    {d₃ N A ω d₁ d₂ κ' ρ : ℕ} (h3 : 1 ≤ d₃) (hW : ∀ u, (W u).totalDegree ≤ d₃) (hN : 1 ≤ N) (hNA : N ≤ A)
    (hκ : Fintype.card τ = κ' + (ρ + 1))
    (hs : Star (Fintype.card D) N A (Fintype.card τ) d₃ ω d₁ d₂) (Y : Finset K) (Ps : Finset ι)
    {a : ι → τ → K} {g : ι → K[X]} (ha : Set.InjOn a Ps) (hY : ∀ i ∈ Ps, ∀ t, a i t ∈ Y)
    (hg : ∀ i ∈ Ps, (g i).degree < N) (hA : ∀ i ∈ Ps, A ≤ #(agr x W (a i) (g i))) {M Γ : ℝ}
    (hM : ∀ i ∈ Ps, #{i' ∈ Ps | agr x W (a i) (g i) ⊆ agr x W (a i') (g i')} ≤ M)
    (hΓ : 2 * N * d₂ * Fintype.card D ≤ Γ * (A - N + 1)) (hΓ' : Fintype.card D * d₃ ≤ Γ) :
    #Ps ≤ (d₂ + 1) * d₁ * d₂ * (Γ ^ ρ * max (Γ * #Y ^ κ') M) := by
  obtain ⟨E, e1, e2, e3⟩ := interp hx h3 hW hN hs
  choose! ix i1 i2 i3 using fun i (h : i ∈ Ps) => e3 (a i) (g i) (hg i h) (hA i h)
  let μ : ι → ℕ := fun i => rootMultiplicity (g i) (spec (a i) (E (ix i)))
  have m1 : ∀ i ∈ Ps, 0 < μ i := fun i h => (rootMultiplicity_pos (i2 i h)).2 (i3 i h)
  have m2 : ∀ i ∈ Ps, μ i ≤ d₁ := fun i h => by
    have := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (spec (a i) (E (ix i))) (g i)) (i2 i h)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this
    exact this.trans (natDegree_map_le.trans (e1 _))
  have Γ0 : 0 ≤ Γ := le_trans (by positivity) hΓ'
  have c0 : 0 ≤ Γ ^ ρ * max (Γ * #Y ^ κ') M :=
    mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have split := card_eq_sum_card_fiberwise (s := Ps) (t := range (d₂ + 1) ×ˢ Icc 1 d₁)
    (f := fun i => (ix i, μ i)) fun i h => by
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, mem_Icc]
      exact ⟨Nat.lt_succ_of_le (i1 i h), m1 i h, m2 i h⟩
  rw [split, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (d₂ * (Γ ^ ρ * max (Γ * #Y ^ κ') M)) fun p _ => ?_).trans
    (le_of_eq (by simp; ring))
  generalize hQ : ({i ∈ Ps | (ix i, μ i) = p} : Finset ι) = Q
  have q : ∀ i ∈ Q, i ∈ Ps ∧ ix i = p.1 ∧ μ i = p.2 := fun i h => by
    rw [← hQ, mem_filter, Prod.ext_iff] at h
    exact h
  obtain rfl | hne := Q.eq_empty_or_nonempty
  · simpa using mul_nonneg (Nat.cast_nonneg d₂) c0
  obtain ⟨i₀, h₀⟩ := id hne
  have p1 : 0 < p.2 := (q i₀ h₀).2.2 ▸ m1 i₀ (q i₀ h₀).1
  have d2 : 0 < d₂ := (Nat.mul_pos ((m1 i₀ (q i₀ h₀).1).trans_le (m2 i₀ (q i₀ h₀).1)) h3).trans_le hs.1
  obtain ⟨y, E₀, F, f1, f2, f3, f4, f5⟩ := lift (x := x) h3 hW hN hs.1 (e1 p.1) (e2 p.1) Q hne
    (a := a) (g := g) (fun i h => hg i (q i h).1) p1 (fun i h => (q i h).2.1 ▸ i2 i (q i h).1)
    (fun i h => by rw [← (q i h).2.1, ← (q i h).2.2])
  refine piece hx h3 hW hN hNA hκ Y Q (ha.mono fun i h => (q i h).1) (fun i h => hY i (q i h).1)
    (fun i h => hg i (q i h).1) (fun i h => hA i (q i h).1) (fun i h => le_trans ?_ (hM i (q i h).1))
    (δ := 2 * N * d₂) (by exact_mod_cast hΓ) hΓ' hne (by positivity) d2 f1 f2 f3 f4 f5
  exact Nat.cast_le.2 (card_le_card (filter_subset_filter _ fun i h => (q i h).1))

theorem family {x : D → K} (hx : Function.Injective x) {W : D → MvPolynomial τ K}
    {d₃ N A ω d₁ d₂ κ' ρ : ℕ} (h3 : 1 ≤ d₃) (hW : ∀ u, (W u).totalDegree ≤ d₃) (hN : 1 ≤ N) (hNA : N ≤ A)
    (hκ : Fintype.card τ = κ' + (ρ + 1))
    (hs : Star (Fintype.card D) N A (Fintype.card τ) d₃ ω d₁ d₂) (Y : Finset K) (Ps : Finset ι)
    {a : ι → τ → K} {g : ι → K[X]} (ha : Set.InjOn a Ps) (hY : ∀ i ∈ Ps, ∀ t, a i t ∈ Y)
    (hg : ∀ i ∈ Ps, (g i).degree < N) (hA : ∀ i ∈ Ps, A ≤ #(agr x W (a i) (g i))) {M Γ : ℝ}
    (hM : ∀ i ∈ Ps, #{i' ∈ Ps | agr x W (a i) (g i) ⊆ agr x W (a i') (g i')} ≤ M)
    (hΓ : 2 * N * d₂ * Fintype.card D ≤ Γ * (A - N + 1)) (hΓ' : Fintype.card D * d₃ ≤ Γ) :
    #Ps ≤ (d₂ + 1) * d₁ * d₂ * (Γ ^ ρ * max (Γ * #Y ^ κ') M) := by
  let φ := algebraMap K (AlgebraicClosure K)
  have ag : ∀ i, agr (fun u => φ (x u)) (fun u => MvPolynomial.map φ (W u)) (fun t => φ (a i t))
      ((g i).map φ) = agr x W (a i) (g i) := fun i => by
    ext u
    have : MvPolynomial.eval (fun t => φ (a i t)) (MvPolynomial.map φ (W u)) =
        φ (MvPolynomial.eval (a i) (W u)) := (MvPolynomial.map_eval φ (a i) (W u)).symm
    simp only [agr, mem_filter, mem_univ, true_and, this, eval_map, eval₂_at_apply, φ.injective.eq_iff]
  have := family_inf (x := fun u => φ (x u)) (φ.injective.comp hx) h3
    (W := fun u => MvPolynomial.map φ (W u))
    (fun u => le_trans (sup_mono (MvPolynomial.support_map_subset _ _)) (hW u)) hN hNA hκ hs
    (Y.map ⟨φ, φ.injective⟩) Ps (a := fun i t => φ (a i t)) (g := fun i => (g i).map φ)
    (fun i h i' h' e => ha h h' (funext fun t => φ.injective (congrFun e t)))
    (fun i h t => mem_map_of_mem _ (hY i h t)) (fun i h => by rw [degree_map]; exact hg i h)
    (fun i h => by rw [ag]; exact hA i h) (M := M) (fun i h => by simp only [ag]; exact hM i h) hΓ hΓ'
  rwa [card_map] at this

end SeedParamCount
