import RandomShortening.Kernel.Remembers
import RandomShortening.Tower.Probes
import RandomShortening.Round.Tables
import RandomShortening.Round.Value

/-!
# The list does not shrink (Section 2.2 and Lemma 10.5)

If the rows are easy to predict after a run, then the run has few possible maps, since a map is determined by its values
at about `K` rows. The kernel remembers its rows, so they were about as easy to predict before the run.
-/

noncomputable section

namespace RandomShortening

open Finset Module Submodule

variable {F : Type} [Field F] {p : Params F} {K ω e : ℕ} {f h : ℝ}

variable (F K) in
/-- What the observer is told about a code: a crude list, and a finer predictor. -/
structure Advice where
  list : Finset (Fin K → F)
  predictor : Predictor F (Fin K → F)

/-- The advice is right about the code `ν`, with excess `e` and value `f`. -/
structure Fits (p : Params F) (e : ℕ) (f : ℝ) (ν : Law (Fin K → F)) (Y : Advice F K) : Prop where
  hasList : HasList p ν Y.list
  predicts : Predicts p e f ν Y.predictor

/-- The two tests whose means decide whether the advice fits. -/
def Advice.tests (p : Params F) (Y : Advice F K) : Set ((Fin K → F) → ℝ) := {missTest Y.list, Y.predictor.surprise p.D}

theorem Advice.tests_bounded (Y : Advice F K) : ∀ t ∈ Y.tests p, ∀ x, 0 ≤ t x ∧ t x ≤ p.D := by
  rintro t (rfl | rfl) x
  exacts [missTest_mem p _ x, ⟨Y.predictor.surprise_nonneg _ x, Y.predictor.surprise_le _ x⟩]

variable [Finite F]

/-- **There are few maps into a short list.** The maps after which a given predictor has value `h` number about
`2 ^ (h K)`, modulo the predictor's subspace. -/
theorem few_kernels {ν : Law (Fin K → F)} {Ω : Finset (Fin K → F)} (flat : Flat F p.β ν) (list : HasList p ν Ω)
    (large : p.D ^ 4 ≤ K) (Y : Advice F ω) (short : #Y.list ≤ 2 ^ p.D) :
    Few ((h + 4) * K) ((Y.predictor.Θ.comap ·) '' {ψ : Map F K ω |
      ν.pr (ψ · ∉ Y.list) ≤ (p.D : ℝ)⁻¹ ^ 2 ∧ (ν.map ψ).ex (Y.predictor.surprise p.D) ≤ h}) := by
  generalize hS : (fun ψ : Map F K ω => Y.predictor.Θ.comap ψ) '' _ = S
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  refine CanName.of_nonempty fun Φ₀ hΦ₀ => Few.of_card ?_
  -- Draw a kernel uniformly, with a map for it, and bound the entropy of this map.
  choose! ψ good kernel using fun Φ (hΦ : Φ ∈ S) => hS.ge hΦ
  have nonempty : S.Nonempty := ⟨Φ₀, hΦ₀⟩
  let μ := unifOn S nonempty
  have support {Φ} (hΦ : Φ ∈ μ.support) : Φ ∈ S := by rwa [support_unifOn] at hΦ
  have labels : (ν.ex fun v => (μ.map fun Φ => label Y.list Y.predictor.Θ (ψ Φ v)).entropy) ≤ h + 3 :=
    calc _ ≤ ν.ex fun v => (μ.ex fun Φ => Y.predictor.surprise p.D (ψ Φ v)) + 3 :=
          ν.ex_mono fun v => entropy_label_le_value (μ.map (ψ · v)) Y.predictor short
      _ ≤ h + 3 := by
          rw [Law.ex_add, Law.ex_const, Law.ex_comm, add_le_add_iff_right]
          exact μ.ex_le_const_support fun Φ hΦ => (good Φ (support hΦ)).2
  refine (Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 nonempty.card_pos)).1 ?_
  calc Real.logb 2 #S = μ.entropy := (Law.entropy_unifOn _ _).symm
    _ = (μ.map fun Φ => Y.predictor.Θ.mkQ ∘ₗ ψ Φ).entropy := .symm <| μ.entropy_map_of_injOn fun Φ hΦ Φ' hΦ' eq => by
        simpa only [LinearMap.ker_comp, ker_mkQ, kernel _ (support hΦ), kernel _ (support hΦ')] using
          congrArg LinearMap.ker eq
    _ ≤ _ := entropy_le_of_lists flat (by simpa) list.short short (list.misses_le 2 (p.pow_le_of_gap 3 le_rfl (c' := 4)
          (by simpa))) (μ.map ψ) (by simpa only [Law.mem_support_map, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂] using fun Φ hΦ => (good Φ (support hΦ)).1) Y.predictor.Θ
    _ ≤ (h + 4) * K := by
        rw [finrank_fin_fun, mul_comm]
        exact mul_le_mul_of_nonneg_right ((add_le_add labels le_rfl).trans (by linarith)) K.cast_nonneg

/-- What one run can lose, when a predictor of value `f` is known beforehand. -/
def Params.loss (p : Params F) (f : ℝ) : ℝ := 7 + 100 * (f + p.g) / p.ℓ ^ 6

/-- **The list does not shrink.** Suppose that advice of value `h` for the codes of `𝒢` is cheap compared with `K`. Then the
codes of dimension `K` that reach `𝒢` with noticeable probability have predictors of value hardly above `h`. -/
theorem ascent (hK : K ≤ 2 ^ p.κ) (he : 1 ≤ e) (hω : e * p.D ^ 4 ≤ ω) (long : ω * p.D ^ 4 ≤ K) (h_nonneg : 0 ≤ h)
    (h_le : h ≤ p.D) {𝒢 : Set (Law (Fin ω → F))} (below : CanName (2 * K) 𝒢 (Fits p e h)) (Y : Advice F K) :
    CanName (p.D ^ 13 * K)
      {ν | SmallBias F p.β ν ∧ Fits p e f ν Y ∧ p.chance ^ 3 ≤ runPr ν ω fun ψ => ν.map ψ ∈ 𝒢}
      (Predicts p ω (h + p.loss f)) := by
  have ω_large : p.D ^ 4 ≤ ω := p.pow_le_of_gap 4 he hω
  have K_large : p.D ^ 4 * p.D ^ 4 ≤ K := (Nat.mul_le_mul_right _ ω_large).trans long
  have K_pos : 1 ≤ K := he.trans ((p.le_of_gap hω).trans (p.le_of_gap long))
  have K_pos' : (1 : ℝ) ≤ K := by exact_mod_cast K_pos
  obtain ⟨lower, few, serve, used⟩ := below.exists_few
  have short (Y') (hY' : Y' ∈ lower) : #Y'.list ≤ 2 ^ p.D := (used Y' hY').elim fun _ h => h.2.hasList.short
  refine .of_nonempty fun _ ⟨_, fits, _⟩ => ?_
  -- Name a code `ν₀` that behaves like `ν` under every map into a lower list.
  let T := ⋃ Y' ∈ lower, ⋃ ψ ∈ {ψ | Joins Y.list Y'.list ψ}, (· ∘ ψ) '' Y'.tests p
  have few_tests : Few (p.D ^ 2 * K : ℕ) T := by
    refine (few.biUnion fun Y' hY' => (few_joins fits.hasList.short (short Y' hY')).biUnion fun ψ _ =>
      (Few.pair _ _).image _).mono ?_
    push_cast
    linarith [p.absorb 0 1 K, p.absorb 1 2 K]
  have bounded : ∀ t ∈ T, ∀ x, 0 ≤ t x ∧ t x ≤ p.D := by
    simp only [T, Set.mem_iUnion]
    rintro _ ⟨Y', -, ψ, -, t, ht, rfl⟩ x
    exact Y'.tests_bounded t ht _
  refine ((canName_alike (fun ν hν => hν.2.1.hasList) few_tests (Nat.mul_pos (Nat.pow_pos p.D_pos) K_pos) bounded 3
    (le_of_eq_of_le (by ring) (p.gap 2 K_large))).bind (σ' := 3 * p.D * K) fun ν₀ => ?_).mono
      (by push_cast; linarith [p.absorb 0 1 K, p.absorb 1 12 K, p.absorb 12 13 K])
  refine .of_nonempty fun _ ⟨_, ⟨bias₀, fits₀, _⟩, _⟩ => ?_
  -- The maps that make `ν₀` predictable are few, and they include those of `ν` into `𝒢`.
  obtain ⟨kernels, all, card⟩ := ((few.biUnion fun Y' hY' => few_kernels (h := h + 1) (bias₀.flat p.β_pos.le)
    fits₀.hasList (p.le_of_gap K_large) Y' (short Y' hY')).mono (σ' := (h + 7) * K) (by linarith)).subset
      (Set.sep_subset _ fun Φ => ω ≤ codim Φ + e) |>.exists_finset
  rw [Params.loss, ← add_assoc]
  refine (kernel_remembers p hK he hω long (by linarith) (by linarith [p.D_large_real]) Y.list Y.predictor kernels card
    fun Φ hΦ => (all.le hΦ).2).subset fun ν ⟨⟨bias, fits, reaches⟩, _, alike⟩ =>
      ⟨bias, fits.hasList, fits.predicts, reaches.trans (runPr_mono fun ψ onto hψ => ?_)⟩
  obtain ⟨Y', hY', fits'⟩ := serve _ hψ
  have joins := fits.hasList.joins fits'.hasList (bias.flat p.β_pos.le) (p.pow_le_of_gap 2 he hω) (p.le_of_gap long)
  have near (t) (ht : t ∈ Y'.tests p) : (ν₀.map ψ).ex t ≤ (ν.map ψ).ex t + (p.D : ℝ)⁻¹ ^ 3 :=
    sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (alike _ (Set.mem_biUnion hY' (Set.mem_biUnion joins ⟨t, ht, rfl⟩)))).2
  refine ⟨Y'.predictor.Θ.comap ψ, all.ge ⟨Set.mem_biUnion hY' ⟨ψ, ⟨?_, ?_⟩, rfl⟩, ?_⟩, LinearMap.ker_le_comap ψ⟩
  · have := near _ (.inl rfl)
    rw [ex_missTest, ex_missTest] at this
    exact this.trans (by linarith [fits'.hasList.misses_le 3 ω_large, p.absorb_inv 2 3, p.inv_pow_pos 3])
  · linarith [near _ (.inr rfl), fits'.predicts.value, p.absorb_inv 0 3]
  · have := finrank_add_codim Y'.predictor.Θ
    have := fits'.predicts.excess
    rw [codim_comap onto]
    rw [finrank_fin_fun] at *
    omega

end RandomShortening
