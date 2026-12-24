import ProjectedQuotients.GeneralSampleNames
/-! `long_sample` (one long sample) from `general_sample_names`, and a choice of `ω`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex Pr_mono Pr_false Pr_or_le Pr_count Pr_nonneg IsGenerator)

variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n s As r c : ℕ} {x : ι → B} {U : ι → W → B}

lemma Names.mono {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
    [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
    {r₀ c' : ℕ} {O : Finset W} {a b a' b' : ℝ} (h : Names d x U ψ s As r r₀ c' O a b) (ha : a ≤ a')
    (hb : b ≤ b') : Names d x U ψ s As r r₀ c' O a' b' :=
  ((Pr_mono fun o => mt fun h v => (h v).imp fun φs h =>
    ⟨h.1, fun R' _ _ _ _ _ g ψ' v' => (h.2 R' g ψ' v').trans hb⟩).trans h).trans ha

lemma omega_spec {Q : ℕ} (hQ : 0 < Q) (hc : c ≠ 0) {cap : ℝ} (h : 0 < cap) :
    cap * (omega Q n s c cap * Q ^ s) ^ c = w0 Q n s := by
  have h0 : 0 < w0 Q n s := Real.exp_pos _
  rw [omega, div_mul_cancel₀ _ (by positivity), one_div, Real.rpow_inv_natCast_pow (by positivity) hc]
  field_simp

lemma omega_nonneg {Q : ℕ} {cap : ℝ} (h : 0 < cap) : 0 ≤ omega Q n s c cap := by
  have h0 : 0 < w0 Q n s := Real.exp_pos _
  unfold omega; positivity

omit [Fintype B] in
lemma gen_root {ξ : K} (h : IsGenerator B ξ) {G : B[X]} (hG : G ≠ 0) (e : aeval ξ G = 0) :
    finrank B K ≤ G.natDegree := by
  have : Module.Finite B K := Module.Finite.of_finite
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 h]
  exact natDegree_le_of_dvd (minpoly.dvd B ξ e) hG

omit [Fintype B] in
lemma gap_field {ξ : K} (h : IsGenerator B ξ) : Gap B (AEval B K ξ) (finrank B K) :=
  gap_iff.2 fun G hG hd v hv => by
    have : aeval ξ G * (AEval.of B K ξ).symm v = 0 := congrArg (AEval.of B K ξ).symm hv
    exact (AEval.of B K ξ).symm.map_eq_zero_iff.1
      ((mul_eq_zero.1 this).resolve_left fun e => absurd (gen_root h hG e) (by omega))

omit [Fintype B] [Fintype K] in
lemma sum_field (ξ : K) (ψ : W → K) (b : W → B[X]) :
    ∑ i, b i • AEval.of B K ξ (ψ i) = AEval.of B K ξ (∑ i, aeval ξ (b i) * ψ i) := by
  rw [map_sum]; rfl

lemma col_long {Ψ : Type} [Fintype Ψ] {𝒜 : Finset K} {ψ : Ψ → W → K} {δ p : ℝ} (h0 : 0 ≤ δ) (p0 : 0 ≤ p)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) {db : ℕ}
    (hp : ∀ f : B[X], f ≠ 0 → f.natDegree ≤ db → Pr (fun ξ : 𝒜 => aeval ξ.1 f = 0) ≤ p) :
    Col B (R := fun o : 𝒜 × Ψ => AEval B K o.1.1) (fun o i => AEval.of B K _ (ψ o.2 i)) db 0 (p + δ) := by
  refine ⟨by positivity, fun b hb hd => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
  have e : Ex (fun o : 𝒜 × Ψ => (0 : ℝ) ^ ord B (∑ i, b i • AEval.of B K o.1.1 (ψ o.2 i))) =
      Pr (fun o : 𝒜 × Ψ => ∑ i, aeval o.1.1 (b i) * ψ o.2 i = 0) := by
    rw [PolyMultLevels.Pr_eq_sum, Ex]
    refine congrArg (· / _) (sum_congr rfl fun o _ => ?_)
    rw [zero_pow_eq, sum_field]
    exact if_congr (ord_eq_zero.trans (LinearEquiv.map_eq_zero_iff _)) rfl rfl
  have h2 := PolyMultLevels.Pr_prod_le (E := fun o : 𝒜 × Ψ => ∑ i, aeval o.1.1 (b i) * ψ o.2 i = 0)
    (Bad := fun ξ : 𝒜 => aeval ξ.1 (b i) = 0) zero_le_one h0 (fun _ _ => PolyMultLevels.Pr_le_one _)
    fun ξ h => hδ (fun i => aeval ξ.1 (b i)) (Function.ne_iff.2 ⟨i, h⟩)
  rw [mul_one] at h2
  exact e.trans_le (h2.trans (add_le_add (hp _ hi (hd i)) le_rfl))

omit [Fintype B] in
lemma Pr_root (𝒜 : Finset K) {f : B[X]} (hf : f ≠ 0) {db : ℕ} (hd : f.natDegree ≤ db) :
    Pr (fun ξ : 𝒜 => aeval ξ.1 f = 0) ≤ db / #𝒜 := by
  rw [← Fintype.card_coe 𝒜]
  refine PolyMultLevels.Pr_le_of_card ((card_le_card_of_injOn (t := (f.aroots K).toFinset) Subtype.val (fun ξ h => ?_)
    Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans hd))))
  simpa [hf] using h

/-- **One long sample**, also with masks and repeated abscissas -/
theorem long_sample {Ψ : Type} [Fintype Ψ] {𝒜 : Finset K} {ψ : Ψ → W → K} {δ ε' ε'' : ℝ} {r₀ c' : ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (he : max r 1 < finrank B K)
    (h𝒜 : ∀ ξ ∈ 𝒜, IsGenerator B ξ) (h0 : 0 ≤ δ)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) (h1 : 0 < ε') (h2 : 0 < ε'') :
    Names (R := fun o : 𝒜 × Ψ => AEval B K o.1.1) d x U (fun o i => AEval.of B K _ (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #𝒜 δ) (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  have hQ := Q_gt (B := B)
  have hg : ∀ o : 𝒜 × Ψ, Gap B (AEval B K o.1.1) (finrank B K) := fun o => gap_field (h𝒜 _ o.1.2)
  refine (general_sample_names (cap := ε') (ω := 0) (col := fun _ => (d + 2 * r : ℕ) / #𝒜 + δ) (j := fun ν => ν + 2)
    (sp := fun ν => sp1 (Fintype.card B) ν (0 + δ)) O hn hA (by omega) hc' hg h1 h2 le_rfl le_rfl zero_le_one
    (.inl (by omega)) (fun t ht t' ht' => col_long h0 (by positivity) hδ fun f hf hd => Pr_root 𝒜 hf ?_)
    fun ν hν => ⟨le_rfl, (mem_filter.1 hν).2, sp_one (fun o => (hg o).mono (by omega))
      (col_long h0 le_rfl hδ fun f hf hd => (Pr_false fun ξ e => ?_).le) ν⟩).mono (le_of_eq ?_) le_rfl
  · have := (mem_filter.1 ht).2
    have := (mem_filter.1 ht').2
    omega
  · have := gen_root (h𝒜 _ ξ.2) hf e
    have := mem_range.1 (mem_filter.1 hν).1
    omega
  · unfold epsLongG epsLong
    congr 1
    · rw [sq (∑ t ∈ _, _), sum_mul_sum]
      simp only [sum_div, sum_mul]
    · rw [mul_sum]
      refine sum_congr rfl fun ν hν => ?_
      have := (mem_filter.1 hν).2
      simp only [sp1]
      rw [bb, ← Nat.choose_symm (by omega : d ≤ As - (ν + 2)), show As - (ν + 2) - d = As - d - (ν + 2) by omega,
        Nat.sub_sub]
      ring

omit [Fintype B] in
lemma delta_unif (b : W → K) (hb : b ≠ 0) : Pr (fun ψ : W → K => ∑ i, b i * ψ i = 0) ≤ 1 / Fintype.card K := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
  rw [← PolyMultLevels.Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm)]
  refine PolyMultLevels.Pr_prod_le' (by positivity) fun a => (PolyMultLevels.Pr_le_of_card (n := 1) (card_le_one.2 fun y hy z hz => ?_)).trans
    (by simp)
  simp only [mem_filter, mem_univ, true_and, ← add_sum_erase _ _ (mem_univ i)] at hy hz
  have : ∀ t : K, ∑ l ∈ univ.erase i, b l * ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm) (a, t) l =
      ∑ l ∈ univ.erase i, b l * ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i K).symm) (a, 0) l :=
    fun t => sum_congr rfl fun l hl => by simp [(mem_erase.1 hl).1]
  rw [this] at hy hz
  have e := add_right_cancel (hy.trans hz.symm)
  simpa [show b i ≠ 0 from hi] using e

omit [Fintype B] in
lemma delta_pow {w : ℕ} (b : Fin w → K) (hb : b ≠ 0) :
    Pr (fun α : K => ∑ i, b i * α ^ (i : ℕ) = 0) ≤ (w - 1 : ℕ) / Fintype.card K := by
  have := SampledLists.Pr_pow hb
  simp only [mul_comm (b _)]
  rw [Pr_cast]
  exact (Rat.cast_le.2 this).trans_eq (by simp)
end ProjQuotientTest
