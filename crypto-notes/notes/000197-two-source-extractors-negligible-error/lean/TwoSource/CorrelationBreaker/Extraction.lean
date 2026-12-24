import TwoSource.CorrelationBreaker.Transcripts

/-!
# Extracting with the other party's seed

One party has a seed that looks uniform given the transcript, and the other has a source with entropy left. Then the
output of a strong extractor looks uniform even to the owner of the seed. When this is done in several evaluations at
once, an output looks uniform given every other output whose seed was no help in guessing its own.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α β γ σ τ τ' : Type} [Finite σ] [Nonempty σ] [Finite γ] [Nonempty γ] {μ : Law Ω} {Y : Ω → β}
  {T : Ω → τ} {k N r : ℕ} {ε δ η : ℝ}

/-! ## One evaluation -/

theorem mean_distance_le {Ext : α → σ → γ} (hExt : IsStrongExtractor Ext k ε) {ρ : Law α}
    (source : ρ.IsSource (fun x => x) k) : ((unif σ).ex fun s => statDist (ρ.map (Ext · s)) (unif γ)) ≤ ε := by
  have := Law.uniformGiven_iff.1 (hExt.uniformGiven source) fun s c => (unif γ).mass c < (ρ.map (Ext · s)).mass c
  rw [Law.ex_prod'] at this
  simpa only [statDist_eq_pr_sub_pr, Law.ex_testFunction, Law.ex_const, Law.pr_map] using this

/-- On any source at all, an extractor loses little more than the probability of the `2 ^ (k + 1)` likeliest values. -/
theorem exists_heavy_values {Ext : α → σ → γ} (hExt : IsStrongExtractor Ext k ε) (nonneg : 0 ≤ ε) (ρ : Law α) :
    ∃ H : Finset α, H.card ≤ 2 ^ (k + 1) ∧
      ((unif σ).ex fun s => statDist (ρ.map (Ext · s)) (unif γ)) ≤ ε + 2 * ρ.pr (· ∈ H) := by
  classical
  obtain ⟨H, heavy⟩ : ∃ H : Finset α, ∀ x, x ∈ H ↔ 2⁻¹ ^ (k + 1) < ρ.mass x :=
    ⟨ρ.support.filter fun x => 2⁻¹ ^ (k + 1) < ρ.mass x, fun x => Finset.mem_filter.trans <|
      and_iff_right_of_imp fun h => Law.mem_support_iff_pos.2 (lt_trans (by positivity) h)⟩
  refine ⟨H, ?_, ?_⟩
  · have total := (Finset.sum_le_sum fun x hx => ((heavy x).1 hx).le).trans (ρ.pr_mem H ▸ ρ.pr_le_one (· ∈ H))
    rw [Finset.sum_const, nsmul_eq_mul, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at total
    exact_mod_cast total
  by_cases small : ρ.pr (· ∈ H) ≤ 2⁻¹
  · have light : 2⁻¹ ≤ ρ.pr (· ∉ H) := by rw [Law.pr_not]; linarith
    have pos : 0 < ρ.pr (· ∉ H) := by linarith
    have source : (ρ.cond (· ∉ H)).IsSource (fun x => x) k := fun x => by
      rw [← Law.mass_def, Law.mass_cond pos]
      by_cases hx : x ∈ H
      · rw [ite_eq_right (not_not.2 hx)]
        positivity
      · rw [ite_eq_left hx, div_le_iff₀ pos]
        exact (not_lt.1 (mt (heavy x).2 hx)).trans (by rw [pow_succ]; gcongr)
    have near (s : σ) : statDist (ρ.map (Ext · s)) (unif γ) ≤
        ρ.pr (· ∈ H) + statDist ((ρ.cond (· ∉ H)).map (Ext · s)) (unif γ) := by
      simpa only [not_not] using (((close_cond ρ (· ∉ H)).map (Ext · s)).trans (close_statDist _ (unif γ))).statDist_le
    have mean := (unif σ).ex_mono near
    rw [Law.ex_add, Law.ex_const] at mean
    linarith [mean_distance_le hExt source, ρ.pr_nonneg (· ∈ H)]
  · exact ((unif σ).ex_le_const fun _ => statDist_le_one _ _).trans (by linarith)

/-- **Lemma A.2(c).** -/
theorem Transcript.extract {Ext : α → σ → γ} {V : Ω → α} {S : Ω → σ} (h : Transcript μ V Y T)
    (hExt : IsStrongExtractor Ext k ε) (nonneg : 0 ≤ ε) (source : Unguessable μ V T (k + 1) η)
    (known : Knows Y T S) (seed : μ.UniformGiven S T δ) :
    μ.UniformGiven (fun ω => Ext (V ω) (S ω)) (fun ω => (T ω, Y ω)) (δ + ε + 2 * η) := by
  -- The distance from uniform of the output with the seed `s`, when the transcript is `t`.
  let ψ (t : τ) (s : σ) : ℝ := statDist (((μ.cond (T · = t)).map V).map (Ext · s)) (unif γ)
  have uniformSeed : (μ.ex fun ω => (unif σ).ex (ψ (T ω))) ≤ ε + 2 * η := by
    choose H few le using fun t => exists_heavy_values hExt nonneg ((μ.cond (T · = t)).map V)
    have rare : (μ.ex fun ω => ((μ.cond (T · = T ω)).map V).pr (· ∈ H (T ω))) ≤ η := by
      classical
      have total := μ.ex_ex_cond T fun t ω => if V ω ∈ H t then 1 else 0
      simp only [← Law.pr_eq] at total
      exact total.trans_le (source H few)
    refine (μ.ex_mono fun ω => le (T ω)).trans ?_
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    linarith
  have actualSeed := (le_abs_self _).trans <|
    seed.abs_ex_sub_le ψ (fun _ _ => statDist_nonneg _ _) fun _ _ => statDist_le_one _ _
  refine Law.uniformGiven_iff.2 fun test => le_trans (b := μ.ex fun ω => ψ (T ω) (S ω)) ?_ (by linarith)
  obtain ⟨f, rfl⟩ := known.exists_eq μ.nonempty
  rw [h.resample fun t v y => testFunction (test (t, y)) (Ext v (f t y))]
  refine μ.ex_mono fun ω => ?_
  rw [Law.ex_testFunction, Law.ex_const]
  exact (le_abs_self _).trans
    (close_statDist (((μ.cond (T · = T ω)).map V).map (Ext · (f (T ω) (Y ω)))) (unif γ) (test (T ω, Y ω)))

/-! ## Several evaluations -/

/-- Of the strings `A ω j`, one for each evaluation, that of the evaluation `i` is `δ`-close to uniform given `T` and
those of the evaluations in `J`. -/
def Apart (μ : Law Ω) (A : Ω → ι → γ) (i : ι) (J : Finset ι) (T : Ω → τ) (δ : ℝ) : Prop :=
  μ.UniformGiven (A · i) (fun ω => (T ω, fun j : J => A ω j)) δ

variable {X : Ω → ι → α} {S : Ω → ι → σ} {i : ι} {J : Finset ι}

/-- What is given may be replaced by anything that can be computed from it. -/
theorem Apart.of_knows {A : Ω → ι → γ} {M : Ω → τ'} (h : Apart μ A i J (fun ω => (T ω, Y ω)) δ) (hM : Knows Y T M) :
    Apart μ A i J (fun ω => (T ω, M ω)) δ :=
  Law.UniformGiven.of_determined h fun ω _ ω' _ eq => by
    simp only [Prod.mk.injEq] at eq ⊢
    exact ⟨⟨eq.1.1, hM (Prod.ext eq.1.1 eq.1.2)⟩, eq.2⟩

/-- Let the evaluations in `J` reveal their seeds, and any `r` bits that each computes from its source and seed. Then
the seed of the evaluation `i` still looks uniform, and its source has lost only the entropy of those bits. -/
theorem Transcript.reveal_others (h : Transcript μ X Y T) (f : ι → α → σ → BitString r) (hN : J.card ≤ N)
    (source : Unguessable μ (X · i) T (k + N * r) η) (known : Knows Y T S) (seed : Apart μ S i J T δ) :
    let T' := fun ω => ((T ω, fun j : J => S ω j), fun j : J => f j (X ω j) (S ω j))
    Transcript μ X Y T' ∧ Unguessable μ (X · i) T' k η ∧ μ.UniformGiven (S · i) T' δ := by
  have seeds : Knows Y T fun ω (j : J) => S ω j := known.comp fun s (j : J) => s j
  have outputs : Knows X (fun ω => (T ω, fun j : J => S ω j)) fun ω (j : J) => f j (X ω j) (S ω j) :=
    .compute fun (t : τ × (J → σ)) (x : ι → α) (j : J) => f j (x j) (t.2 j)
  have h' := h.sendRight seeds
  exact ⟨h'.sendLeft outputs,
    (((h.component i).right seeds).unguessable source).reveal _ (by simpa using hN),
    ((h'.symm.left (known.later.comp (· i))).right outputs).uniformGiven seed⟩

/-- Seeds that are apart give outputs that are apart. -/
theorem Transcript.extract_apart {Ext : α → σ → BitString r} (h : Transcript μ X Y T)
    (hExt : IsStrongExtractor Ext k ε) (nonneg : 0 ≤ ε) (hN : J.card ≤ N)
    (source : Unguessable μ (X · i) T (k + 1 + N * r) ε) (known : Knows Y T S) (seed : Apart μ S i J T δ) :
    Apart μ (fun ω j => Ext (X ω j) (S ω j)) i J (fun ω => (T ω, Y ω)) (δ + 3 * ε) := by
  obtain ⟨h', source', seed'⟩ := h.reveal_others (fun _ => Ext) hN source known seed
  have := (h'.component i).extract hExt nonneg source' (known.comp (· i)).later.later seed'
  rw [show δ + 3 * ε = δ + ε + 2 * ε by ring]
  exact this.comp fun ((t, outputs), y) => ((t.1, y), outputs)

end TwoSource
