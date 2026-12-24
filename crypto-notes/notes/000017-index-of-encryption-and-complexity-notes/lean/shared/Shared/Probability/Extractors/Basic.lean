import Shared.Probability.Extractors.UniformGiven

/-!
# Sources and strong extractors

An event of probability `2⁻ᵃ` costs a source at most `a` bits of min-entropy. Almost every seed of a strong extractor
works for a given source. A strong extractor is also a sampler, as Zuckerman observed.
-/

noncomputable section

variable {Ω α σ β : Type*} [Finite σ] [Nonempty σ] [Finite β] [Nonempty β]

namespace Law

variable {μ : Law Ω} {X : Ω → α} {k a : ℕ}

/-- The random variable `X` has min-entropy at least `k`, for a whole number `k`. -/
def IsSource (μ : Law Ω) (X : Ω → α) (k : ℕ) : Prop := ∀ x, μ.pr (X · = x) ≤ 2⁻¹ ^ k

theorem isSource_iff : μ.IsSource X k ↔ (μ.map X).HasMinEntropy k := by
  simp only [IsSource, HasMinEntropy, mass_map, Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]

theorem isSource_id_iff : μ.IsSource (fun ω => ω) k ↔ μ.HasMinEntropy k := by rw [isSource_iff, map_id]

theorem IsSource.mono (h : μ.IsSource X k) (le : a ≤ k) : μ.IsSource X a :=
  fun x => (h x).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)

/-- A source rarely falls into a small set. -/
theorem IsSource.pr_mem_le (h : μ.IsSource X (k + a)) {B : Finset α} (hB : B.card ≤ 2 ^ k) :
    μ.pr (X · ∈ B) ≤ 2⁻¹ ^ a :=
  calc μ.pr (X · ∈ B) = μ.pr fun ω => ∃ x ∈ B, X ω = x := μ.pr_congr (by simp)
    _ ≤ B.card * 2⁻¹ ^ (k + a) := μ.pr_exists_mem_le_card_mul B fun x _ => h x
    _ ≤ 2 ^ k * 2⁻¹ ^ (k + a) := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)
    _ = 2⁻¹ ^ a := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

theorem IsSource.cond (h : μ.IsSource X (k + a)) {E : Ω → Prop} (hE : 2⁻¹ ^ a ≤ μ.pr E) :
    (μ.cond E).IsSource X k := fun x => by
  have pos : 0 < μ.pr E := lt_of_lt_of_le (by positivity) hE
  refine (pr_cond_le pos _).trans ((div_le_iff₀ pos).2 ((h x).trans ?_))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

end Law

namespace IsStrongExtractor

variable {Ext : α → σ → β} {ε δ : ℝ}

theorem mono {k k' : ℝ} (h : IsStrongExtractor Ext k ε) (hk : k ≤ k') (hε : ε ≤ δ) : IsStrongExtractor Ext k' δ :=
  fun X hX => (h X fun x => (hX x).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hk))).mono hε

variable {k : ℕ} {μ : Law Ω} {X : Ω → α}

/-- The guarantee of the extractor, for a source that is a random variable. -/
theorem uniformGiven (h : IsStrongExtractor Ext k ε) (hX : μ.IsSource X k) :
    (μ.prod (unif σ)).UniformGiven (fun w => Ext (X w.1) w.2) (fun w => w.2) ε :=
  Law.uniformGiven_iff.2 fun T => by
    simpa only [Law.ex_prod, Law.ex_map] using Law.uniformGiven_iff.1 (h _ (Law.isSource_iff.1 hX)) T

/-- Almost every seed gives an almost uniform output. -/
theorem pr_seed_fails_le (h : IsStrongExtractor Ext k ε) (hX : μ.IsSource X k) (hδ : 0 < δ) :
    ((unif σ).pr fun s => ¬μ.UniformGiven (fun ω => Ext (X ω) s) (fun _ => ()) δ) ≤ ε / δ :=
  Law.UniformGiven.pr_not_le (A := fun ω s => Ext (X ω) s) (Z := fun _ _ => ())
    ((h.uniformGiven hX).comp fun s => (s, ())) hδ

/-- An extractor is a sampler: for all but `2 ^ k` inputs, the fraction of the outputs that lie in a given set is at
most `ε` above the density of that set. -/
theorem sampler [Finite α] (h : IsStrongExtractor Ext k ε) (P : β → Prop) :
    ∃ B : Finset α, B.card < 2 ^ k ∧ ∀ x ∉ B, ((unif σ).pr fun s => P (Ext x s)) ≤ (unif β).pr P + ε := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨B, hB⟩ : ∃ B : Finset α, ∀ x, x ∈ B ↔ (unif β).pr P + ε < (unif σ).pr fun s => P (Ext x s) :=
    ⟨Finset.univ.filter fun x => (unif β).pr P + ε < (unif σ).pr fun s => P (Ext x s), by simp⟩
  refine ⟨B, not_le.1 fun large => ?_, fun x hx => not_lt.1 (mt (hB x).2 hx)⟩
  have ne : B.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by positivity) large)
  have source : (unifOn B ne).IsSource (fun x => x) k := fun x => by
    rw [← Law.mass_def, mass_unifOn, inv_pow, one_div]
    split_ifs
    exacts [inv_anti₀ (by positivity) (by exact_mod_cast large), by positivity]
  have small := Law.uniformGiven_iff.1 (h.uniformGiven source) fun _ => P
  rw [Law.ex_testFunction, Law.ex_const, Law.pr_prod] at small
  obtain ⟨x, hx, le⟩ := (unifOn B ne).exists_mem_le_ex fun x => (unif σ).pr fun s => P (Ext x s)
  have := (hB x).1 (support_unifOn B ne ▸ hx)
  linarith

end IsStrongExtractor
