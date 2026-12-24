import SearchToDecision.Uniformity.Agreement

/-!
# A few frequencies tell nearly all pairs of columns apart

If the codeword or the vector of a frequency has high weight, then a constant fraction of the triples do not agree at it.
Suppose that nearly all triples agree at about the same share of the frequencies. That share must then be bounded away from 1,
so at a constant number of random frequencies few triples agree every time. This is the paragraph "Separating frequencies" in
the proof of Lemma 11.2, with a random choice in place of the greedy one.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)
open Cancellation (Step)

/-- If most tests `b` reject a fraction `c` of the items, and most items pass about the same share of the tests, then `r` of
these tests together reject nearly all the items. -/
theorem exists_rejecting_tests {β τ : Type} [Finite τ] [Nonempty τ] (μ : Law β) (Passes : β → τ → Prop) (Usable : β → Prop)
    {c ε z : ℝ} (ε_nonneg : 0 ≤ ε) (ε_le : 10 * ε ≤ c) (c_lt : c < 1) (rejects : ∀ b, Usable b → ℙ[x, Passes b x] ≤ 1 - c)
    (most_tests : (μ.pr fun b => ¬Usable b) ≤ ε) (most_items : ℙ[x, ε < |μ.pr (Passes · x) - z|] ≤ ε) (r : ℕ) :
    ∃ b : Fin r → β, (∀ t, Usable (b t)) ∧ ℙ[x, ∀ t, Passes (b t) x] ≤ (1 - c / 2) ^ r + ε := by
  classical
  have mean : 𝔼 x, μ.pr (Passes · x) ≤ 1 - c + μ.pr fun b => ¬Usable b :=
    (Law.ex_comm ..).trans_le <| μ.ex_le_add_pr (φ := fun b => ℙ[x, Passes b x]) (bad := fun b => ¬Usable b) (by linarith)
      (fun _ => Law.pr_le_one _ _) fun b usable => rejects b (not_not.1 usable)
  -- An unusable test is counted as passed.
  have typical (x₀) (near : ¬ε < |μ.pr (Passes · x₀) - z|) : (μ.pr fun b => Passes b x₀ ∨ ¬Usable b) ≤ 1 - c / 2 := by
    have compare := (unif τ).ex_le_add_pr (φ := fun x => μ.pr (Passes · x₀) - μ.pr (Passes · x)) (c := 2 * ε)
      (bad := fun x => ε < |μ.pr (Passes · x) - z|) (by linarith)
      (fun x => (sub_le_self _ (μ.pr_nonneg _)).trans (μ.pr_le_one _))
      fun x near' => by linarith only [(abs_le.1 (not_lt.1 near)).2, (abs_le.1 (not_lt.1 near')).1]
    rw [Law.ex_sub, Law.ex_const] at compare
    linarith only [compare, mean, most_tests, most_items, ε_le, μ.pr_or_le (Passes · x₀) fun b => ¬Usable b]
  obtain ⟨b₀, -, usable⟩ := μ.exists_not_of_pr_lt_one (most_tests.trans_lt (by linarith))
  obtain ⟨b, average⟩ := (μ.iid (Fin r)).exists_le_ex fun b => ℙ[x, ∀ t, Passes (b t) x ∨ ¬Usable (b t)]
  refine ⟨fun t => if Usable (b t) then b t else b₀, fun t => ?_, le_trans (Law.pr_mono _ fun x all t => ?_) (average.trans ?_)⟩
  · by_cases h : Usable (b t) <;> simp [h, not_not.1 usable]
  · exact or_iff_not_imp_right.2 fun h => by simpa [not_not.1 h] using all t
  calc ((μ.iid (Fin r)).ex fun b => ℙ[x, ∀ t, Passes (b t) x ∨ ¬Usable (b t)])
      = 𝔼 x, (μ.iid (Fin r)).pr fun b => ∀ t, Passes (b t) x ∨ ¬Usable (b t) := Law.ex_comm ..
    _ ≤ (1 - c / 2) ^ r + ℙ[x, ε < |μ.pr (Passes · x) - z|] :=
        Law.ex_le_add_pr _ (pow_nonneg (by linarith) r) (fun _ => Law.pr_le_one _ _) fun x near => by
          rw [μ.pr_iid_forall fun b => Passes b x ∨ ¬Usable b, Fintype.card_fin]
          exact pow_le_pow_left₀ (μ.pr_nonneg _) (typical x near) r
    _ ≤ _ := add_le_add le_rfl most_items

variable {F ρ ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ρ] [Fintype ι] [Nonempty ι] {g : ℕ} {Y : Matrix ρ ι F}

/-- A column with a nonzero label agrees with each other column for at most one scalar. -/
theorem pr_agree_le (hq : 3 ≤ card F) (pos : 0 < g) {b : Step F ρ ι} (high : ¬LowWeight g (b.1 ᵥ* Y) ∨ ¬LowWeight g b.2) :
    ℙ[x, Agree Y b x] ≤ 1 - 1 / g / 2 := by
  have support {v : ι → F} (high : ¬LowWeight g v) : 1 / g ≤ ℙ[i, v i ≠ 0] := by
    rw [pr_unif, div_le_div_iff₀ (Nat.cast_pos.2 pos) (Nat.cast_pos.2 Fintype.card_pos), one_mul, mul_comm]
    exact_mod_cast (not_le.1 high).le
  have often : 1 / g ≤ ℙ[i, columnLabel Y b i ≠ 0] := high.elim
    (fun high => (support high).trans (Law.pr_mono _ fun i => mt (congrArg Prod.fst)))
    fun high => (support high).trans (Law.pr_mono _ fun i => mt (congrArg Prod.snd))
  have one_scalar (x : ι × ι) : ℙ[c, Agree Y b (x, c)] ≤ if columnLabel Y b x.1 ≠ 0 then 1 / 2 else 1 := by
    classical
    split_ifs with nonzero
    swap
    · exact Law.pr_le_one _ _
    have unique : (Finset.univ.filter fun c => Agree Y b (x, c)).card ≤ 1 := Finset.card_le_one.2 fun c hc c' hc' => by
      have same := Prod.ext_iff.1 ((Finset.mem_filter.1 hc).2.symm.trans (Finset.mem_filter.1 hc').2)
      rcases not_and_or.1 (mt Prod.ext_iff.2 nonzero) with first | second
      exacts [Units.ext (mul_right_cancel₀ first same.1), inv_injective (Units.ext (mul_right_cancel₀ second same.2))]
    rw [pr_unif]
    refine div_le_div₀ zero_le_one (by exact_mod_cast unique) two_pos ?_
    exact_mod_cast show 2 ≤ card Fˣ by rw [Fintype.card_units]; omega
  refine ((pr_unif_prod _).trans_le (Law.ex_mono _ one_scalar)).trans ?_
  rw [Law.ex_ite, pr_unif_fst fun i => columnLabel Y b i ≠ 0]
  linarith only [often]

variable [DecidableEq ρ] [DecidableEq ι]

/-- The frequencies `b t` have weight at least `κ`, and at most a fraction `δ` of the triples agree at all of them. -/
def SeparatingFrequencies {r : ℕ} (f : Step F ρ ι → ℝ) (κ δ : ℝ) (Y : Matrix ρ ι F) (b : Fin r → Step F ρ ι) : Prop :=
  (∀ t, b t ≠ 0 ∧ κ ≤ fourierWeight f (b t)) ∧ ℙ[x, ∀ t, Agree Y (b t) x] ≤ δ

/-- The weight of the frequencies `(0, w)` with `w ≠ 0` of low weight, which label too few columns to be of use. -/
def lowPart (g : ℕ) (f : Step F ρ ι → ℝ) : ℝ := weightWhere f fun b => b.1 = 0 ∧ b.2 ≠ 0 ∧ LowWeight g b.2

omit [DecidableEq F] [Nonempty ι] in
/-- The distribution of a nonzero frequency that is drawn in proportion to its weight. -/
theorem exists_frequency_law {f : Step F ρ ι → ℝ} (pos : 0 < Var f) :
    ∃ μ : Law (Step F ρ ι), ∀ P, μ.pr P = (weightWhere f fun b => P b ∧ b ≠ 0) / Var f := by
  classical
  refine ⟨.ofMass (fun b => (if b ≠ 0 then fourierWeight f b else 0) / Var f)
    (fun b => div_nonneg (by split_ifs; exacts [fourierWeight_nonneg f b, le_rfl]) pos.le)
    (by rw [← Finset.sum_div, ← weightWhere_eq, ← variance_eq_weightWhere, div_self pos.ne']), fun P => ?_⟩
  rw [Law.pr_eq, Law.ex_ofMass, weightWhere_eq, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by by_cases h : P b <;> by_cases zero : b = 0 <;> simp_all

/-- At a typical code, `r` heavy frequencies separate nearly all triples. -/
theorem exists_separatingFrequencies (hq : 3 ≤ card F) (g_pos : 0 < g) {f : Step F ρ ι → ℝ} {κ ε z : ℝ} (κ_pos : 0 < κ)
    (ε_pos : 0 < ε) (ε_le : 10 * ε ≤ 1 / g / 2) (total : ∑ b, ‖fourier f b‖ ≤ 1) (large : 2 * κ ≤ ε * Var f)
    (low : lowPart g f ≤ κ) (no_light_word : ¬∃ u ≠ 0, LowWeight g (u ᵥ* Y))
    (even : ℙ[x, κ < |(weightWhere f fun b => Agree Y b x ∧ b ≠ 0) / 2 - z|] ≤ ε) (r : ℕ) :
    ∃ b : Fin r → Step F ρ ι, SeparatingFrequencies f (κ ^ 2) ((1 - 1 / g / 2 / 2) ^ r + ε) Y b := by
  classical
  have pos : 0 < Var f := pos_of_mul_pos_right (a := ε) (by linarith) ε_pos.le
  obtain ⟨μ, hμ⟩ := exists_frequency_law pos
  have light : (weightWhere f fun b => ¬κ ^ 2 ≤ fourierWeight f b) ≤ κ := by
    refine le_trans ?_ (mul_le_of_le_one_right κ_pos.le total)
    rw [weightWhere_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with heavy
    · positivity
    · have small : ‖fourier f b‖ ≤ κ := le_of_sq_le_sq (not_le.1 heavy).le κ_pos.le
      rw [fourierWeight, sq]
      gcongr
  -- A frequency is usable if it is heavy, and is not `(0, w)` with `w` of low weight.
  have g_le : 1 / (g : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.2 g_pos) g.cast_nonneg
  refine (exists_rejecting_tests μ (Agree Y) (fun b => κ ^ 2 ≤ fourierWeight f b ∧ ¬(b.1 = 0 ∧ LowWeight g b.2))
    (z := 2 * z / Var f) ε_pos.le ε_le (by linarith) (fun b usable => pr_agree_le hq g_pos ?_) ?_ ?_ r).imp
      fun b h => ⟨fun t => ⟨fun zero => (h.1 t).2 (by simp [zero, LowWeight]), (h.1 t).1⟩, h.2⟩
  · exact (not_and_or.1 usable.2).imp_left fun nonzero low => no_light_word ⟨b.1, nonzero, low⟩
  · rw [hμ, div_le_iff₀ pos, weightWhere_split f _ fun b => κ ^ 2 ≤ fourierWeight f b]
    refine (add_le_add (le_trans (weightWhere_mono f fun b h => ?_) low)
      (le_trans (weightWhere_mono f fun b h => h.2) light)).trans (by linarith only [large])
    have useless := not_not.1 (not_and.1 h.1.1 h.2)
    exact ⟨useless.1, fun zero => h.1.2 (Prod.ext useless.1 zero), useless.2⟩
  · refine le_trans (Law.pr_mono _ fun x far => ?_) even
    rw [hμ, ← sub_div, abs_div, abs_of_pos pos, lt_div_iff₀ pos] at far
    rw [div_sub' two_ne_zero, abs_div, abs_two]
    linarith only [far, large]

end SearchToDecision
