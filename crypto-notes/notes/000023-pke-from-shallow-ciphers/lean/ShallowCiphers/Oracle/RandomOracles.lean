import ShallowCiphers.Oracle.Join

/-! # From small probabilities to one oracle

Every event that matters depends on finitely many answers of the random oracle, and these form a uniform table. By the
Borel-Cantelli lemma, one oracle avoids the bad events at all large lengths. -/

noncomputable section
namespace ShallowCiphers.Oracle
open Complexity Cryptography Filter MeasureTheory

/-- The answers of a random oracle are independent uniform bits. -/
abbrev randomAnswers : Measure ((Σ l, Str l) → F2) := .infinitePi fun _ => (PMF.uniformOfFintype F2).toMeasure

/-- A random oracle is bad with probability at most ε. -/
def Rare (bad : Oracle → Prop) (ε : ℝ) : Prop := randomAnswers.real {ω | bad ⟨fun l z => ω ⟨l, z⟩⟩} ≤ ε

variable {bad bad' : Oracle → Prop} {ε ε' : ℝ}

theorem Rare.mono (h : Rare bad ε) (implies : ∀ R, bad' R → bad R) (le : ε ≤ ε') : Rare bad' ε' :=
  (measureReal_mono fun _ => implies _).trans (le_trans h le)

theorem Rare.or (h : Rare bad ε) (h' : Rare bad' ε') : Rare (fun R => bad R ∨ bad' R) (ε + ε') :=
  (measureReal_union_le ..).trans (add_le_add h h')

/-- The answers to finitely many different queries are uniform. -/
theorem Rare.of_queries {I : Type} [Fintype I] {query : I → Σ l, Str l} (different : query.Injective)
    {E : (I → F2) → Prop} (small : (unif (I → F2)).pr E ≤ ε) : Rare (fun R => E fun i => R.ask _ (query i).2) ε := by
  classical
  have answers := map_measureReal_apply (μ := randomAnswers) (f := fun ω i => ω (query i)) (by fun_prop)
    (Finset.univ.filter E).measurableSet
  rw [Measure.map_infinitePi_infinitePi_of_inj different, ← sum_measureReal_singleton, Finset.coe_filter_univ] at answers
  refine answers.ge.trans (le_of_eq_of_le ?_ small)
  simp [pr_unif, Measure.real, div_eq_mul_inv]

theorem Rare.of_below {L : ℕ} {E : (Short L → F2) → Prop} (small : (unif (Short L → F2)).pr E ≤ ε) :
    Rare (fun R => E (R.below L)) ε :=
  .of_queries (query := Sigma.map Fin.val fun _ => id) (Fin.val_injective.sigma_map fun _ => Function.injective_id) small

theorem Rare.of_length {l : ℕ} {E : Table l → Prop} (small : (unif (Table l)).pr E ≤ ε) : Rare (fun R => E (R.ask l)) ε :=
  .of_queries (query := Sigma.mk l) sigma_mk_injective small

/-- **Borel-Cantelli.** If the n-th event has probability O(2^-n), then some oracle avoids all but finitely many. -/
theorem borel_cantelli {bad : ℕ → Oracle → Prop} {c : ℝ} (rare : ∀ᶠ n in atTop, Rare (bad n) (c / 2 ^ n)) :
    ∃ R, ∀ᶠ n in atTop, ¬bad n R := by
  let event (n : ℕ) := {ω : (Σ l, Str l) → F2 | bad n ⟨fun l z => ω ⟨l, z⟩⟩}
  have summable : Summable fun n => randomAnswers.real (event n) :=
    (summable_geometric_two.mul_left c).of_norm_bounded_eventually_nat <| rare.mono fun n rare => by
      rwa [Real.norm_of_nonneg measureReal_nonneg, one_div_pow, mul_one_div]
  obtain ⟨_, avoids⟩ := (ae_eventually_notMem (μ := randomAnswers) (s := event)
    (by simpa using summable.tsum_ofReal_ne_top)).exists
  exact ⟨_, avoids⟩

end ShallowCiphers.Oracle
