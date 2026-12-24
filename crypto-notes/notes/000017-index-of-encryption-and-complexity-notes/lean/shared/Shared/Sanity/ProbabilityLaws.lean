import Shared.Probability.Birthday
import Shared.Probability.Coupling
import Shared.Probability.Independence
import Shared.Probability.LeftoverHash
import Shared.Probability.Fourier.Degree
import Shared.Probability.Measure.Comparison
import Shared.Probability.Measure.Distance
import Shared.Probability.Measure.PMF

/-!
# Laws, statistical distance and independence

Tests of `Law`, `Law.cond`, the standard laws, `statDist`, couplings, the notions of independence, universal hashing and
`Law.toMeasure`. Textbook examples take their textbook values and the obvious non-examples fail. Finite support, real
probabilities, conditioning on an impossible event and coins with a bias outside `[0, 1]` are stated exactly.
-/

noncomputable section

namespace Shared.Sanity.ProbabilityLaws

open MeasureTheory Real

variable {α β ι : Type*}

/-! ## Laws -/

/-- A type carries a law exactly when it has an element. -/
theorem nonempty_law_iff : Nonempty (Law α) ↔ Nonempty α :=
  ⟨fun ⟨μ⟩ => μ.nonempty, fun ⟨a⟩ => ⟨Law.pure a⟩⟩

/-- On an infinite type every law misses some outcome. So the geometric distribution is not a `Law`. -/
theorem exists_mass_eq_zero [Infinite α] (μ : Law α) : ∃ a, μ.mass a = 0 :=
  (Infinite.exists_notMem_finset μ.support).imp fun _ => Law.mass_eq_zero

/-- Every `PMF` is within any positive statistical distance of a law. -/
theorem exists_law_close_to_pmf (p : PMF α) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Law α, ∀ t : Set α, |(p.toOuterMeasure t).toReal - μ.pr (· ∈ t)| ≤ ε := by
  classical
  obtain ⟨a₀, -⟩ := p.support_nonempty
  have tail := ENNReal.tendsto_tsum_compl_atTop_zero (f := p) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  obtain ⟨s, hs⟩ := (tail.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have small : p.toOuterMeasure (↑s)ᶜ ≤ ENNReal.ofReal ε := by
    rw [PMF.toOuterMeasure_apply, ← tsum_subtype]
    exact hs
  let f (a : α) : α := if a ∈ s then a else a₀
  obtain ⟨μ, hμ⟩ := Law.exists_toPMF_eq (p.map f) <| by
    rw [PMF.support_map]
    refine (insert a₀ s).finite_toSet.subset ?_
    rintro _ ⟨a, -, rfl⟩
    by_cases h : a ∈ s <;> simp [f, h]
  have finite (t : Set α) : p.toOuterMeasure t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply, ← p.tsum_coe]
      exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a
  have bound (t u : Set α) (h : t ⊆ u ∪ (↑s)ᶜ) : (p.toOuterMeasure t).toReal ≤ (p.toOuterMeasure u).toReal + ε := by
    rw [← ENNReal.toReal_ofReal hε.le, ← ENNReal.toReal_add (finite u) ENNReal.ofReal_ne_top]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨finite u, ENNReal.ofReal_ne_top⟩) ?_
    exact (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add le_rfl small))
  refine ⟨μ, fun t => ?_⟩
  have value : μ.pr (· ∈ t) = (p.toOuterMeasure (f ⁻¹' t)).toReal := by
    rw [← PMF.toOuterMeasure_map_apply, ← hμ, Law.toPMF_toOuterMeasure, ENNReal.toReal_ofReal (μ.pr_nonneg _)]
  have left := bound t (f ⁻¹' t) fun a ha => by by_cases h : a ∈ s <;> simp [f, h, ha]
  have right := bound (f ⁻¹' t) t fun a ha => by by_cases h : a ∈ s <;> simp_all [f]
  rw [value, abs_le]
  constructor <;> linarith

/-- Coins with different parameters in `[0, 1]` are different laws: probabilities may be any real numbers. -/
theorem coin_injOn : Set.InjOn coin (Set.Icc 0 1) := fun p hp q hq h => by
  rw [← pr_coin hp.1 hp.2, h, pr_coin hq.1 hq.2]

/-- No function of finitely many fair coins is a coin of bias 1/3, which is a law all the same. -/
theorem law_ne_coin_third (k : ℕ) (f : (Fin k → Bool) → Bool) : law f ≠ coin (1 / 3) := fun h => by
  have value := congrArg (·.pr (· = true)) h
  simp only [pr_law, pr_unif, pr_coin (p := 1 / 3) (by norm_num) (by norm_num), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at value
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul] at value
  have divides : 3 ∣ 2 ^ k := ⟨_, by rw [mul_comm]; exact_mod_cast value.symm⟩
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three divides) (by norm_num)

/-- Two draws in `do` notation are independent. -/
theorem do_eq_prod {α β : Type} (μ : Law α) (ν : Law β) :
    (do let a ← μ; let b ← ν; return (a, b)) = μ.prod ν := rfl

/-- A fair die shows an even number half of the time. Its mean is 7/2 and its variance 35/12. -/
theorem die :
    let die := law fun i : Fin 6 => (i.val + 1 : ℕ)
    die.pr Even = 1 / 2 ∧ die.ex (↑) = 7 / 2 ∧ die.variance (↑) = 35 / 12 := by
  intro die
  have ex (φ : ℕ → ℝ) : die.ex φ = (φ 1 + φ 2 + φ 3 + φ 4 + φ 5 + φ 6) / 6 := by
    simp only [die, ex_law, ex_unif, Fin.sum_univ_six, Fintype.card_fin]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Law.pr_eq, ex]
    norm_num [Nat.even_iff]
  · rw [ex]; norm_num
  · rw [Law.variance_eq, ex, ex]; norm_num

/-- Of two fair coins, given that one shows `true`, both do with probability 1/3. -/
theorem cond_two_coins : ((unif (Bool × Bool)).cond fun x => x.1 ∨ x.2).pr (fun x => x.1 ∧ x.2) = 1 / 3 := by
  have either : (unif (Bool × Bool)).pr (fun x => x.1 ∨ x.2) = 3 / 4 := by
    rw [pr_unif, show (Finset.univ.filter fun x : Bool × Bool => x.1 ∨ x.2).card = 3 by decide]; norm_num
  rw [Law.pr_cond (by rw [either]; norm_num), either, pr_unif,
    show (Finset.univ.filter fun x : Bool × Bool => (x.1 ∨ x.2) ∧ x.1 ∧ x.2).card = 1 by decide]
  norm_num

/-- The condition holds after conditioning exactly when it was possible before. -/
theorem pr_cond_self_eq_one_iff (μ : Law α) (E : α → Prop) : (μ.cond E).pr E = 1 ↔ 0 < μ.pr E := by
  refine ⟨fun h => (μ.pr_nonneg E).lt_of_ne fun zero => ?_, Law.pr_cond_self⟩
  rw [Law.cond_of_pr_eq_zero zero.symm, ← zero] at h
  exact zero_ne_one h

/-- A bias outside `[0, 1]` counts as the nearer end. -/
theorem coin_outside {p : ℝ} : (p ≤ 0 → coin p = Law.pure false) ∧ (1 ≤ p → coin p = Law.pure true) :=
  ⟨fun h => by rw [coin_eq_clamp, min_eq_right (h.trans zero_le_one), max_eq_left h, coin_zero],
    fun h => by rw [coin_eq_clamp, min_eq_left h, max_eq_right zero_le_one, coin_one]⟩

/-- Four fair tosses show two heads with probability 3/8. -/
theorem binomial_four_two : (binomial 4 (1 / 2)).mass 2 = 3 / 8 := by
  rw [mass_binomial (by norm_num) (by norm_num)]
  norm_num [Nat.choose]

/-! ## Statistical distance and couplings -/

/-- Different point masses are at distance 1. -/
theorem statDist_pure {a b : α} (h : a ≠ b) : statDist (Law.pure a) (Law.pure b) = 1 := by
  classical
  refine (statDist_le_one _ _).antisymm ?_
  simpa [Law.pr_pure, h.symm] using close_statDist (Law.pure a) (Law.pure b) (· = a)

/-- A point mass is at distance `1 - 1 / |α|` from uniform. -/
theorem statDist_pure_unif [Fintype α] [Nonempty α] (a : α) :
    statDist (Law.pure a) (unif α) = 1 - 1 / Fintype.card α := by
  classical
  have card : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have small : 1 / (Fintype.card α : ℝ) ≤ 1 := (div_le_one (by positivity)).2 card
  refine le_antisymm (Close.statDist_le (close_of_pr_le fun E => ?_)) ?_
  · rw [Law.pr_pure]
    split_ifs with h
    · linarith [(unif α).mass_le_pr h, mass_unif a]
    · linarith [(unif α).pr_nonneg E]
  · have := close_statDist (Law.pure a) (unif α) (· = a)
    rw [Law.pr_pure, ite_eq_left rfl, pr_unif_eq] at this
    exact (le_abs_self _).trans this

/-- The product and, for equal laws, the diagonal are couplings. A law with a wrong marginal is not. -/
theorem couplings (μ : Law α) (ν : Law β) :
    (μ.prod ν).IsCoupling μ ν ∧ (μ.map fun a => (a, a)).IsCoupling μ μ ∧
      ¬(Law.pure (true, true)).IsCoupling (Law.pure true) (Law.pure false) := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun h => ?_⟩
  simpa using congrArg Law.support h.2

/-! ## Independence and hashing -/

/-- Two fair bits and their sum modulo 2. -/
def triple : Law (Fin 3 → Bool) := law fun x : Bool × Bool => ![x.1, x.2, x.1 ^^ x.2]

/-- The expectations under `triple`. -/
theorem ex_triple (φ : (Fin 3 → Bool) → ℝ) : triple.ex φ =
    (φ ![false, false, false] + φ ![false, true, true] + φ ![true, false, true] + φ ![true, true, false]) / 4 := by
  simp [triple, ex_unif, Fintype.sum_prod_type]
  ring

/-- Any two of the three bits are independent and uniform, but not all three. -/
theorem triple_kWiseUniform : triple.KWiseUniform 2 ∧ ¬triple.KWiseUniform 3 := by
  simp only [Cube.kWiseUniform_iff, ex_triple]
  refine ⟨fun S ne card => ?_, fun h => ?_⟩
  · have cases : ∀ S : Finset (Fin 3), S.Nonempty → S.card ≤ 2 →
        S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by decide
    rcases cases S ne card with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Cube.chi]
  · have := h Finset.univ (by decide) (by decide)
    simp [Cube.chi, Fin.prod_univ_three] at this
    norm_num at this

/-- The three bits are pairwise independent and not mutually independent, and the first two are dependent given the
third. -/
theorem triple_indep :
    triple.Indep (· 0) (· 1) ∧ triple.Indep (· 0) (· 2) ∧ triple.Indep (· 1) (· 2) ∧
      ¬triple.MutuallyIndep (fun i x => x i) ∧ ¬triple.CondIndep (· 0) (· 1) (· 2) := by
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  iterate 3
    refine Law.indep_iff.2 fun a b => ?_
    simp only [Law.pr_eq, ex_triple]
    cases a <;> cases b <;> simp <;> norm_num
  · have := h.pr_forall_mem Finset.univ fun _ b => b = true
    simp only [Law.pr_eq, ex_triple, Fin.prod_univ_three, Finset.mem_univ, forall_const, Fin.forall_fin_succ] at this
    simp at this
  · have := Law.condIndep_iff.1 h true true true
    simp only [Law.pr_eq, ex_triple] at this
    simp at this

/-- A variable is independent of anything given itself, and a fair bit is not independent of itself. -/
theorem condIndep_self {Ω : Type*} (μ : Law Ω) (X : Ω → α) (Y : Ω → β) :
    μ.CondIndep X Y X ∧ ¬(unif Bool).Indep id id := by
  classical
  refine ⟨Law.condIndep_iff.2 fun a b z => ?_, fun h => ?_⟩
  · by_cases e : z = a
    · subst e
      simp only [and_self, and_self_left, mul_comm]
    · rw [μ.pr_eq_zero (E := fun ω => X ω = z ∧ X ω = a ∧ Y ω = b) fun ω h => e (h.1.symm.trans h.2.1),
        μ.pr_eq_zero (E := fun ω => X ω = z ∧ X ω = a) fun ω h => e (h.1.symm.trans h.2)]
      simp
  · have := Law.indep_iff.1 h true false
    norm_num [Law.pr_eq, ex_unif_bool] at this

/-- For `0 < k`, a law is `k`-wise uniform exactly when each coordinate is uniform and any `k` or fewer of them are mutually
independent. -/
theorem kWiseUniform_iff [Finite α] [Nonempty α] {μ : Law (ι → α)} {k : ℕ} (pos : 0 < k) :
    μ.KWiseUniform k ↔ (∀ i, μ.map (· i) = unif α) ∧
      ∀ S : Finset ι, S.card ≤ k → μ.MutuallyIndep fun (i : S) x => x i := by
  refine ⟨fun h => ?_, fun h S card => ?_⟩
  · refine ⟨fun i => ?_, fun S card => Law.mutuallyIndep_of_map_eq_pi ((h S card).trans (unif_fun S α))⟩
    have := congrArg (Law.map · fun x => x ⟨i, Finset.mem_singleton_self i⟩)
      ((h {i} ((Finset.card_singleton i).trans_le pos)).trans (unif_fun _ α))
    simpa using this
  · rw [unif_fun, h.2 S card]
    exact congrArg Law.pi (funext fun i => h.1 i)

/-- No law on infinitely many bits is pairwise independent and uniform, so a random oracle with an infinite domain is
not a law. -/
theorem not_pairwise_of_infinite (μ : Law (ℕ → Bool)) : ¬μ.KWiseUniform 2 := fun h => by
  classical
  obtain ⟨i, j, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite fun (i : ℕ) (x : μ.support) => x.1 i
  let y : ({i, j} : Finset ℕ) → Bool := fun k => decide (k.1 = i)
  have reached : y ∈ (μ.map fun x (k : ({i, j} : Finset ℕ)) => x k).support := by
    rw [h {i, j} Finset.card_le_two]
    exact mem_support_unif _
  obtain ⟨x, hx, e⟩ := Law.mem_support_map.1 reached
  have first := congrFun e ⟨i, by simp⟩
  have second := congrFun e ⟨j, by simp⟩
  have equal : x i = x j := congrFun same ⟨x, hx⟩
  simp [y, ne.symm, ← equal] at first second
  simp [first] at second

/-- A pairwise uniform function is a universal hash function. -/
theorem isUniversalHash_of_kWiseUniform [Finite β] [Nonempty β] {H : Law (α → β)} (h : H.KWiseUniform 2) :
    H.IsUniversalHash := fun x y ne => by
  classical
  have := Fintype.ofFinite β
  obtain ⟨marginal, indep⟩ := (kWiseUniform_iff two_pos).1 h
  have pair := (indep {x, y} Finset.card_le_two).indep (i := ⟨x, by simp⟩) (j := ⟨y, by simp⟩) (by simpa using ne)
  have law : (H.map fun h => (h x, h y)) = (unif β).prod (unif β) := by
    rw [← marginal x]; nth_rewrite 2 [marginal x]; rw [← marginal y]; exact pair
  have : (H.pr fun h => h x = h y) = ((unif β).prod (unif β)).pr fun w => w.1 = w.2 := by rw [← law, Law.pr_map]
  rw [this, ← Law.collision_eq_pr, collision_unif, Nat.card_eq_fintype_card]

/-- A fixed function that has a collision is not a universal hash function. -/
theorem not_isUniversalHash_pure [Finite β] [Nontrivial β] {f : α → β} {x y : α} (ne : x ≠ y) (eq : f x = f y) :
    ¬(Law.pure f).IsUniversalHash := fun h => by
  classical
  have le := h x y ne
  have two : (1 : ℝ) < Nat.card β := by exact_mod_cast Finite.one_lt_card
  rw [Law.pr_pure, ite_eq_left eq, le_div_iff₀ (by positivity)] at le
  linarith

/-! ## Measures -/

/-- The measure of the uniform law is Mathlib's uniform measure. -/
theorem toMeasure_unif [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    (unif α).toMeasure = ProbabilityTheory.uniformOn Set.univ := by
  refine Measure.ext_of_measureReal_singleton fun a => ?_
  rw [Law.toMeasure_real _ (measurableSet_singleton a), Measure.real, ProbabilityTheory.uniformOn_univ]
  simpa using pr_unif_eq a

/-- On a finite type every probability measure is the measure of a law. -/
theorem exists_law_of_finite [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure α)
    [IsProbabilityMeasure P] : ∃ μ : Law α, μ.toMeasure = P := by
  obtain ⟨μ, h⟩ := Law.exists_toPMF_eq P.toPMF (Set.toFinite _)
  exact ⟨μ, by rw [Law.toMeasure_eq_toPMF_toMeasure, h, Measure.toPMF_toMeasure]⟩

/-- Conditioning on an impossible event leaves a law unchanged, while Mathlib's conditioning gives the zero measure. -/
theorem cond_null [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Law α) {E : α → Prop} (h : μ.pr E = 0) :
    μ.cond E = μ ∧ ProbabilityTheory.cond μ.toPMF.toMeasure {a | E a} = 0 :=
  ⟨Law.cond_of_pr_eq_zero h, ProbabilityTheory.cond_eq_zero.2 (.inr (by
    rw [Law.toPMF_toMeasure_apply]; exact (congrArg _ h).trans ENNReal.ofReal_zero))⟩

/-- The measure determines the law if points are measurable. On `Bool` with the trivial σ-algebra it does not. -/
theorem toMeasure_injective [MeasurableSpace α] [MeasurableSingletonClass α] :
    Function.Injective (Law.toMeasure : Law α → Measure α) ∧
      @Law.toMeasure Bool ⊥ (Law.pure true) = @Law.toMeasure Bool ⊥ (Law.pure false) := by
  refine ⟨fun μ ν h => ?_, ?_⟩
  · rwa [Law.toMeasure_eq_toPMF_toMeasure, Law.toMeasure_eq_toPMF_toMeasure, Law.toPMF_toMeasure_inj] at h
  · letI : MeasurableSpace Bool := ⊥
    refine Measure.ext fun s hs => ?_
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
    · rw [measure_empty, measure_empty]
    · rw [measure_univ, measure_univ]

/-- On real matrices the product σ-algebra is the Borel one, and over `ℤ/q` every set is measurable. -/
theorem matrix_measurableSpace (m n : Type*) [Finite m] [Finite n] (q : ℕ) [NeZero q] :
    BorelSpace (Matrix m n ℝ) ∧ DiscreteMeasurableSpace (Matrix m n (ZMod q)) :=
  ⟨inferInstanceAs (BorelSpace (m → n → ℝ)), inferInstanceAs (DiscreteMeasurableSpace (m → n → ZMod q))⟩

/-- The statistical distance between probability measures is half the total variation of their difference. -/
theorem statDist_eq_totalVariation [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    μ.statDist ν = (μ.toSignedMeasure - ν.toSignedMeasure).totalVariation.real Set.univ / 2 := by
  set d := μ.toSignedMeasure - ν.toSignedMeasure
  set P := d.toJordanDecomposition.posPart
  set N := d.toJordanDecomposition.negPart
  have parts (s : Set α) (hs : MeasurableSet s) : μ.real s - ν.real s = P.real s - N.real s := by
    rw [← Measure.toSignedMeasure_sub_apply hs, ← Measure.toSignedMeasure_sub_apply hs]
    exact congrArg (fun e : SignedMeasure α => e s) d.toSignedMeasure_toJordanDecomposition.symm
  have same : P.real Set.univ = N.real Set.univ := by
    have := parts _ .univ
    rw [probReal_univ, probReal_univ] at this
    linarith
  rw [SignedMeasure.totalVariation, measureReal_add_apply, ← same, add_self_div_two]
  refine le_antisymm (Measure.statDist_le_of_sub_le fun s hs => ?_) ?_
  · linarith [parts s hs, measureReal_mono (μ := P) (Set.subset_univ s), measureReal_nonneg (μ := N) (s := s)]
  · obtain ⟨s, hs, hP, hN⟩ := d.toJordanDecomposition.mutuallySingular
    have := measureReal_add_measureReal_compl (μ := P) hs
    have hP : P.real s = 0 := by rw [Measure.real, hP, ENNReal.toReal_zero]
    have hN : N.real sᶜ = 0 := by rw [Measure.real, hN, ENNReal.toReal_zero]
    linarith [parts _ hs.compl, le_abs_self (μ.real sᶜ - ν.real sᶜ),
      Measure.abs_sub_le_statDist (μ := μ) (ν := ν) hs.compl]

/-- For measures of infinite mass the distance means nothing: counting measure is at distance 0 from the zero measure. -/
theorem statDist_count_zero : (Measure.count : Measure ℕ).statDist 0 = 0 := by
  refine Real.iSup_of_not_bddAbove fun ⟨c, h⟩ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have : |(Measure.count : Measure ℕ).real (Finset.range n) - _| ≤ c := h ⟨⟨Finset.range n, .of_discrete⟩, rfl⟩
  rw [Measure.real, Measure.count_apply_finset] at this
  simp at this
  linarith

end Shared.Sanity.ProbabilityLaws
