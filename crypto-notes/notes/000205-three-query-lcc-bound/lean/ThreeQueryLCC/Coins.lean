import Shared.Probability.Measure.Distance
import Shared.Probability.Measure.Integral
import Shared.Probability.Basic
import ThreeQueryLCC.Linear.RecoverySets
import ThreeQueryLCC.Statements

/-!
# Coins from any probability space

A tree can remember its answers and stop after `q` queries. Against a known distribution of inputs the best coins can be
fixed, which is all that the bounds on linear codes need. Over a finite alphabet there are finitely many inputs, so one
outcome of the coins can stand for all those that succeed on the same inputs.
-/

namespace ThreeQueryLCC

open Cryptography (QueryAlg)
open Fintype (card)
open MeasureTheory

variable {ι A : Type} [DecidableEq ι]

/-- A tree that knows the answers `z` on `S` can skip those queries and stop after `n` others. -/
theorem exists_trimmed (T : QueryAlg ι A A) (n : ℕ) (S : Finset ι) (z : ι → A) : ∃ T' : QueryAlg ι A A, T'.AtMost n ∧
    ∀ y, (∀ p ∈ S, y p = z p) → ((T.asked y).toFinset \ S).card ≤ n → T'.run y = T.run y := by
  induction T generalizing n S z with
  | ret a => exact ⟨.ret a, QueryAlg.atMost_ret a, fun _ _ _ => rfl⟩
  | ask p next ih =>
    by_cases hp : p ∈ S
    · obtain ⟨T', depth, same⟩ := ih (z p) n S z
      refine ⟨T', depth, fun y known few => ?_⟩
      rw [QueryAlg.asked_ask, List.toFinset_cons, Finset.insert_sdiff_of_mem _ hp, known p hp] at few
      rw [QueryAlg.run_ask, known p hp, same y known few]
    have fewer (y : ι → A) : (((next (y p)).asked y).toFinset \ insert p S).card + 1 =
        (((QueryAlg.ask p next).asked y).toFinset \ S).card := by
      rw [← Finset.card_insert_of_notMem (a := p) (by simp)]
      congr 1
      ext j
      by_cases e : j = p <;> simp [e, hp]
    obtain _ | n := n
    · exact ⟨.ret (z p), QueryAlg.atMost_ret _, fun y _ few => absurd few (by rw [← fewer y]; omega)⟩
    choose next' depth same using fun a => ih a n (insert p S) (Function.update z p a)
    refine ⟨.ask p next', depth, fun y known few => same (y p) y (fun j hj => ?_) (by rw [← fewer y] at few; omega)⟩
    by_cases e : j = p
    · simp [e]
    · simpa [e] using known j (by simpa [e] using hj)

variable [Fintype ι] [DecidableEq A] {q : ℕ} {ρ ε : ℝ} {C : Set (ι → A)}

/-- We may assume that the corrector makes at most `q` queries on every word. -/
theorem IsLCCWithAnyCoins.exists_bounded [Nonempty A] (h : IsLCCWithAnyCoins q ρ ε C) (i : ι) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (coins : Measure Ω) (_ : IsProbabilityMeasure coins)
      (T : Ω → QueryAlg ι A A), (∀ ω, (T ω).AtMost q) ∧ ∀ x ∈ C, ∀ y, hammingDist x y ≤ ρ * card ι →
        MeasurableSet {ω | (T ω).run y = x i} ∧ 1 - ε ≤ coins.real {ω | (T ω).run y = x i} := by
  obtain ⟨Ω, _, coins, _, T, correct⟩ := h i
  choose T' depth same using fun ω => exists_trimmed (T ω) q ∅ (Classical.arbitrary _)
  refine ⟨Ω, _, coins, inferInstance, T', depth, fun x hx y close => ?_⟩
  obtain ⟨few, succeeds⟩ := correct x hx y close
  simpa only [fun ω => same ω y (by simp) (by simpa using few ω)] using succeeds

theorem IsLCC.withAnyCoins (h : IsLCC q ρ ε C) : IsLCCWithAnyCoins q ρ ε C := fun i => by
  classical
  obtain ⟨corrector, queries, correct⟩ := h i
  obtain ⟨T₀, h₀⟩ := corrector.support_nonempty
  let _ : MeasurableSpace (QueryAlg ι A A) := ⊤
  refine ⟨_, ⊤, corrector.toMeasure, inferInstance, fun T => if T ∈ corrector.support then T else T₀,
    fun x hx y close => ⟨fun T => (queries _ (by dsimp only; split_ifs <;> assumption)).card_le y, trivial, ?_⟩⟩
  rw [corrector.toMeasure_real (by trivial)]
  exact (correct x hx y close).trans (corrector.pr_mono_support fun T hT right => by
    simpa only [Set.mem_ofPred_eq, ite_eq_left hT])

/-- Against a known distribution of inputs, the best coins can be fixed. -/
theorem IsLCCWithAnyCoins.onAverage [Nonempty A] (h : IsLCCWithAnyCoins q ρ ε C) {ε' : ℝ} (hε : ε < ε') :
    IsCorrectableOnAverage q ρ ε' C := by
  intro i μ admissible
  obtain ⟨Ω, _, coins, _, T, queries, correct⟩ := h.exists_bounded i
  replace correct (p) (hp : p ∈ μ.support) := correct _ (admissible p hp).1 _ (admissible p hp).2
  by_contra! poor
  let success (p : (ι → A) × (ι → A)) (ω : Ω) : ℝ := {ω | (T ω).run p.2 = p.1 i}.indicator (fun _ => μ.mass p) ω
  have integrable (p) (hp : p ∈ μ.support) : Integrable (success p) coins :=
    (integrable_const _).indicator (correct p hp).1
  have : 1 - ε ≤ 1 - ε' := calc
    _ = ∑ p ∈ μ.support, (1 - ε) * μ.mass p := by rw [← Finset.mul_sum, μ.sum_support_mass, mul_one]
    _ ≤ ∑ p ∈ μ.support, ∫ ω, success p ω ∂coins := Finset.sum_le_sum fun p hp => by
      rw [integral_indicator_const _ (correct p hp).1]
      exact mul_le_mul_of_nonneg_right (correct p hp).2 (μ.mass_nonneg p)
    _ = ∫ ω, ∑ p ∈ μ.support, success p ω ∂coins := (integral_finsetSum _ integrable).symm
    _ ≤ ∫ _, (1 - ε') ∂coins := integral_mono (integrable_finsetSum _ integrable) (integrable_const _) fun ω => by
      refine le_of_eq_of_le ?_ (poor (T ω) (queries ω)).le
      rw [Law.pr, Law.ex_eq_sum_support]
      exact Finset.sum_congr rfl fun p _ => by by_cases h : (T ω).run p.2 = p.1 i <;> simp [success, h]
    _ = 1 - ε' := by simp
  linarith

/-- Over a finite alphabet, all that matters about the coins is the set of inputs on which they succeed. -/
theorem IsLCCWithAnyCoins.isLCC [Finite A] [Nonempty A] (h : IsLCCWithAnyCoins q ρ ε C) : IsLCC q ρ ε C := fun i => by
  classical
  obtain ⟨Ω, _, coins, _, T, queries, correct⟩ := h.exists_bounded i
  let Input := {p : (ι → A) × (ι → A) // p.1 ∈ C ∧ hammingDist p.1 p.2 ≤ ρ * card ι}
  let succeeds (ω : Ω) (p : Input) : Prop := (T ω).run p.1.2 = p.1.1 i
  have measurable : Measurable succeeds :=
    measurable_pi_iff.2 fun p => measurableSet_setOfPred.1 (correct _ p.2.1 _ p.2.2).1
  have := Fintype.ofFinite (Input → Prop)
  have := nonempty_of_isProbabilityMeasure coins
  have total (s : Finset (Input → Prop)) : ∑ b ∈ s, coins.real (succeeds ⁻¹' {b}) = coins.real (succeeds ⁻¹' s) :=
    sum_measureReal_preimage_singleton s fun b _ => measurable (measurableSet_singleton b)
  let μ : Law (Input → Prop) :=
    .ofFinset Finset.univ (fun b => coins.real (succeeds ⁻¹' {b})) (fun _ _ => measureReal_nonneg) (by simp [total])
  refine ⟨μ.map fun b => T (Function.invFun succeeds b), fun _ mem => ?_, fun x hx y close => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Law.mem_support_map.1 mem
    exact queries _
  let p : Input := ⟨(x, y), hx, close⟩
  calc 1 - ε ≤ coins.real (succeeds ⁻¹' (Finset.univ.filter fun b : Input → Prop => b p)) := by
        simpa [Set.preimage, succeeds, p] using (correct x hx y close).2
    _ = ∑ b, if b p then coins.real (succeeds ⁻¹' {b}) else 0 := by rw [← total, Finset.sum_filter]
    _ ≤ _ := by
      rw [Law.pr_map, Law.pr, Law.ex_ofFinset]
      refine Finset.sum_le_sum fun b _ => ?_
      by_cases occurs : ∃ ω, succeeds ω = b
      · have same : ((T (Function.invFun succeeds b)).run y = x i) = b p := congrFun (Function.invFun_eq occurs) p
        simp [same]
      · simp [show succeeds ⁻¹' {b} = ∅ from Set.eq_empty_of_forall_notMem (not_exists.1 occurs)]

theorem anyCoinsWillDo : AnyCoinsWillDo := fun _ _ _ _ _ _ _ _ _ _ => ⟨IsLCC.withAnyCoins, fun _ h => h.isLCC⟩

end ThreeQueryLCC
