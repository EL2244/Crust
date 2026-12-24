import CoinFlipping.Background.IteratedLog
import CoinFlipping.Constructions.Risk
import CoinFlipping.Fibers
import CoinFlipping.LongMessages

/-! # The definitions mean what they should -/

namespace CoinFlipping

open MeasureTheory Real

theorem logStar_65536 : logStar 65536 = 4 := by
  have step {r k : ℕ} (h : iterLog r (65536 : ℕ) = 2 ^ k) : iterLog (r + 1) (65536 : ℕ) = k := by
    rw [iterLog_succ, h, logb_two_two_pow, max_eq_right k.cast_nonneg]
  have h₁ := step (r := 0) (k := 16) (by norm_num [iterLog])
  have h₂ := step (k := 4) (h₁.trans (by norm_num))
  have h₃ := step (k := 2) (h₂.trans (by norm_num))
  have h₄ := step (k := 1) (h₃.trans (by norm_num))
  exact (logStar_le_iff.2 (h₄.trans_le (by norm_num))).antisymm (lt_logStar_iff.2 (h₃ ▸ by norm_num))

/-- The players announce a uniform bit each, and the output is `f` of these bits. -/
noncomputable def Protocol.ofFunction {n : ℕ} (f : (Fin n → Bool) → Bool) : Protocol n 1 Bool Bool where
  message _ _ := PMF.uniformOfFintype Bool
  output t := t.any f

/-- For one round of bits, forcing in the sense of Theorem 1.3 is forcing in the sense of Theorem 1.1. -/
theorem canForce_ofFunction_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (Q : Finset (Fin n)) (b : Bool) (p : ℝ) :
    (Protocol.ofFunction f).CanForce Q (· = b) p ↔ p ≤ (unif (Fin n → Bool)).pr (CanForce Q f b) := by
  classical
  have uniform (E : (Fin n → Bool) → Prop) :
      prob (independent fun _ => PMF.uniformOfFintype Bool) E = (unif (Fin n → Bool)).pr E := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (prob_nonneg _ _) (Law.pr_nonneg _ _), ofReal_prob, Law.pr,
      ← expect_independent_uniform fun x => by split_ifs <;> norm_num]
    exact expect_congr fun x _ => by split_ifs <;> simp
  have outcome (σ : Strategy Q Bool) : prob ((Protocol.ofFunction f).outcome σ) (· = b) =
      (unif (Fin n → Bool)).pr fun x => f (σ.round [] x) = b := by
    simp [Protocol.outcome, run, Protocol.ofFunction, uniform]
  simp only [Protocol.CanForce, outcome]
  constructor
  · rintro ⟨σ, -, wins⟩
    exact wins.trans (Law.pr_mono _ fun x h => ⟨_, fun i hi => dite_eq_right hi, h⟩)
  · intro h
    let best (z : {i // i ∉ Q} → Bool) : Fin n → Bool := Classical.epsilon fun y => (∀ i : {i // i ∉ Q}, y i = z i) ∧ f y = b
    refine ⟨fun _ z i => best z i, fun _ _ _ => by simp [Protocol.ofFunction], h.trans (Law.pr_mono _ ?_)⟩
    rintro x ⟨y, hy, forces⟩
    obtain ⟨agrees, wins⟩ := Classical.epsilon_spec
      (p := fun y : Fin n → Bool => (∀ i : {i // i ∉ Q}, y i = x i) ∧ f y = b) ⟨y, fun i => hy i i.2, forces⟩
    refine (congrArg f (funext fun i => ?_)).trans wins
    by_cases hi : i ∈ Q
    · exact dite_eq_left hi
    · exact (dite_eq_right hi).trans (agrees ⟨i, hi⟩).symm

/-- Player 0 names one of the other two as the leader. -/
noncomputable def nomination : Protocol 3 1 Bool (Fin 3) where
  message _ _ := PMF.uniformOfFintype Bool
  output t := if t.any (· 0) then 1 else 2

/-- No single corrupted player is elected more than half of the time. -/
theorem nomination_fair (i : Fin 3) (σ : Strategy {i} Bool) : prob (nomination.outcome σ) (· ∈ ({i} : Finset _)) ≤ 1 / 2 := by
  have half (b : Bool) : (prob (independent fun _ : Fin 3 => PMF.uniformOfFintype Bool) fun x => x 0 = b) = 1 / 2 := by
    rw [← prob_map _ (fun x : Fin 3 → Bool => x 0) (· = b), independent_map_apply]
    simp [prob]
  simp only [Protocol.outcome, run, PMF.pure_bind, prob_map, nomination]
  refine (prob_mono fun x _ h => ?_).trans (half (i = 1)).le
  fin_cases i <;> simp [Strategy.round] at h ⊢ <;> grind

/-- The number of edges modulo 2 is a graph property in the sense of `GraphProperties`. -/
theorem edge_parity_invariant {v : ℕ} (ρ : Equiv.Perm (Fin v)) (x : Edge v → Bool) :
    decide (Even (Finset.univ.filter fun e => (x ∘ Edge.map ρ) e).card) =
      decide (Even (Finset.univ.filter fun e => x e).card) := by
  congr 2
  exact Finset.card_equiv (ρ.finsetCongr.subtypeEquiv fun _ => by simp) fun _ => by simp; rfl

/-- The presence of one particular edge is not. -/
theorem one_edge_not_invariant : ¬∀ (ρ : Equiv.Perm (Fin 3)) (x : Edge 3 → Bool),
    (x ∘ Edge.map ρ) ⟨{0, 1}, rfl⟩ = x ⟨{0, 1}, rfl⟩ :=
  fun h => absurd (h (.swap 0 2) (· = ⟨{0, 1}, rfl⟩)) (by decide)

/-- The empty coalition forces `b` with the probability that `f = b`. -/
theorem forceProb_empty {n : ℕ} {X : Fin n → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, X i) → Bool} (hf : Measurable f) (b : Bool) :
    forceProb μ ∅ f b = (Measure.pi μ).real {x | f x = b} := by
  have : {x | ¬CanForce ∅ f b x} = {x | f x = b}ᶜ := by ext; simp [CanForce]
  rw [forceProb, this, probReal_compl_eq_one_sub (s := {x | f x = b}) (hf (.singleton b)), sub_sub_cancel]

/-- `forceProb` is the measure of a measurable set on which the value can be forced. -/
theorem exists_measurableSet_forceProb {n : ℕ} {X : Fin n → Type} {V : Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (Q : Finset (Fin n)) (f : (∀ i, X i) → V) (b : V) :
    ∃ S, MeasurableSet S ∧ (∀ x ∈ S, CanForce Q f b x) ∧ (Measure.pi μ).real S = forceProb μ Q f b := by
  obtain ⟨T, covers, measurable, same⟩ := exists_measurable_superset (Measure.pi μ) {x | ¬CanForce Q f b x}
  refine ⟨Tᶜ, measurable.compl, fun x hx => not_not.1 fun h => hx (covers h), ?_⟩
  rw [probReal_compl_eq_one_sub measurable, forceProb, Measure.real, Measure.real, same]

/-- Theorem 1.2 on `[0, 1]ⁿ` with Lebesgue measure, the setting of Friedgut's conjecture. -/
theorem longMessages_unit_interval {n : ℕ} {η : ℝ} (hn : 2 ≤ n) (hη : 0 < η) (hη' : η < 1 / 2)
    {f : (Fin n → unitInterval) → Bool} (hf : Measurable f) : ∃ (b : Bool) (Q : Finset (Fin n)),
      Q.card ≤ 10 ^ 8 / η ^ 4 * (n / logb 2 n ^ 2) ∧ 1 - η ≤ forceProb (fun _ => volume) Q f b :=
  longMessages n η hn hη hη' _ _ f hf

end CoinFlipping
