import ShamirLeakage.Expansion.OneRelation
import ShamirLeakage.Expansion.Split
import ShamirLeakage.Relations.Few

/-!
# Every choice of parts leaves at most one relation (Section 14.1, Step 3)

Two relations differ at `0.97 k` parties, and a random split separates them at almost half of those. So, except with
exponentially small probability, no choice of one part for each party correlates with both. There are few pairs of
relations, so a union bound finishes.
-/

noncomputable section

namespace ShamirLeakage.Expansion

open Finset Polynomial

/-- Hoeffding's inequality: of `0.97 k` independent events of probability `0.49`, rarely do only `0.4 k` happen. -/
theorem pr_few_events_le {ι α : Type} [Finite ι] (μ : ι → Law α) {W : Finset ι} {E : ι → α → Prop}
    [∀ i a, Decidable (E i a)] {k : ℝ} (hk : 0 ≤ k) (many : 0.97 * k ≤ #W) (likely : ∀ i ∈ W, 0.49 ≤ (μ i).pr (E i)) :
    (Law.pi μ).pr (fun x => #{i ∈ W | E i (x i)} ≤ 0.4 * k) ≤ Real.exp (-(k / 400)) :=
  calc _ ≤ (Law.pi μ).pr fun x => #{i ∈ W | E i (x i)} ≤ #W * (0.49 - 0.07 : ℝ) := Law.pr_mono _ fun x _ => by linarith
    _ ≤ Real.exp (-(2 * #W * 0.07 ^ 2)) := Law.hoeffding_count_lower μ W E likely (by norm_num)
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {d k : ℕ} {η : ℝ} {μ : ZMod p → Law (Bool → ZMod p → ℂ)}
  (apart : ∀ z P Q, P ≠ Q →
    (μ z).pr (fun part => ∃ b, P ∈ largeSpectrum d η (part b) ∧ Q ∈ largeSpectrum d η (part b)) ≤ 0.51)

/-- Some choice `σ` of parts correlates, at all but `k / 5` parties, with each of the two relations. -/
def Confuses (η : ℝ) (R R' : Relation I d k) (parts : ZMod p → Bool → ZMod p → ℂ) : Prop :=
  ∃ σ : ZMod p → Bool, #(misses η (fun z => parts z (σ z)) R) ≤ k / 5 ∧ #(misses η (fun z => parts z (σ z)) R') ≤ k / 5

theorem card_misses_le_of_equivalent {R R' : Relation I d k} {φ : ZMod p → ZMod p → ℂ} (same : R.Equivalent R')
    (few : #(misses η φ R) ≤ k / 6) : #(misses η φ R') ≤ k / 5 :=
  card_le_of_imp_or few same fun z _ missed => or_iff_not_imp_right.2 fun eq => by rwa [not_not.1 eq]

include apart

theorem pr_confuses_le {R R' : Relation I d k} (far : ¬R.Equivalent R') :
    (Law.pi μ).pr (Confuses η R R') ≤ Real.exp (-(k / 400)) := by
  classical
  have many : (97 * k : ℝ) ≤ 100 * #{z ∈ I | R.poly z ≠ R'.poly z} := by
    have : k < #{z ∈ I | R.poly z ≠ R'.poly z} + 3 * (k / 100) := Relation.far_of_not_equivalent far
    exact_mod_cast (by omega : 97 * k ≤ 100 * #{z ∈ I | R.poly z ≠ R'.poly z})
  refine le_trans (Law.pr_mono _ fun parts ⟨σ, first, second⟩ => ?_)
    (pr_few_events_le μ (W := {z ∈ I | R.poly z ≠ R'.poly z})
      (E := fun z part => ¬∃ b, R.poly z ∈ largeSpectrum d η (part b) ∧ R'.poly z ∈ largeSpectrum d η (part b))
      k.cast_nonneg (by linarith) fun z hz => by rw [Law.pr_not]; linarith [apart z _ _ (mem_filter.1 hz).2])
  set missed := misses η (fun z => parts z (σ z)) R ∪ misses η (fun z => parts z (σ z)) R'
  have few : (5 * #missed : ℝ) ≤ 2 * k := by
    have : #missed ≤ _ := (card_union_le _ _).trans (Nat.add_le_add first second)
    exact_mod_cast (by omega : 5 * #missed ≤ 2 * k)
  refine le_trans (Nat.cast_le.2 (card_le_card (t := missed) fun z hz => ?_)) (by linarith)
  simp only [missed, mem_filter, mem_union, misses, mem_largeSpectrum, Relation.isPhase, true_and, not_exists,
    ← not_le] at hz ⊢
  have := hz.2 (σ z)
  tauto

/-- **Property (14.4).** There are splits that confuse no two of a few relations. -/
theorem exists_separating (large : 1600 ^ 3 ≤ k) {𝓡 : Finset (Relation I d k)} (card : #𝓡 ≤ few k) :
    ∃ parts : ZMod p → Bool → ZMod p → ℂ, (∀ z, parts z ∈ (μ z).support) ∧
      ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, Confuses η R R' parts → R.Equivalent R' := by
  have pairs : (#𝓡 : ℝ) ^ 2 < Real.exp (k / 400) := lt_of_pow_lt_pow_left₀ 400 (Real.exp_pos _).le <|
    calc ((#𝓡 : ℝ) ^ 2) ^ 400 ≤ 2 ^ k := by
          rw [← pow_mul]
          exact (pow_le_pow_left₀ (by positivity) card _).trans (few_pow_le large)
      _ < Real.exp 1 ^ k := pow_lt_pow_left₀ Real.exp_one_gt_two zero_le_two (by omega)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have union : (Law.pi μ).pr (fun parts => ∃ R ∈ 𝓡, ∃ R' ∈ 𝓡, Confuses η R R' parts ∧ ¬R.Equivalent R') ≤
      #𝓡 * (#𝓡 * Real.exp (-(k / 400))) := by
    refine Law.pr_exists_mem_le_card_mul _ _ fun R _ => Law.pr_exists_mem_le_card_mul _ _ fun R' _ => ?_
    by_cases same : R.Equivalent R'
    · exact (Law.pr_eq_zero _ fun _ h => h.2 same).trans_le (Real.exp_pos _).le
    · exact (Law.pr_mono _ fun _ => And.left).trans (pr_confuses_le apart same)
  obtain ⟨parts, mem, good⟩ := Law.exists_not_of_pr_lt_one _ <| union.trans_lt <| by
    rwa [← mul_assoc, ← sq, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact ⟨parts, Law.mem_support_pi.1 mem, by simpa using good⟩

end ShamirLeakage.Expansion
