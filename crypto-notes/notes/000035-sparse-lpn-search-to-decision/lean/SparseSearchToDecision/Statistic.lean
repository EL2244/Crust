import SparseSearchToDecision.Statistic.SmallBlindParts

/-!
# General predicates: a statistic that depends on the key (Section 7)

Section 5 finds a component of the predictor that can be measured from short lists. For a general predicate that
component might ignore the key. So the predictor is cleaned first (Lemma 7.4). The parts of its components that ignore
the key then carry little of the weight (Lemma 7.6), and some component *varies* with the key by more than the error in
measuring it.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset

namespace Statistic
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m k t b L : ℕ} [NeZero n] (K : Type) [Fintype K] [Nonempty K]

/-- By how much the variation of a component with the key exceeds 64 times the variance of its estimator, at the written
samples `z`. It is zero if these contain a cover. -/
def surplus (model : Positions) (P : Predicate k) (t : ℕ) (a : Tuple n k) (h : (ι → Sample n k) → ℝ) (S : Finset ι)
    (z : ι → Sample n k) : ℝ :=
  ind (CoverFree t S a z) * posteriorMean P S (fun x z => component (model.sample P x) h S z ^ 2 -
    64 * (lists (model.sample P x) ι K).variance (plugIn h S z)) z - blindPart model P t a h S z ^ 2

variable {model : Positions} {P : Predicate k} {S : Finset ι} {H : Tuple n k → (ι → Sample n k) → ℝ}

theorem surplus_eq {a : Tuple n k} {z : ι → Sample n k} (immune : CorrelationImmune (t - 1) P)
    (free : CoverFree t S a z) (h : (ι → Sample n k) → ℝ) :
    surplus K model P t a h S z = ((posterior immune free).variance fun x => component (model.sample P x) h S z) -
      64 * (posterior immune free).ex fun x => (lists (model.sample P x) ι K).variance (plugIn h S z) := by
  rw [Law.variance_eq, surplus, blindPart, ind_pos free, posteriorMean_eq immune free, posteriorMean_eq immune free,
    Law.ex_sub, Law.ex_const_mul]
  ring

/-- On average, the surplus is the quantity of Proposition 5.7 minus the quantity of Lemma 7.6. -/
theorem ex_surplus (S : Finset ι) :
    ((model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => surplus K model P t a (H a) S z) =
      (model.mean P fun x a z => ind (CoverFree t S a z) * (component (model.sample P x) (H a) S z ^ 2 -
        64 * (lists (model.sample P x) ι K).variance (plugIn (H a) S z))) -
      (model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => blindPart model P t a (H a) S z ^ 2 := by
  have few (a : Tuple n k) (x : Str n) : DependsOn (fun z => component (model.sample P x) (H a) S z ^ 2 -
      64 * (lists (model.sample P x) ι K).variance (plugIn (H a) S z)) S := fun z z' same => by
    have estimator : plugIn (K := K) (H a) S z = plugIn (H a) S z' :=
      funext fun _ => EfronStein.component_congr _ _ same
    simp only [estimator, dependsOn_component (model.sample P x) (H a) S same]
  rw [Positions.mean, Law.ex_comm (unif (Str n)), ← Law.ex_sub]
  refine Law.ex_congr _ fun a => (Law.ex_sub _ _ _).trans (congrArg (· - _) ?_)
  simp only [mul_comm (ind _)]
  exact (plantedMean_mul (few a) (dependsOn_coverFree t S a)).symm

/-- Three quarters of `Φ` can be measured (Proposition 5.7) and at most one quarter is blind (Lemma 7.6). So some set
has a noticeable surplus, on average over the target and the written samples. -/
theorem IsClean.exists_surplus (clean : IsClean model P L (1 / resolution n m k b L) H)
    (hH : IsPredictor model P t b L H) (setting : Setting P n m t L) (count : Fintype.card ι + 1 = m) (b_pos : 0 < b)
    (long : 2 ^ 23 * b * L ≤ Fintype.card K) :
    ∃ S : Finset ι, #S ≤ L ∧ 1 / (2 * (b * m) ^ L) ≤
      (model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => surplus K model P t a (H a) S z := by
  have one_le_b : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b_pos
  have long' : 2 ^ 23 * (b : ℝ) * L ≤ Fintype.card K := mod_cast long
  obtain ⟨β, hβ, β_nonneg, β_le⟩ : ∃ β : ℝ, β = 1 / (32 * 64 * b) ∧ 0 ≤ β ∧ β ≤ 1 :=
    ⟨_, rfl, by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have measurable := hH.components_measurable K setting.large b_pos setting.L_pos (setting.covers_rare (by omega))
    (by norm_num) hβ (by linarith)
  have blind := clean.sum_blindPart_sq_le hH setting count β_nonneg β_le
  have total : 1 / (b : ℝ) ^ L / 2 ≤ ∑ S : Finset ι with #S ≤ L, β ^ #S *
      (model.tuple n k).ex fun a => ((model.nullSample P n).iid ι).ex fun z => surplus K model P t a (H a) S z := by
    simp only [ex_surplus, mul_sub (β ^ _), sum_sub_distrib]
    linarith [hH.le_meanStability β_nonneg]
  obtain ⟨S, small, large⟩ := exists_large_term β_nonneg β_le (by positivity) total
  refine ⟨S, small, le_of_eq_of_le ?_ large⟩
  rw [← Nat.cast_add_one, count]
  ring

/-- **Some component of a clean predictor varies with the key by more than its error.** The key is drawn from its
posterior distribution `ρ`, given the written samples. -/
theorem IsClean.exists_varying_component (clean : IsClean model P L (1 / resolution n m k b L) H)
    (hH : IsPredictor model P t b L H) (setting : Setting P n m t L) (count : Fintype.card ι + 1 = m) (b_pos : 0 < b)
    (long : 2 ^ 23 * b * L ≤ Fintype.card K) :
    ∃ (S : Finset ι) (a : Tuple n k) (z : ι → Sample n k) (ρ : Law (Str n)),
      #S ≤ L ∧ DependsOn ρ.mass (positions (Prod.fst ∘ z) S) ∧
      64 * (ρ.ex fun x => (lists (model.sample P x) ι K).variance (plugIn (H a) S z)) + 1 / (2 * (b * m) ^ L) ≤
        ρ.variance fun x => component (model.sample P x) (H a) S z := by
  obtain ⟨S, small, good_set⟩ := clean.exists_surplus K hH setting count b_pos long
  obtain ⟨a, good_target⟩ := (model.tuple n k).exists_ex_le fun a =>
    ((model.nullSample P n).iid ι).ex fun z => surplus K model P t a (H a) S z
  obtain ⟨z, good_samples⟩ := ((model.nullSample P n).iid ι).exists_ex_le fun z => surplus K model P t a (H a) S z
  have large := good_set.trans (good_target.trans good_samples)
  have free : CoverFree t S a z := by
    by_contra cover
    have m_pos : 0 < m := by omega
    have zero : surplus K model P t a (H a) S z = 0 := by simp [surplus, blindPart, cover]
    exact (large.trans_eq zero).not_gt (by positivity)
  rw [surplus_eq K setting.immune free] at large
  exact ⟨S, a, z, posterior setting.immune free, small, posterior_few_bits setting.immune free, by linarith⟩

end Statistic

open Statistic in
/-- **Proposition 7.2.** A distinguisher for `m` samples gives a statistic of `O(b L m)` samples whose mean varies with
the key by much more than its standard deviation. -/
theorem exists_statistic {k t : ℕ} {P : Predicate k} (nonconstant : ∃ z z', P z ≠ P z')
    (immune : CorrelationImmune (t - 1) P) : ∃ C : ℕ,
    ∀ (model : Positions) (n m b L s : ℕ) [NeZero n] (D : Samples n m k → F2), InRange C t n m b L → HasCirc D s →
      m * (b : ℝ) ^ (-(L : ℝ) / 2) ≤ nullAdvantage (model.hypergraph n m k) P (rejectCovers t L (deterministic D)) →
      HasStatistic model P n (2 ^ 23 * b * L * m) (k * L) (s + n ^ (C * L)) (n ^ (C * L)) := by
  obtain ⟨C, settings, sizes⟩ := ((eventually_setting nonconstant immune).and (eventually_sizes k t)).exists
  refine ⟨C, fun model n m b L s _ D range circuit advantage => ?_⟩
  obtain ⟨few_gates, wide_margin⟩ := sizes n m b L range
  have setting := settings n m b L range
  have b_pos : 0 < b := two_pos.trans_le range.two_le_b
  have count : Fintype.card (Fin (m - 1)) + 1 = m := by rw [Fintype.card_fin, Nat.sub_add_cancel range.m_pos]
  -- Each input of the predictor gets a list of `2 ^ 23 * b * L` samples.
  let K := Fin (2 ^ 23 * b * L)
  have : Nonempty K := ⟨⟨0, Nat.mul_pos (by positivity) range.L_pos⟩⟩
  have enough : Fintype.card (Fin (m - 1)) * Fintype.card K ≤ 2 ^ 23 * b * L * m := by
    rw [Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le m 1)
  -- The hybrid argument gives a predictor.
  obtain ⟨j, predicts⟩ := exists_predictor range.m_pos advantage
  -- Clean it.
  obtain ⟨H, hH, clean, computed⟩ := exists_clean immune count predicts (computedInMean_predictor circuit _ t L j)
    (R := resolution n m k b L) (resolution_pos (NeZero.pos n) range.m_pos b_pos)
  -- Then one of its components varies with the key.
  obtain ⟨S, a, z, ρ, small, density, varies⟩ :=
    clean.exists_varying_component K hH setting count b_pos (Fintype.card_fin _).ge
  -- The statistic is the plug-in estimator of that component.
  have statistic : HasStatistic model P n (2 ^ 23 * b * L * m) (k * #S) (s + overhead n m k L + 1) (n ^ (C * L)) :=
    .of_lists (computed a) (Nat.cast_add_one_pos _) enough (card_positions_le _ S) density
      ((add_le_add le_rfl (scaled_margin_le small range.m_pos b_pos wide_margin)).trans varies)
  exact statistic.mono (Nat.mul_le_mul_left k small) (by omega) (Nat.pow_pos (NeZero.pos n)) le_rfl

end SparseSearchToDecision
