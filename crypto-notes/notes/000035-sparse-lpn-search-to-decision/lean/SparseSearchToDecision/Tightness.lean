import SparseSearchToDecision.Covers.Girth
import SparseSearchToDecision.Statements
import SparseSearchToDecision.Tightness.Distinguisher

/-!
# The bounds cannot be improved (Remark 9.5)

Let `I` be a smallest set of inputs whose sum is correlated with the predicate, and let `θ` be the correlation. Among
`n ^ σ` tuples, with probability `Ω(n ^ (2σ - #I))` there are *twins*, which agree in the entries of `I` and share
nothing else. Comparing their labels gives `θ² / 2` times that probability as an advantage.

In the other direction, tuples that share `t` positions form a cover, and Lemma 4.4 bounds the chance of that.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Filter Finset Function

namespace Tightness
variable {n m k t : ℕ} {σ θ : ℝ} {I : Finset (Fin k)}

/-! ## The chance of an overlap -/

/-- Two tuples that share `t` positions form a `t`-cover: mark the shared positions in both. -/
theorem isCover_pair {A : Tuples n m k} (distinct : ∀ i, Injective (A i)) {i j : Fin m} (two : i ≠ j)
    (share : t ≤ #(univ.image (A i) ∩ univ.image (A j))) : IsCover t A {i, j} := by
  obtain ⟨common, share, occurs⟩ : ∃ common, t ≤ #common ∧ ∀ l ∈ ({i, j} : Finset _), common ⊆ univ.image (A l) :=
    ⟨_, share, by simp⟩
  have count {l : Fin m} (hl : l ∈ ({i, j} : Finset _)) {U : Finset (Fin n)} (sub : U ⊆ common) :
      #{e | A l e ∈ U} = #U := by
    refine card_bij (fun e _ => A l e) (by simp) (fun _ _ _ _ same => distinct l same) fun v hv => ?_
    obtain ⟨e, -, rfl⟩ := mem_image.1 (occurs l hl (sub hv))
    exact ⟨e, by simpa using hv, rfl⟩
  refine ⟨insert_nonempty _ _, fun l => {e | A l e ∈ common}, fun l hl => share.trans (count hl Subset.rfl).ge,
    fun v => ⟨#{u ∈ common | u = v}, ?_⟩⟩
  rw [← sum_pair (f := fun _ => #{u ∈ common | u = v}) two]
  exact sum_congr rfl fun l hl => (congrArg card (by ext; simp)).trans (count hl (filter_subset _ _))

theorem pr_hasTwins_le [NeZero n] (large : 2 * k ^ 2 ≤ n) {Overlap : Tuple n k → Tuple n k → Prop}
    (of_twins : ∀ a a', Injective a → Twins I a a' → Overlap a a') :
    (distinctTuples n m k).pr (HasTwins I) ≤ (distinctTuples n m k).pr fun A => ∃ i j, i ≠ j ∧ Overlap (A i) (A j) :=
  Law.pr_mono_support _ fun _ possible ⟨i, j, two, twins⟩ =>
    ⟨i, j, two, of_twins _ _ (injective_of_possible large possible i) twins⟩

/-- Consider a kind of overlap that all twins have, and that takes `#I` shared positions. Among `n ^ σ` tuples, it
occurs with probability `Θ(n ^ (2σ - #I))`. -/
theorem isTheta_overlap (one_le : 1 ≤ σ) (below : σ < #I / 2) (Overlap : ∀ n, Tuple n k → Tuple n k → Prop)
    (of_twins : ∀ n a a', Injective a → Twins I a a' → Overlap n a a')
    (shares : ∀ n a a', Injective a → Overlap n a a' → #I ≤ #(univ.image a ∩ univ.image a')) :
    (fun n : ℕ+ => (distinctTuples n (power n σ) k).pr fun A => ∃ i j, i ≠ j ∧ Overlap n (A i) (A j)) =Θ[atTop]
      fun n => (n : ℝ) ^ (2 * σ - #I) := by
  have two : 2 ≤ #I := (Nat.cast_le (α := ℝ)).1 (by push_cast; linarith)
  have large := tendsto_PNat_val_atTop_atTop.eventually
    ((eventually_le_pr_hasTwins one_le below).and (eventually_ge_atTop (2 * k ^ 2)))
  refine .symm ⟨.of_bound 64 ?_, .of_bound (coverConstant k #I * 2 ^ (#I - 2)) ?_⟩
  all_goals
    filter_upwards [large] with n ⟨twins, large⟩
    rw [Real.norm_of_nonneg (Law.pr_nonneg _ _), Real.norm_of_nonneg (by positivity)]
  · linarith [twins.trans (pr_hasTwins_le large (of_twins n))]
  calc _ ≤ (Positions.distinct.hypergraph n (power n σ) k).pr (HasCover #I 2 2) := by
        refine Law.pr_mono_support _ fun A possible ⟨i, j, two, overlap⟩ => ?_
        have distinct := injective_of_possible large possible
        exact ⟨{i, j}, isCover_pair distinct two (shares n _ _ (distinct i) overlap), by simp [card_pair two]⟩
    _ ≤ coverRate k #I n (power n σ) 2 ^ 2 := pr_hasCover_le _ two large 2 2
    _ ≤ coverConstant k #I * 2 ^ (#I - 2) * (n : ℝ) ^ (2 * σ - #I) := by
        rw [coverRate_sq, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (power_sq_div_le n.pos σ #I)
          (mul_nonneg (coverConstant_nonneg _ _) (pow_nonneg zero_le_two _))

/-- From the exponent `#I / 2` on, such an overlap occurs with probability `Ω(1)`. -/
theorem one_isBigO_overlap (pos : 0 < #I) (beyond : #I / 2 ≤ σ) (Overlap : ∀ n, Tuple n k → Tuple n k → Prop)
    (of_twins : ∀ n a a', Injective a → Twins I a a' → Overlap n a a') :
    (fun _ => (1 : ℝ)) =O[atTop]
      fun n : ℕ+ => (distinctTuples n (power n σ) k).pr fun A => ∃ i j, i ≠ j ∧ Overlap n (A i) (A j) := by
  refine .of_bound 128 ?_
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually
    ((eventually_const_le_pr_hasTwins pos beyond).and (eventually_ge_atTop (2 * k ^ 2)))] with n ⟨twins, large⟩
  rw [norm_one, Real.norm_of_nonneg (Law.pr_nonneg _ _)]
  linarith [twins.trans (pr_hasTwins_le large (of_twins n))]

theorem one_isBigO_repeatProb (pos : 0 < k) (beyond : k / 2 ≤ σ) : (fun _ => (1 : ℝ)) =O[atTop] repeatProb k σ :=
  one_isBigO_overlap (I := univ) (by rwa [card_fin]) (by rwa [card_fin]) (fun _ a a' => a = a')
    fun _ _ _ _ twins => funext fun e => twins.agree (mem_univ e)

theorem one_isBigO_overlapProb (pos : 0 < t) (t_le : t ≤ k) (beyond : t / 2 ≤ σ) :
    (fun _ => (1 : ℝ)) =O[atTop] overlapProb k t σ := by
  obtain ⟨I, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (t_le.trans (card_fin k).ge)
  exact one_isBigO_overlap pos beyond (fun _ a a' => #I ≤ #(univ.image a ∩ univ.image a'))
    fun _ _ _ distinct twins => twins.card_le distinct

/-! ## Comparing the labels of twins -/

theorem eventually_le_labelAdvantage (one_le : 1 ≤ σ) (below : σ < #I / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (P : Predicate k) (θ : ℝ), ActsAsParity P I θ →
      1 / 128 * θ ^ 2 * (n : ℝ) ^ (2 * σ - #I) ≤
        labelAdvantage (distinctTuples n (power n σ) k) P (deterministic (compareTwins I)) := by
  filter_upwards [eventually_le_pr_hasTwins one_le below, eventually_ge_atTop (2 * k ^ 2)]
    with n twins large _ P θ parity
  calc _ = θ ^ 2 / 2 * (1 / 64 * (n : ℝ) ^ (2 * σ - #I)) := by ring
    _ ≤ θ ^ 2 / 2 * (distinctTuples n (power n σ) k).pr (HasTwins I) := mul_le_mul_of_nonneg_left twins (by positivity)
    _ = _ := (labelAdvantage_compareTwins parity large).symm

end Tightness

open Tightness

/-! ## The statements -/

theorem chance_of_repeat : ChanceOfRepeat := by
  intro k σ one_le below
  unfold repeatProb
  simpa only [card_fin] using isTheta_overlap (I := (univ : Finset (Fin k))) one_le (by rwa [card_fin])
    (Overlap := fun _ a a' => a = a')
    (of_twins := fun n a a' _ twins => funext fun e => twins.agree (mem_univ e))
    (shares := fun n a a' distinct same => by rw [← same, inter_self, card_image_of_injective _ distinct])

theorem chance_of_overlap : ChanceOfOverlap := by
  intro k t σ t_le one_le below
  obtain ⟨I, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (t_le.trans (card_fin k).ge)
  exact isTheta_overlap one_le below
    (Overlap := fun _ a a' => #I ≤ #(univ.image a ∩ univ.image a'))
    (of_twins := fun n a a' distinct twins => twins.card_le distinct)
    (shares := fun _ _ _ _ share => share)

theorem compare_twins_is_efficient : CompareTwinsIsEfficient := by
  intro k I σ one_le
  obtain ⟨size, polynomial, circuits⟩ := polySize_compareTwins I (polyBounded_power (zero_le_one.trans one_le))
  obtain ⟨c, small⟩ := Shared.polyBounded_iff_eventually.1 polynomial
  exact ⟨efficient_compareTwins_of_length I _, c, small.mono fun n => (circuits n).mono⟩

/-- **Remark 9.5**, for sparse LPN. Here `I` consists of all entries, and `θ = 1 - 2η`. -/
theorem sparse_lpn_tight : SparseLpnTight := by
  intro k σ one_le below
  refine ⟨1 / 128, by norm_num, ?_⟩
  filter_upwards [eventually_le_labelAdvantage (I := (univ : Finset (Fin k))) one_le (by rwa [card_fin])]
    with n advantage _ η nonneg le_half
  simpa only [card_fin] using advantage _ _ (noisyXor_actsAsParity nonneg (by linarith))

/-- **Remark 9.5**, for a predicate that is `(t - 1)`-resilient but not `t`-resilient. Here `I` has `t` elements. -/
theorem local_functions_tight : LocalFunctionsTight := by
  intro k t P σ resilient not_more one_le below
  obtain ⟨I, θ, parity, nonzero, small, correlated⟩ :=
    exists_actsAsParity resilient.balanced fun immune => not_more (resilient_iff.2 ⟨resilient.balanced, immune⟩)
  obtain rfl : #I = t := by_contra fun smaller => correlated (resilient.mono (by omega)).correlationImmune
  refine ⟨I, 1 / 128 * θ ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_le_labelAdvantage one_le below] with n advantage _
  exact advantage _ _ parity

end SparseSearchToDecision
