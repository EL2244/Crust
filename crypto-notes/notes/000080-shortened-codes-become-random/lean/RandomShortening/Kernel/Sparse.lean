import Shared.Algebra.Hamming
import Shared.Probability.Basic
import RandomShortening.Basic.Subspaces

/-!
# Sparse relations give short descriptions

Let `u` be the rows of a run, and let `Φ` be a subspace that is only a few dimensions larger than their span. We want to
describe every list entry in `Φ` as a short sum of the rows. The extra dimensions get in the way. But if the relations
between any few list entries and the rows are sparse, then this can be done modulo one small subspace. This is the second
step in the proof of Lemma 8.4.
-/

noncomputable section

namespace RandomShortening.Kernel

open Classical Finset Module Submodule

variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- The rows that take part in some combination that falls into `Y`. -/
def involved (u : ι → V) (Y : Submodule F V) : Finset ι := {i | ∃ s : ι → F, ∑ j, s j • u j ∈ Y ∧ s i ≠ 0}

theorem mem_involved {u : ι → V} {Y : Submodule F V} {i : ι} :
    i ∈ involved u Y ↔ ∃ s : ι → F, ∑ j, s j • u j ∈ Y ∧ s i ≠ 0 := by simp [involved]

theorem involved_mono {u : ι → V} {Y Y' : Submodule F V} (le : Y ≤ Y') : involved u Y ⊆ involved u Y' := fun _ hi =>
  mem_involved.2 ((mem_involved.1 hi).imp fun _ h => ⟨le h.1, h.2⟩)

/-- A vector in the span of `Y` and the rows needs, modulo `Y` and the rows involved with `Y`, only as many rows as it
newly involves. -/
theorem exists_short_sum {u : ι → V} {Y Y' : Submodule F V} {x : V} (le : Y ≤ Y') (hx : x ∈ Y')
    (mem : x ∈ Y ⊔ rowSpan F u) :
    ∃ s : ι → F, hammingNorm s + #(involved u Y) ≤ #(involved u Y') ∧
      ∑ i, s i • u i - x ∈ Y ⊔ span F ((involved u Y).image u : Set V) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 mem
  obtain ⟨s, rfl⟩ := (mem_span_range_iff_exists_fun F).1 hz
  have relation : ∑ i, s i • u i ∈ Y' := by simpa using sub_mem hx (le hy)
  refine ⟨fun i => if i ∈ involved u Y then 0 else s i, ?_, ?_⟩
  · rw [← card_sdiff_add_card_eq_card (involved_mono le)]
    refine Nat.add_le_add_right (hammingNorm_le_card fun i hi => ?_) _
    split_ifs with old
    · rfl
    · exact by_contra fun used => hi (mem_sdiff.2 ⟨mem_involved.2 ⟨s, relation, used⟩, old⟩)
  · rw [add_comm y, ← sub_sub, ← sum_sub_distrib]
    refine sub_mem (mem_sup_right (sum_mem fun i _ => ?_)) (mem_sup_left hy)
    by_cases old : i ∈ involved u Y
    · have : u i ∈ span F ((involved u Y).image u : Set V) := subset_span (mem_coe.2 (mem_image_of_mem u old))
      exact sub_mem (smul_mem _ _ this) (smul_mem _ _ this)
    · simp [old]

/-- Modulo `Θ₀`, any `t` entries of the list `R` involve few rows: about `10 * cost x` for the entry `x`. -/
def Sparse (Θ₀ : Submodule F V) (R : Finset V) (cost : V → ℕ) (t : ℕ) (u : ι → V) : Prop :=
  ∀ X ⊆ R, #X ≤ t → #(involved u (Θ₀ ⊔ span F (X : Set V))) ≤ 10 * (∑ x ∈ X, cost x + 1)

/-- Every linear space has a vector whose weight is at least half the size of the support of the space. -/
theorem exists_heavy_relation [Finite F] (u : ι → V) (Y : Submodule F V) :
    ∃ s : ι → F, ∑ i, s i • u i ∈ Y ∧ #(involved u Y) ≤ 2 * hammingNorm s := by
  obtain ⟨S, mem⟩ : ∃ S : Submodule F (ι → F), ∀ s, s ∈ S ↔ ∑ i, s i • u i ∈ Y :=
    ⟨Y.comap (Fintype.linearCombination F u), fun _ => Iff.rfl⟩
  have half (i : ι) (hi : i ∈ involved u Y) : 1 / 2 ≤ (unif S).pr fun s => s.1 i ≠ 0 := by
    obtain ⟨s₀, relation, used⟩ := mem_involved.1 hi
    have : (unif S).pr (fun s => ¬s.1 i ≠ 0) ≤ (unif S).pr fun s => s.1 i ≠ 0 :=
      (Law.pr_mono _ fun s zero => by simpa [not_not.1 zero] using used).trans_eq
        (pr_unif_comp (law_add_left (⟨s₀, (mem _).2 relation⟩ : S)) fun s => s.1 i ≠ 0)
    rw [Law.pr_not] at this
    linarith
  obtain ⟨s, heavy⟩ := (unif S).exists_ex_le fun s => (#{i | s.1 i ≠ 0} : ℝ)
  rw [Law.ex_card_filter _ _ fun i (s : S) => s.1 i ≠ 0] at heavy
  have : #(involved u Y) • (1 / 2 : ℝ) ≤ hammingNorm s.1 := (card_nsmul_le_sum _ _ _ half).trans <|
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Law.pr_nonneg ..).trans heavy
  rw [nsmul_eq_mul] at this
  exact ⟨s, (mem _).1 s.2, by exact_mod_cast (by linarith : (#(involved u Y) : ℝ) ≤ 2 * hammingNorm s.1)⟩

variable [FiniteDimensional F V]

theorem finrank_sup_span_le (Y : Submodule F V) (X : Finset V) :
    finrank F (Y ⊔ span F (X : Set V) : Submodule F V) ≤ finrank F Y + #X :=
  (finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_left (finrank_span_finset_le_card X) _)

/-- Modulo one small subspace, every list entry in `Φ` is a short sum of the rows. -/
theorem Sparse.exists_short_sums {Θ₀ Φ : Submodule F V} {R : Finset V} {cost : V → ℕ} {D e : ℕ} {u : ι → V}
    (sparse : Sparse Θ₀ R cost (D * e + 11) u) (costs : ∀ x, 1 ≤ cost x ∧ 11 * cost x < D)
    (inside : Θ₀ ⊔ rowSpan F u ≤ Φ) (tight : finrank F Φ ≤ finrank F (rowSpan F u) + e) :
    ∃ Θ, Θ₀ ≤ Θ ∧ finrank F Θ ≤ finrank F Θ₀ + 11 * (D * e + 11) ∧
      ∀ x ∈ R, x ∈ Φ → ∃ s : ι → F, hammingNorm s ≤ 11 * cost x ∧ ∑ i, s i • u i - x ∈ Θ := by
  let Y (X : Finset V) : Submodule F V := Θ₀ ⊔ span F (X : Set V)
  let rank (X : Finset V) : ℕ := finrank F (Y X ⊔ rowSpan F u : Submodule F V)
  -- Choose entries that use up the extra dimensions, and that involve as many rows as possible for their cost.
  obtain ⟨X, hX, best⟩ := exists_max_image {X ∈ R.powerset | #X ≤ D * e + 11 ∧ ∀ x ∈ X, x ∈ Φ}
    (fun X => ((#(involved u (Y X)) + D * rank X : ℕ) : ℤ) - (11 * ∑ x ∈ X, cost x : ℕ)) ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hX best
  obtain ⟨listed, few, within⟩ := hX
  have rows : #(involved u (Y X)) ≤ 10 * (∑ x ∈ X, cost x + 1) := sparse X listed few
  -- By sparseness they do not pay for themselves, so there are few of them.
  have cheap : ∑ x ∈ X, cost x ≤ D * e + 10 := by
    have upper : rank X ≤ finrank F Φ :=
      finrank_mono (sup_le (sup_le (le_sup_left.trans inside) (span_le.2 within)) (le_sup_right.trans inside))
    have lower : finrank F (rowSpan F u) ≤ rank ∅ := finrank_mono le_sup_right
    have gain := Nat.mul_add D (rank ∅) e ▸ Nat.mul_le_mul_left D (by omega : rank X ≤ rank ∅ + e)
    have := best ∅ (by simp)
    rw [sum_empty] at this
    omega
  have card : #X ≤ ∑ x ∈ X, cost x := by simpa using card_nsmul_le_sum X cost 1 fun x _ => (costs x).1
  refine ⟨Y X ⊔ span F ((involved u (Y X)).image u : Set V), le_sup_left.trans le_sup_left, ?_, fun x hR hΦ => ?_⟩
  · have := finrank_sup_span_le (Y X) ((involved u (Y X)).image u)
    have : finrank F (Y X) ≤ _ := finrank_sup_span_le Θ₀ X
    have := card_image_le (s := involved u (Y X)) (f := u)
    omega
  by_cases old : x ∈ X
  · exact ⟨0, by simp, sub_mem (by simp) (mem_sup_left (mem_sup_right (subset_span old)))⟩
  -- One more entry can neither add a dimension nor involve many more rows.
  have le : Y X ≤ Y (insert x X) := sup_le_sup_left (span_mono (coe_subset.2 (subset_insert x X))) _
  have new : x ∈ Y (insert x X) := mem_sup_right (subset_span (by simp))
  have worse := best (insert x X)
    ⟨insert_subset hR listed, (card_insert_le ..).trans (by omega), by simpa [hΦ] using within⟩
  rw [sum_insert old] at worse
  have more : #(involved u (Y X)) ≤ #(involved u (Y (insert x X))) := card_le_card (involved_mono le)
  have same : Y X ⊔ rowSpan F u = Y (insert x X) ⊔ rowSpan F u := by
    refine eq_of_le_of_finrank_le (sup_le_sup_right le _) (not_lt.1 fun (larger : rank X < rank (insert x X)) => ?_)
    have := Nat.mul_succ D (rank X) ▸ Nat.mul_le_mul_left D larger
    have := costs x
    omega
  obtain ⟨s, short, sum⟩ := exists_short_sum (u := u) le new (same ▸ mem_sup_left new)
  rw [show rank (insert x X) = rank X by simp only [rank]; rw [same]] at worse
  exact ⟨s, by omega, sum⟩

end RandomShortening.Kernel
