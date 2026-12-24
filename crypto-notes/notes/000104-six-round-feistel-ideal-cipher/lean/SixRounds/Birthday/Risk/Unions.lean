import Shared.Complexity.Math.Counting
import Shared.Probability.Basic

/-!
# Union bounds, for sizes and for probabilities

These forms take bounds on the parts and give a bound on whatever the parts cover, so that they can be nested.
-/

noncomputable section
namespace SixRounds.Birthday

variable {α β Ω : Type} [Finite α] {S A B : Set α} {k l : ℕ}

theorem ncard_le_add (hA : A.ncard ≤ k) (hB : B.ncard ≤ l) (cover : S ⊆ A ∪ B) : S.ncard ≤ k + l := by
  grw [Set.ncard_le_ncard cover, Set.ncard_union_le, hA, hB]

theorem add_le_ncard (hA : A ⊆ S) (hB : B ⊆ S \ A) : A.ncard + B.ncard ≤ S.ncard := by
  grw [Set.ncard_le_ncard hB, add_comm, Set.ncard_sdiff_add_ncard_of_subset hA]

theorem ncard_le_of_image {T : Set β} (f : α → β) (hS : S.ncard ≤ k) (cover : T ⊆ f '' S) : T.ncard ≤ k := by
  grw [Set.ncard_le_ncard cover, Set.ncard_image_le S.toFinite, hS]

theorem ncard_le_mul [Finite β] {T : Set β} (R : α → Set β) (hS : S.ncard ≤ k) (cover : ∀ b ∈ T, ∃ a ∈ S, b ∈ R a)
    (each : ∀ a ∈ S, (R a).ncard ≤ l) : T.ncard ≤ k * l := by
  grw [← hS, ← Complexity.ncard_biUnion_le_mul S.toFinite each]
  exact Set.ncard_mono fun b hb => by simpa using cover b hb

theorem ncard_levels_le {n : ℕ} {R : ℕ → Set α} (each : ∀ j, (R j).ncard ≤ l) : {a | ∃ j < n, a ∈ R j}.ncard ≤ n * l :=
  ncard_le_mul (S := .univ) (fun j : Fin n => R j) (by simp) (fun _ ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, trivial, h⟩) fun j _ => each j

variable {μ : Law Ω} {E : Ω → Prop} {x : ℝ}

theorem ex_ncard_le (R : α → Ω → Prop) (hS : S.ncard ≤ k) (hx : 0 ≤ x) (h : ∀ a ∈ S, μ.pr (R a) ≤ x) :
    (μ.ex fun ω => {a ∈ S | R a ω}.ncard) ≤ k * x := by
  classical
  lift S to Finset α using S.toFinite
  simp only [Finset.mem_coe, ← Finset.coe_filter, Set.ncard_coe_finset, Law.ex_card_filter] at hS ⊢
  grw [Finset.sum_le_card_nsmul _ _ _ h, nsmul_eq_mul, hS]

theorem pr_le_mul (R : α → Ω → Prop) (hS : S.ncard ≤ k) (hx : 0 ≤ x) (cover : ∀ ω ∈ μ.support, E ω → ∃ a ∈ S, R a ω)
    (h : ∀ a ∈ S, μ.pr (R a) ≤ x) : μ.pr E ≤ k * x := by
  lift S to Finset α using S.toFinite
  grw [← hS, Set.ncard_coe_finset]
  exact (μ.pr_mono_support cover).trans (μ.pr_exists_mem_le_card_mul S h)

theorem pr_le_sum (I : Finset β) {R : β → Ω → Prop} {x : β → ℝ} (h : ∀ i, μ.pr (R i) ≤ x i) :
    (μ.pr fun ω => ∃ i ∈ I, R i ω) ≤ ∑ i ∈ I, x i := (μ.pr_exists_mem_le I R).trans (Finset.sum_le_sum fun i _ => h i)

/-- To bound the probability of an event, one may fix an outcome in which it occurs. -/
theorem pr_le_of_witness (hx : 0 ≤ x) (h : ∀ ω ∈ μ.support, E ω → μ.pr E ≤ x) : μ.pr E ≤ x := by
  by_contra hn
  exact hn ((Law.pr_eq_zero_iff.2 fun ω hω hE => hn (h ω hω hE)).trans_le hx)

end SixRounds.Birthday
