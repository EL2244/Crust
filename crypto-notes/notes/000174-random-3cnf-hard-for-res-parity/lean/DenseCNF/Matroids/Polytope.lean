import DenseCNF.Matroids.Rank
/-!
# The polytope of a matroid

A point of the polytope can be moved in any direction that respects its tight constraints, until one more becomes tight.
The tight sets are closed under unions and intersections, so a maximal chain of them cuts the elements into parts.
-/
noncomputable section
namespace DenseCNF.Polytope
open Finset
variable {α : Type} (r : Finset α → ℕ) (y δ : α → ℝ)

/-- The weights `y` lie in the polytope of the rank function `r`. -/
structure Feasible : Prop where
  nonneg : ∀ e, 0 ≤ y e
  le_rank : ∀ A, ∑ e ∈ A, y e ≤ r A

def Tight (A : Finset α) : Prop := ∑ e ∈ A, y e = r A

/-- The direction `δ` preserves every constraint that `y` meets with equality. -/
structure Free : Prop where
  zero : ∀ e, y e = 0 → δ e = 0
  tight : ∀ A, Tight r y A → ∑ e ∈ A, δ e = 0

/-- The room that `y` leaves in each constraint. -/
def slack : α ⊕ Finset α → ℝ := Sum.elim y fun A => r A - ∑ e ∈ A, y e

/-- The number of constraints that are not tight. -/
def loose [Fintype α] : ℕ := #{k | slack r y k ≠ 0}

variable {r y δ}

/-- Moving in a free direction eventually makes another constraint tight. -/
theorem Feasible.move [Fintype α] (hy : Feasible r y) (free : Free r y δ) {e : α} (he : δ e ≠ 0) :
    ∃ s > (0 : ℝ), Feasible r (y + s • δ) ∧ loose r (y + s • δ) < loose r y := by
  let rate : α ⊕ Finset α → ℝ := Sum.elim (-δ) fun A => ∑ e ∈ A, δ e
  have moved (s : ℝ) (k) : slack r (y + s • δ) k = slack r y k - s * rate k := by
    cases k <;> simp [slack, rate, sum_add_distrib, mul_sum, sub_sub]
  have feasible_iff {y : α → ℝ} : Feasible r y ↔ ∀ k, 0 ≤ slack r y k := by
    simpa [slack] using ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  have stays : ∀ k, slack r y k = 0 → rate k = 0 := by
    rintro (e | A) h
    exacts [neg_eq_zero.2 (free.zero e h), free.tight A (sub_eq_zero.1 h).symm]
  -- The constraint `k` is the first to be met.
  obtain ⟨k, hk, first⟩ := exists_min_image {k | 0 < rate k} (fun k => slack r y k / rate k) <|
    he.lt_or_gt.elim (fun h => ⟨.inl e, by simpa [rate] using h⟩) fun h => ⟨.inr {e}, by simpa [rate] using h⟩
  simp only [mem_filter, mem_univ, true_and] at hk first
  have room : slack r y k ≠ 0 := fun h => hk.ne' (stays k h)
  have pos := div_pos ((feasible_iff.1 hy k).lt_of_ne' room) hk
  refine ⟨_, pos, feasible_iff.2 fun j => ?_, card_lt_card ⟨fun j => ?_, fun sub => ?_⟩⟩
  · rw [moved, sub_nonneg]
    obtain h | h := lt_or_ge 0 (rate j)
    exacts [(le_div_iff₀ h).1 (first j h), (mul_nonpos_of_nonneg_of_nonpos pos.le h).trans (feasible_iff.1 hy j)]
  · simp only [mem_filter, mem_univ, true_and, moved]
    exact mt fun h => by simp [h, stays j h]
  · simpa [moved, hk.ne'] using sub (mem_filter.2 ⟨mem_univ k, room⟩)

variable [DecidableEq α] {A B : Finset α}

theorem Feasible.tight_union_inter (hy : Feasible r y) (hr : IsRank r) (hA : Tight r y A) (hB : Tight r y B) :
    Tight r y (A ∪ B) ∧ Tight r y (A ∩ B) := by
  have : (r (A ∪ B) + r (A ∩ B) : ℝ) ≤ r A + r B := mod_cast hr.submodular A B
  unfold Tight at *
  constructor <;> linarith [sum_union_inter (s₁ := A) (s₂ := B) (f := y), hy.le_rank (A ∪ B), hy.le_rank (A ∩ B)]

variable [Fintype α]

open Classical in
variable (r y) in
/-- The elements that lie in every tight set that contains `e`. -/
def hull (e : α) : Finset α := {e' | ∀ A, Tight r y A → e ∈ A → e' ∈ A}

theorem mem_hull {e e' : α} : e' ∈ hull r y e ↔ ∀ A, Tight r y A → e ∈ A → e' ∈ A := by simp [hull]

theorem self_mem_hull (e : α) : e ∈ hull r y e := mem_hull.2 fun _ _ h => h

theorem hull_subset_hull {e e' : α} (h : e' ∈ hull r y e) : hull r y e' ⊆ hull r y e :=
  fun _ h' => mem_hull.2 fun A hA he => mem_hull.1 h' A hA (mem_hull.1 h A hA he)

theorem Feasible.tight_hull (hy : Feasible r y) (hr : IsRank r) {e : α} (hA : Tight r y A) (he : e ∈ A) :
    Tight r y (hull r y e) := by
  classical
  obtain ⟨B, hB, least⟩ := exists_min_image {B | Tight r y B ∧ e ∈ B} card ⟨A, by simp [hA, he]⟩
  simp only [mem_filter, mem_univ, true_and] at hB least
  suffices hull r y e = B from this ▸ hB.1
  refine subset_antisymm (fun _ h => mem_hull.1 h B hB.1 hB.2) fun _ h => mem_hull.2 fun C hC he => ?_
  exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left
    (least _ ⟨(hy.tight_union_inter hr hB.1 hC).2, mem_inter.2 ⟨hB.2, he⟩⟩)) h

/-- The sets of elements can be numbered so that subsets come first. -/
private theorem exists_numbering : ∃ (n : ℕ) (code : Finset α → Fin (n + 1)), code.Injective ∧ Monotone code := by
  let _ : Fintype (LinearExtension (Finset α)) := inferInstanceAs (Fintype (Finset α))
  let index := (monoEquivOfFin (LinearExtension (Finset α)) rfl).symm
  have increasing := Fin.strictMono_castSucc.comp index.strictMono
  exact ⟨_, _ ∘ toLinearExtension, increasing.injective.comp fun _ _ => id,
    increasing.monotone.comp toLinearExtension.mono⟩

/-- **The parts** between the members of a maximal chain of tight sets. Every tight set is a union of parts. -/
theorem Feasible.exists_parts (hy : Feasible r y) (hr : IsRank r) : ∃ (n : ℕ) (part : α → Fin (n + 1)),
    (∀ e, Tight r y {e' | part e' < part e}) ∧ ∀ A, Tight r y A → ∀ e ∈ A, ∀ e', part e' = part e → e' ∈ A := by
  obtain ⟨n, code, injective, mono⟩ := exists_numbering (α := α)
  refine ⟨n, fun e => code (hull r y e), fun e => ?_,
    fun A hA e he e' same => mem_hull.1 (injective same ▸ self_mem_hull e') A hA he⟩
  set below : Finset α := {e' | code (hull r y e') < code (hull r y e)}
  have union : below = below.sup (hull r y) := by
    refine subset_antisymm (fun f hf => le_sup (f := hull r y) hf (self_mem_hull f)) (Finset.sup_le fun f hf g hg => ?_)
    exact mem_filter.2 ⟨mem_univ g, (mono (hull_subset_hull hg)).trans_lt (mem_filter.1 hf).2⟩
  rw [union]
  refine sup_induction (by simp [Tight, hr.empty]) (fun A hA B hB => (hy.tight_union_inter hr hA hB).1) fun f hf => ?_
  have : e ∉ hull r y f := fun h => (mono (hull_subset_hull h)).not_gt (mem_filter.1 hf).2
  simp only [mem_hull, not_forall] at this
  obtain ⟨A, hA, hf, -⟩ := this
  exact hy.tight_hull hr hA hf

end DenseCNF.Polytope
