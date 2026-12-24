import Shared.Probability.Measure.Series
/-! # The total weight of a set -/
noncomputable section
namespace LatticeGap

variable {α β : Type} {g g' : α → ℝ} {X Y : Set α}

/-- The sum of `g` over the set `X`. -/
def sumOn (g : α → ℝ) (X : Set α) : ℝ := ∑' a : X, g a

/-- Nonnegative weights with a finite sum. -/
structure IsWeight (g : α → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ g a
  summable : Summable g

@[simp] theorem sumOn_univ : sumOn g Set.univ = ∑' a, g a := tsum_univ g

@[simp] theorem sumOn_singleton (a : α) : sumOn g {a} = g a := tsum_singleton a g

theorem sumOn_eq_tsum_ite [DecidablePred (· ∈ X)] : sumOn g X = ∑' a, if a ∈ X then g a else 0 :=
  (tsum_subtype X g).trans (tsum_congr fun a => X.indicator_apply g a)

namespace IsWeight
variable (hg : IsWeight g)
include hg

theorem of_le (nonneg : ∀ a, 0 ≤ g' a) (le : ∀ a, g' a ≤ g a) : IsWeight g' :=
  ⟨nonneg, .of_nonneg_of_le nonneg le hg.summable⟩

theorem sumOn_nonneg (X : Set α) : 0 ≤ sumOn g X := tsum_nonneg fun a => hg.nonneg a

open Classical in
theorem hasSum_sumOn (X : Set α) : HasSum (fun a => if a ∈ X then g a else 0) (sumOn g X) :=
  (hg.summable.ite (· ∈ X)).hasSum.congr_value sumOn_eq_tsum_ite.symm

theorem mono (h : X ⊆ Y) : sumOn g X ≤ sumOn g Y :=
  tsum_comp_le_tsum_of_inj (hg.summable.subtype (· ∈ Y)) (fun a => hg.nonneg a.val) (Set.inclusion_injective h)

/-- Comparing two sums term by term. -/
theorem sumOn_le_mul (hg' : IsWeight g') {c : ℝ} (hc : 0 ≤ c) (h : ∀ a ∈ X, a ∈ Y ∧ g a ≤ c * g' a) :
    sumOn g X ≤ c * sumOn g' Y :=
  (hasSum_le (fun a : X => (h a a.2).2) (hg.summable.subtype _).hasSum
    ((hg'.summable.subtype _).hasSum.mul_left c)).trans (mul_le_mul_of_nonneg_left (hg'.mono fun a ha => (h a ha).1) hc)

theorem le_tsum (X : Set α) : sumOn g X ≤ ∑' a, g a := hg.summable.tsum_subtype_le g X hg.nonneg

theorem inter_add_diff (X Y : Set α) : sumOn g (X ∩ Y) + sumOn g (X \ Y) = sumOn g X :=
  (Summable.tsum_union_disjoint Set.disjoint_sdiff_inter.symm (hg.summable.subtype _)
    (hg.summable.subtype _)).symm.trans (congrArg (sumOn g) (Set.inter_union_sdiff X Y))

/-- The classes of a partition weigh as much as their union. -/
theorem sum_classes_eq (key : α → β) (t : Finset β) (X : Set α) :
    ∑ b ∈ t, sumOn g {a ∈ X | key a = b} = sumOn g {a ∈ X | key a ∈ t} :=
  (Summable.tsum_finset_bUnion_disjoint (t := fun b => {a ∈ X | key a = b})
    (fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h h' => ne (h.2.symm.trans h'.2))
    fun _ _ => hg.summable.subtype _).symm.trans (congrArg (sumOn g) (by ext; simp [and_comm]))

/-- To bound a sum, it is enough to bound it on any finitely many classes of a partition. -/
theorem le_of_classes (key : α → β) {C : ℝ}
    (h : ∀ t : Finset β, (∀ b ∈ t, ∃ a ∈ X, key a = b) → ∑ b ∈ t, sumOn g {a ∈ X | key a = b} ≤ C) :
    sumOn g X ≤ C := by
  classical
  refine Real.tsum_le_of_sum_le (fun a => hg.nonneg a) fun s =>
    le_trans ?_ (h (s.image fun a => key a.val) (Finset.forall_mem_image.2 fun a _ => ⟨a, a.2, rfl⟩))
  rw [hg.sum_classes_eq, ← Finset.sum_image (f := g) Subtype.val_injective.injOn, ← Finset.tsum_subtype']
  exact hg.mono (Finset.forall_mem_image.2 fun a ha => ⟨a.2, Finset.mem_image_of_mem _ ha⟩)

end IsWeight

/-- A product of sums is a sum over tuples. -/
theorem hasSum_tuples {μ : Type} [Fintype μ] {f : μ → α → ℝ} {s : μ → ℝ} (h : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun Y : μ → α => ∏ i, f i (Y i)) (∏ i, s i) := by
  have finite : ∀ (m : ℕ) (f : Fin m → α → ℝ) (s : Fin m → ℝ), (∀ i, HasSum (f i) (s i)) →
      HasSum (fun Y : Fin m → α => ∏ i, f i (Y i)) (∏ i, s i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro f s h
      rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
      exact ((h 0).mul_real (ih _ _ fun i => h i.succ)).congr_fun fun p => by simp [Fin.prod_univ_succ]
  let e := (Fintype.equivFin μ).symm
  rw [← (e.arrowCongr (.refl α)).hasSum_iff, ← e.prod_comp]
  exact (finite _ _ _ fun i => h (e i)).congr_fun fun Y => (e.prod_comp _).symm.trans (by simp)

theorem IsWeight.tuples (hg : IsWeight g) (μ : Type) [Fintype μ] : IsWeight fun Y : μ → α => ∏ i, g (Y i) :=
  ⟨fun _ => Finset.prod_nonneg fun _ _ => hg.nonneg _, (hasSum_tuples fun _ : μ => hg.summable.hasSum).summable⟩

theorem IsWeight.tsum_tuples (hg : IsWeight g) (μ : Type) [Fintype μ] :
    ∑' Y : μ → α, ∏ i, g (Y i) = (∑' a, g a) ^ Fintype.card μ :=
  (hasSum_tuples fun _ : μ => hg.summable.hasSum).tsum_eq.trans (Finset.prod_const _)

end LatticeGap
