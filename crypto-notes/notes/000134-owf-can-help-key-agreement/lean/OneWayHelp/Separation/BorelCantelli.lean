import OneWayHelp.Definitions.Standard
import Shared.Probability.Events
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Sums

/-!
# Properties that most oracles have

The paper draws infinite oracles at random and applies the Borel–Cantelli lemma. We need only that suitable oracles
exist. For that, compactness is enough, and all the probability stays finite.

The oracles are the points of a compact space `Ω`, and the laws `ρ a` draw larger and larger finite parts of them. A
property of the whole oracles follows from closed conditions at the levels `n = 0, 1, 2, …`, whose probabilities of
failure have a small sum. Any finitely many of these conditions can be met, and so all of them can.
-/

noncomputable section
namespace OneWayHelp
open Shared Filter

variable {α ι Ω : Type} [Preorder α] [TopologicalSpace Ω] {ρ : α → Law Ω} {P P' : Ω → Prop} {c c' : ℝ}

/-- `P` holds except with probability `c`. -/
def HoldsExcept (ρ : α → Law Ω) (c : ℝ) (P : Ω → Prop) : Prop :=
  ∃ Good : ℕ → Ω → Prop,
    (∀ n, IsClosed {ω | Good n ω}) ∧
    (∀ n : ℕ, ∀ᶠ a in atTop, (ρ a).pr (¬Good n ·) ≤ c / (n + 2) ^ 2) ∧
    ∀ ω, (∀ n, Good n ω) → P ω

/-- A countable type can be exhausted one element at a time. -/
theorem exists_exhaustion (ι : Type) [Countable ι] :
    ∃ F : ℕ → Finset ι, (∀ n, (F n).card ≤ n) ∧ ∀ i, ∀ᶠ n in atTop, i ∈ F n := by
  obtain ⟨rank, injective⟩ := exists_injective_nat ι
  refine ⟨fun n => (Finset.range n).preimage rank injective.injOn, fun n => ?_, fun i => ?_⟩
  · exact (Finset.card_le_card_of_injOn rank (fun _ => Finset.mem_preimage.1) injective.injOn).trans_eq
      (Finset.card_range n)
  · simpa only [Finset.mem_preimage, Finset.mem_range] using eventually_gt_atTop (rank i)

/-- Success with probability `poly(n) / 2ⁿ` is too little to violate security. -/
theorem not_violated_of_le {success : ℕ → ℝ} {p : ℕ → ℕ} (poly : PolyBounded p)
    (h : ∀ᶠ n in atTop, success n ≤ p n / 2 ^ n) (d : ℕ) : ¬Security.ordinary.Violated success d := by
  have small : ∀ᶠ n in atTop, p n * n ^ d < 2 ^ n := by growth
  refine not_frequently.2 ?_
  filter_upwards [h, small, eventually_gt_atTop 0] with n le lt pos
  refine not_le.2 (le.trans_lt ?_)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast lt

namespace HoldsExcept

theorem imp (h : HoldsExcept ρ c P) (imp : ∀ ω, P ω → P' ω) : HoldsExcept ρ c P' :=
  let ⟨Good, closed, rare, enough⟩ := h
  ⟨Good, closed, rare, fun ω good => imp ω (enough ω good)⟩

theorem and (h : HoldsExcept ρ c P) (h' : HoldsExcept ρ c' P') : HoldsExcept ρ (c + c') fun ω => P ω ∧ P' ω := by
  obtain ⟨Good, closed, rare, enough⟩ := h
  obtain ⟨Good', closed', rare', enough'⟩ := h'
  refine ⟨fun n ω => Good n ω ∧ Good' n ω, fun n => (closed n).inter (closed' n),
    fun n => ((rare n).and (rare' n)).mono fun a h => ?_,
    fun ω h => ⟨enough ω fun n => (h n).1, enough' ω fun n => (h n).2⟩⟩
  rw [add_div]
  exact ((ρ a).pr_le_add fun _ => not_and_or.1).trans (add_le_add h.1 h.2)

/-- Some oracles have the property. -/
protected theorem «exists» [CompactSpace Ω] [Nonempty α] [IsDirectedOrder α] (h : HoldsExcept ρ c P)
    (hc : c ∈ Set.Ico 0 1) : ∃ ω, P ω := by
  obtain ⟨Good, closed, rare, enough⟩ := h
  refine (CompactSpace.iInter_nonempty closed fun F => ?_).imp fun ω good => enough ω (Set.mem_iInter.1 good)
  obtain ⟨a, ha⟩ := ((eventually_all_finset F).2 fun n _ => rare n).exists
  have total : ∑ n ∈ F, (((n : ℝ) + 2) ^ 2)⁻¹ ≤ 1 := by
    simpa using Real.sum_inv_sq_le_inv (s := F.map (addRightEmbedding 2)) one_pos
      (Finset.forall_mem_map.2 fun n _ => Nat.le_add_left 2 n)
  obtain ⟨ω, -, good⟩ := (ρ a).exists_not_of_pr_lt_one (E := fun ω => ∃ n ∈ F, ¬Good n ω) <|
    calc _ ≤ ∑ n ∈ F, c / ((n : ℝ) + 2) ^ 2 := ((ρ a).pr_exists_mem_le _ _).trans (Finset.sum_le_sum ha)
      _ ≤ c := by simpa only [div_eq_mul_inv, Finset.mul_sum] using mul_le_of_le_one_right hc.1 total
      _ < 1 := hc.2
  exact ⟨ω, by simpa using good⟩

/-- The level `n` may consist of up to `n` conditions. -/
theorem of_levels (F : ℕ → Finset ι) (few : ∀ n, (F n).card ≤ n) (C : ℕ → ι → Ω → Prop)
    (closed : ∀ n i, IsClosed {ω | C n i ω})
    (rare : ∀ n, ∀ i ∈ F n, ∀ᶠ a in atTop, (ρ a).pr (¬C n i ·) ≤ 1 / (4 * ((n : ℝ) + 2) ^ 3)) :
    HoldsExcept ρ (1 / 4) fun ω => ∀ n, ∀ i ∈ F n, C n i ω := by
  refine ⟨fun n ω => ∀ i ∈ F n, C n i ω, fun n => ?_, fun n => ?_, fun _ h => h⟩
  · simpa only [Set.ofPred_forall] using isClosed_iInter fun i => isClosed_iInter fun _ : i ∈ F n => closed n i
  · filter_upwards [(eventually_all_finset (F n)).2 (rare n)] with a h
    have card : ((F n).card : ℝ) ≤ n + 2 := mod_cast (few n).trans (Nat.le_add_right n 2)
    simp only [not_forall, exists_prop]
    refine ((ρ a).pr_exists_mem_le_card_mul (F n) h).trans
      ((mul_le_mul_of_nonneg_right card (by positivity)).trans_eq ?_)
    field_simp

/-- The same when each condition belongs to one level. -/
theorem of_family (level : ι → ℕ) (few : ∀ n, ∃ F : Finset ι, F.card ≤ n ∧ ∀ i, level i = n → i ∈ F)
    {C : ι → Ω → Prop} (closed : ∀ i, IsClosed {ω | C i ω})
    (rare : ∀ i, ∀ᶠ a in atTop, (ρ a).pr (¬C i ·) ≤ 1 / (4 * ((level i : ℝ) + 2) ^ 3)) :
    HoldsExcept ρ (1 / 4) fun ω => ∀ i, C i ω := by
  choose F card mem using few
  exact (of_levels (fun n => (F n).filter (level · = n)) (fun n => (Finset.card_filter_le ..).trans (card n))
    (fun _ => C) (fun _ => closed) fun n i hi => (Finset.mem_filter.1 hi).2 ▸ rare i).imp fun ω h i =>
      h (level i) i (Finset.mem_filter.2 ⟨mem _ i rfl, rfl⟩)

/-- If each of countably many adversaries succeeds with probability `poly(n) / 2ⁿ` on average over the oracles, then for
most oracles all of them have negligible success. -/
theorem negligible [Countable ι] (success : ι → ℕ → Ω → ℝ) (nonneg : ∀ i n ω, 0 ≤ success i n ω)
    (continuous : ∀ i n, Continuous (success i n))
    (small : ∀ i, ∃ p, PolyBounded p ∧ ∀ n, ∀ᶠ a in atTop, (ρ a).ex (success i n) ≤ (p n + 1) / 2 ^ n) :
    HoldsExcept ρ (1 / 4) fun ω => ∀ i d, ¬Security.ordinary.Violated (success i · ω) d := by
  choose p poly small using small
  obtain ⟨F, few, reached⟩ := exists_exhaustion ι
  let bound (i : ι) (n : ℕ) : ℕ := 4 * (n + 2) ^ 3 * (p i n + 1)
  refine (of_levels F few (fun n i ω => success i n ω ≤ bound i n / 2 ^ n)
    (fun n i => isClosed_le (continuous i n) continuous_const) fun n i _ => (small i n).mono fun a h => ?_).imp
      fun ω h i => not_violated_of_le (p := bound i) ?_ ((reached i).mono fun n => h n i)
  · simp only [not_le]
    refine ((ρ a).pr_gt_le (nonneg i n) (by positivity)).trans
      ((div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_)
    simp only [bound]
    push_cast
    field_simp
  · have := poly i
    simp only [bound]
    fun_prop

end HoldsExcept
end OneWayHelp
