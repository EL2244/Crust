import Shared.Probability.Coupling
import Shared.Probability.Basic

/-! # Drawing exactly, or giving up

Uniform coins cannot give an arbitrary law. But if every probability is rounded down, and the coins that are left over mean
"stop", then whatever is drawn can be regarded as an exact sample. -/

noncomputable section
namespace EKEX
open Function
variable {α : Type}

/-- The coins `Ω` draw no value more often than `μ` does, and seldom stop. -/
theorem exists_rounded_down (μ : Law α) (s : Finset α) (Ω : Type) [Finite Ω] [Nonempty Ω] :
    ∃ f : Ω → Option α, (∀ ω a, f ω = some a → a ∈ s) ∧
      (∀ φ : α → ℝ, (∀ a, 0 ≤ φ a) → (law f).ex (·.elim 0 φ) ≤ μ.ex φ) ∧
      (law f).pr (· = none) ≤ μ.pr (· ∉ s) + s.card / Nat.card Ω := by
  classical
  have := Fintype.ofFinite Ω
  rw [Nat.card_eq_fintype_card]
  have N0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  let k (a : α) : ℕ := ⌊μ.mass a * Fintype.card Ω⌋₊
  have below (a : α) : (k a : ℝ) ≤ μ.mass a * Fintype.card Ω := Nat.floor_le (mul_nonneg (μ.mass_nonneg a) N0.le)
  obtain ⟨e⟩ : Nonempty ((Σ a : s, Fin (k a)) ↪ Ω) := by
    refine Embedding.nonempty_of_card_le ((Nat.cast_le (α := ℝ)).1 ?_)
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    rw [Finset.sum_coe_sort s fun a => (k a : ℝ)]
    refine (Finset.sum_le_sum fun a _ => below a).trans ?_
    rw [← Finset.sum_mul, ← Law.pr_mem]
    exact mul_le_of_le_one_left N0.le (Law.pr_le_one _ _)
  let f : Ω → Option α := extend e (fun x => some x.1.1) fun _ => none
  have inside (x) : f (e x) = some x.1.1 := e.injective.extend_apply _ _ x
  have outside {ω} (h : ¬∃ x, e x = ω) : f ω = none := extend_apply' _ _ ω h
  have mean (φ : α → ℝ) : (law f).ex (·.elim 0 φ) = ∑ a ∈ s, k a / Fintype.card Ω * φ a := by
    rw [ex_law, ex_unif, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun ω _ h => by
      rw [outside fun ⟨x, hx⟩ => h (Finset.mem_map.2 ⟨x, Finset.mem_univ x, hx⟩)]; rfl,
      Finset.sum_map, Fintype.sum_sigma, ← Finset.sum_coe_sort s, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [inside, Option.elim_some, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨f, fun ω a drawn => ?_, fun φ nonneg => ?_, ?_⟩
  · by_cases h : ∃ x, e x = ω
    · obtain ⟨x, rfl⟩ := h
      exact Option.some.inj ((inside x).symm.trans drawn) ▸ x.1.2
    · cases (outside h).symm.trans drawn
  · rw [mean, μ.ex_eq_sum_of_subset (Finset.subset_union_left (s₂ := s))]
    exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ((div_le_iff₀ N0).2 (below a)) (nonneg a)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun a _ _ => mul_nonneg (μ.mass_nonneg a) (nonneg a))
  · have total : (law f).pr (· = none) + (law f).ex (·.elim 0 fun _ => 1) = 1 := by
      rw [Law.pr_eq, ← Law.ex_add]
      exact (Law.ex_congr _ fun o => by cases o <;> simp).trans (Law.ex_const _ 1)
    have lost : ∑ a ∈ s, μ.mass a ≤ ∑ a ∈ s, (k a / Fintype.card Ω * 1 + 1 / Fintype.card Ω : ℝ) :=
      Finset.sum_le_sum fun a _ => by rw [mul_one, ← add_div, le_div_iff₀ N0]; exact (Nat.lt_floor_add_one _).le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div, ← mean fun _ => 1, ← Law.pr_mem] at lost
    rw [Law.pr_not]
    linarith

/-- A law that lies below `μ`, except at `none`, can be coupled with `μ` so that the two agree except there. -/
theorem exists_coupling_below (μ : Law α) (ν : Law (Option α))
    (below : ∀ φ : α → ℝ, (∀ a, 0 ≤ φ a) → ν.ex (·.elim 0 φ) ≤ μ.ex φ) :
    ∃ joint : Law (Option α × α), joint.IsCoupling ν μ ∧ ∀ x ∈ joint.support, ∀ a, x.1 = some a → x.2 = a := by
  classical
  have above (E : Option α → Prop) : ν.pr E ≤ (μ.map some).pr E + ν.pr (· = none) := by
    rw [Law.pr_map, Law.pr_eq μ, Law.pr_eq ν, Law.pr_eq ν]
    refine le_trans ?_ (add_le_add (below _ fun a => by positivity) le_rfl)
    rw [← Law.ex_add]
    refine Law.ex_mono _ fun o => ?_
    cases o
    · by_cases h : E none <;> simp [h]
    · simp
  have close : statDist ν (μ.map some) ≤ ν.pr (· = none) := statDist_le_iff.2 fun E => by
    have := above fun o => ¬E o
    rw [Law.pr_not, Law.pr_not] at this
    exact abs_le.2 ⟨by linarith, by linarith [above E]⟩
  obtain ⟨π, ⟨left, right⟩, differ⟩ := exists_optimal_coupling ν (μ.map some)
  have second (w) (hw : w ∈ π.support) : ∃ a, some a = w.2 := by
    have : w.2 ∈ (μ.map some).support := right ▸ Law.mem_support_map.2 ⟨w, hw, rfl⟩
    exact (Law.mem_support_map.1 this).imp fun _ h => h.2
  have stops : ν.pr (· = none) ≤ π.pr fun w => w.1 ≠ w.2 ∧ w.1 = none := by
    rw [← left, Law.pr_map]
    exact Law.pr_mono_support _ fun w hw h => ⟨(second w hw).elim fun a e => by simp [h, ← e], h⟩
  have never := Law.pr_eq_zero_iff.1 <| le_antisymm
    (by linarith [π.pr_and_add_pr_and_not (fun w => w.1 ≠ w.2) fun w => w.1 = none])
    (π.pr_nonneg fun w => w.1 ≠ w.2 ∧ ¬w.1 = none)
  obtain ⟨any⟩ := μ.nonempty
  refine ⟨π.map fun w => (w.1, w.2.getD any), ⟨left, ?_⟩, fun x hx a drawn => ?_⟩
  · exact congrArg (Law.map · (·.getD any)) right
  · obtain ⟨w, hw, rfl⟩ := Law.mem_support_map.1 hx
    have same : w.1 = w.2 := by_contra fun ne => never w hw ⟨ne, fun h => by cases h.symm.trans drawn⟩
    exact congrArg (·.getD any) (same.symm.trans drawn)

end EKEX
