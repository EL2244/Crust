import Shared.Probability.Basic

/-! # Indicators, and sums over a partition -/

noncomputable section
namespace MerkleOptimal
open Finset

variable {α : Type} {p q : Prop}

open Classical in
/-- The indicator `𝟙[p]` is 1 if `p` holds, and 0 otherwise. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

@[inherit_doc] scoped notation "𝟙[" p "]" => ind p

theorem ind_of (h : p) : 𝟙[p] = 1 := ite_eq_left h
theorem ind_of_not (h : ¬p) : 𝟙[p] = 0 := ite_eq_right h
@[simp] theorem ind_true : 𝟙[True] = 1 := ind_of trivial
@[simp] theorem ind_false : 𝟙[False] = 0 := ind_of_not id
theorem ind_nonneg (p : Prop) : 0 ≤ 𝟙[p] := by by_cases h : p <;> simp [h]
theorem ind_le_one (p : Prop) : 𝟙[p] ≤ 1 := by by_cases h : p <;> simp [h]
theorem ind_not (p : Prop) : 𝟙[¬p] = 1 - 𝟙[p] := by by_cases h : p <;> simp [h]
theorem ind_and (p q : Prop) : 𝟙[p ∧ q] = 𝟙[p] * 𝟙[q] := by by_cases h : p <;> simp [h]

positivity_lemma ind_nonneg

@[gcongr] theorem ind_mono (h : p → q) : 𝟙[p] ≤ 𝟙[q] := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · exact (ind_of_not hp).trans_le (ind_nonneg q)

theorem pr_eq_ex_ind (μ : Law α) (event : α → Prop) : μ.pr event = μ.ex fun a => 𝟙[event a] := rfl

theorem sum_mul_ind (s : Finset α) (f : α → ℝ) (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, f a * 𝟙[p a] = ∑ a ∈ s with p a, f a := by
  rw [sum_filter]
  exact sum_congr rfl fun a _ => by by_cases h : p a <;> simp [h]

theorem sum_mul_ind_mem [Fintype α] (s : Finset α) (f : α → ℝ) : ∑ a, f a * 𝟙[a ∈ s] = ∑ a ∈ s, f a := by
  classical
  rw [sum_mul_ind, filter_univ_mem]

theorem sum_ind_mem [Fintype α] (s : Finset α) : ∑ a, 𝟙[a ∈ s] = #s := by
  simpa using sum_mul_ind_mem s fun _ => 1

/-- The union bound. -/
theorem ind_le_sum {s : Finset α} {r : α → Prop} (h : p → ∃ a ∈ s, r a) : 𝟙[p] ≤ ∑ a ∈ s, 𝟙[r a] := by
  by_cases hp : p
  · obtain ⟨a, mem, holds⟩ := h hp
    exact (ind_mono fun _ => holds).trans (single_le_sum (fun a _ => ind_nonneg (r a)) mem)
  · exact (ind_of_not hp).trans_le (by positivity)

/-- A conditional probability times the probability of the condition, even if that is zero. -/
theorem mul_div_cancel_of_le {a b : ℝ} (nonneg : 0 ≤ a) (le : a ≤ b) : b * (a / b) = a :=
  mul_div_cancel_of_imp' fun zero => le_antisymm (zero ▸ le) nonneg

/-- An inequality between two sums may be checked on each block of a partition. -/
theorem sum_le_sum_of_blocks {s : Finset α} {f g : α → ℝ} (block : α → Finset α) (mem : ∀ a ∈ s, a ∈ block a)
    (partition : ∀ a ∈ s, ∀ b ∈ block a, b ∈ s ∧ block b = block a)
    (h : ∀ a ∈ s, ∑ b ∈ block a, f b ≤ ∑ b ∈ block a, g b) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  classical
  have maps : ∀ a ∈ s, block a ∈ s.image block := fun a => mem_image_of_mem block
  rw [← sum_fiberwise_of_maps_to maps f, ← sum_fiberwise_of_maps_to maps g]
  refine sum_le_sum fun B hB => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hB
  have fiber : {b ∈ s | block b = block a} = block a :=
    ext fun b => mem_filter.trans ⟨fun ⟨hb, same⟩ => same ▸ mem b hb, partition a ha b⟩
  rw [fiber]
  exact h a ha

end MerkleOptimal
