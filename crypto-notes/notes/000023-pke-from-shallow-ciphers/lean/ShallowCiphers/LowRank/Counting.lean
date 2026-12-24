import ShallowCiphers.Background.Basic
import ShallowCiphers.Statements

/-! # Random tables have high rank

A factor that ignores g variables is described by a fraction 2^-g of the bits of a table. So a table of low rank has a
description of half its length, and few tables have one. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

variable {μ T Λ g : ℕ}

theorem exists_disjoint_groups (room : T * g ≤ μ) : ∃ group : Fin T → Finset (Fin μ),
    Pairwise (Disjoint on group) ∧ ∀ i, (group i).card = g := by
  obtain ⟨place⟩ : Nonempty (Fin T × Fin g ↪ Fin μ) := Function.Embedding.nonempty_of_card_le (by simpa using room)
  refine ⟨fun i => Finset.univ.image fun k => place (i, k), fun i i' ne => Finset.disjoint_left.2 fun x here there => ?_,
    fun i => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 here
    obtain ⟨k', -, same⟩ := Finset.mem_image.1 there
    exact ne (congrArg Prod.fst (place.injective same)).symm
  · rw [Finset.card_image_of_injective _ fun k k' same => congrArg Prod.snd (place.injective same)]
    simp

/-- A sum of products is described by its factors, each as a table on the variables outside its group. -/
theorem IsSumOfProducts.described {f : Table μ} (low : IsSumOfProducts T Λ f) {group : Fin T → Finset (Fin μ)}
    (disjoint : Pairwise (Disjoint on group)) : ∃ factors : Fin (2 ^ Λ) → ∀ i, ({v // v ∉ group i} → F2) → F2,
      f = fun x => ∑ j, ∏ i, factors j i fun v => x v := by
  obtain ⟨h, outside, sum⟩ := low group disjoint
  choose factors same using fun j i => dependsOn_iff_exists_comp.1 (outside j i)
  exact ⟨factors, funext fun x => by simp only [sum, same]; rfl⟩

theorem pr_isSumOfProducts_le (pos : 0 < T) (room : T * (Λ + T + 1) ≤ μ) :
    (unif (Table μ)).pr (IsSumOfProducts T Λ) ≤ 1 / 2 ^ 2 ^ (μ - 1) := by
  obtain ⟨group, disjoint, size⟩ := exists_disjoint_groups room
  have fits : Λ + T + 1 ≤ μ := (Nat.le_mul_of_pos_left _ pos).trans room
  have half : 2 ^ (μ - (Λ + T + 1)) * T * 2 ^ Λ ≤ 2 ^ (μ - 1) :=
    calc _ ≤ 2 ^ (μ - (Λ + T + 1)) * 2 ^ T * 2 ^ Λ := by gcongr; exact Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have whole : 2 ^ (μ - 1) * 2 = 2 ^ μ := by rw [← pow_succ]; congr 1; omega
  have descriptions : Fintype.card (Fin (2 ^ Λ) → ∀ i, ({v // v ∉ group i} → F2) → F2) =
      2 ^ (2 ^ (μ - (Λ + T + 1)) * T * 2 ^ Λ) := by simp [size, pow_mul]
  have tables : Fintype.card (Table μ) = 2 ^ 2 ^ μ := by simp
  refine ((Law.pr_mono _ fun f low => IsSumOfProducts.described low disjoint).trans (pr_described_le _)).trans ?_
  rw [descriptions, tables, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  push_cast
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

/-- **Proposition 12.5.** -/
theorem random_tables_have_high_rank : Statements.RandomTablesHaveHighRank := fun α below_one => by
  have room : ∀ᶠ μ : ℕ in atTop, groups μ * (⌊(μ : ℝ) ^ α⌋₊ + groups μ + 1) ≤ μ := by growth
  exact room.mono fun μ => pr_isSumOfProducts_le (Nat.ceil_pos.2 (by positivity))

end ShallowCiphers
