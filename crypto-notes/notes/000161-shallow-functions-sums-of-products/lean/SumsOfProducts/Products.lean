import SumsOfProducts.Definitions
import SumsOfProducts.Tools.ShortSums

/-! # Sums of products, as sums of few members of a set -/

noncomputable section

namespace SumsOfProducts

variable {X : Type} {T N : ℕ} {B : Fin T → Set X} {Λ Λ' : ℝ} {f g : BoolFun X}

/-- The products in which the factor `i` ignores the block `B i`, also called cylinder intersections. -/
def products (B : Fin T → Set X) : Set (BoolFun X) :=
  {f | ∃ h : Fin T → BoolFun X, (∀ i, Ignores (h i) (B i)) ∧ ∏ i, h i = f}

theorem one_mem_products : 1 ∈ products B := ⟨fun _ => 1, fun _ _ _ _ => rfl, Finset.prod_const_one⟩

theorem mem_products_of_ignores {i : Fin T} (h : Ignores f (B i)) : f ∈ products B := by
  refine ⟨fun j => if j = i then f else 1, fun j => ?_, by simp⟩
  dsimp only
  split_ifs with e
  exacts [e ▸ h, fun _ _ _ => rfl]

theorem mul_mem_products (hf : f ∈ products B) (hg : g ∈ products B) : f * g ∈ products B := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  exact ⟨fun i => a i * b i, fun i _ _ h => congrArg₂ (· * ·) (ha i h) (hb i h), Finset.prod_mul_distrib⟩

theorem isSumOnBlocks_of_mem (h : f ∈ sumsOf N (products B)) (hN : N ≤ (2 : ℝ) ^ Λ) : IsSumOnBlocks B Λ f := by
  obtain ⟨n, hn, g, mem, rfl⟩ := exists_terms h
  choose h ignores prod using mem
  exact ⟨n, h, le_trans (by exact_mod_cast hn) hN, ignores, fun x => by simp [← prod]⟩

theorem isSumOnBlocks_of_mem_two_pow {k : ℕ} (h : f ∈ sumsOf (2 ^ k) (products B)) (hk : k ≤ Λ) : IsSumOnBlocks B Λ f :=
  isSumOnBlocks_of_mem h (by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hk)

theorem IsSumOnBlocks.mem (h : IsSumOnBlocks B Λ f) : f ∈ sumsOf ⌊(2 : ℝ) ^ Λ⌋₊ (products B) := by
  obtain ⟨N, h, few, ignores, sum⟩ := h
  obtain rfl : f = ∑ j, ∏ i, h j i := funext fun x => by simp [sum]
  exact sum_mem_sumsOf (by simpa using Nat.le_floor few) fun j _ => ⟨h j, ignores j, rfl⟩

end SumsOfProducts
