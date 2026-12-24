import SumsOfProducts.Statements
import SumsOfProducts.Products
import SumsOfProducts.Tools.Counting
import Shared.LinearAlgebra.Logb

/-! # The trivial upper bound, and the count that matches it (Section 1) -/

noncomputable section

namespace SumsOfProducts

open Set Real

variable {X : Type} [Fintype X] {T : ℕ} {B : Fin T → Set X}

theorem DisjointBlocks.exists_small (disjoint : DisjointBlocks B) (T_pos : 0 < T) :
    ∃ i, (B i).ncard * T ≤ Fintype.card X := by
  obtain ⟨i, -, least⟩ := Finset.univ.exists_min_image (fun i => (B i).ncard) ⟨⟨0, T_pos⟩, Finset.mem_univ _⟩
  use i
  calc (B i).ncard * T ≤ ∑ j, (B j).ncard := by simpa [mul_comm] using Finset.sum_le_sum least
    _ = (⋃ j, B j).ncard := by rw [ncard_iUnion_of_finite (fun _ => toFinite _) disjoint, finsum_eq_sum_of_fintype]
    _ ≤ Fintype.card X := (ncard_le_card _).trans_eq Nat.card_eq_fintype_card

/-- There is one product for each value of the smallest block. One factor tests for that value, and another is `f` with
the value substituted. -/
theorem every_function_is_a_sum : EveryFunctionIsASum := by
  classical
  intro n T hT f B disjoint
  obtain ⟨i, small⟩ := disjoint.exists_small (by omega)
  obtain ⟨other, differs⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) i
  let test (a : B i → 𝔽₂) : BoolFun (Fin n) := fun x => if (fun k : B i => x k) = a then 1 else 0
  let fixed (a : B i → 𝔽₂) : BoolFun (Fin n) := fun x => f fun k => if h : k ∈ B i then a ⟨k, h⟩ else x k
  have sum : f = ∑ a, test a * fixed a := funext fun x => by simp [test, fixed]
  have tests (a) : Ignores (test a) (B other) := fun x y same => by
    simp only [test, fun k : B i => same k (disjoint_right.1 (disjoint differs) k.2)]
  have substitutes (a) : Ignores (fixed a) (B i) := fun x y same => congrArg f <| funext fun k => by
    split_ifs with h
    exacts [rfl, same k h]
  rw [sum]
  refine isSumOnBlocks_of_mem_two_pow (k := (B i).ncard) (sum_mem_sumsOf ?_ fun a _ =>
    mul_mem_products (mem_products_of_ignores (tests a)) (mem_products_of_ignores (substitutes a))) ?_
  · rw [Finset.card_univ, Fintype.card_fun, ZMod.card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [le_div_iff₀ (Nat.cast_pos.2 (by omega)), ← Nat.cast_mul, Nat.cast_le]
    simpa using small

/-- A factor is described by its table on the variables outside the block. -/
theorem ncard_ignores_le (B : Set X) : {h : BoolFun X | Ignores h B}.ncard ≤ 2 ^ 2 ^ (Fintype.card X - B.ncard) := by
  classical
  have tables : {h : BoolFun X | Ignores h B} ⊆ range fun g : BoolFun ↥Bᶜ => g ∘ foreheadView B := fun h ignores =>
    (dependsOn_iff_exists_comp.1 ignores).imp fun _ => Eq.symm
  refine (ncard_le_ncard tables).trans ((ncard_range_le _).trans_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card]
  simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_compl B]

theorem ncard_sums_le {b : ℕ} (large : ∀ i, b ≤ (B i).ncard) (T_pos : 0 < T) (N : ℕ) :
    (sumsOf N (products B)).ncard ≤ 2 ^ (2 ^ (Fintype.card X - b) * (T * N)) := by
  classical
  have described : sumsOf N (products B) ⊆
      range fun h : Fin N → ∀ i, {h : BoolFun X | Ignores h (B i)} => ∑ j, ∏ i, (h j i).1 := fun f hf => by
    obtain ⟨g, mem, rfl⟩ := exists_terms_of_zero_mem (mem_products_of_ignores (i := ⟨0, T_pos⟩) fun _ _ _ => rfl) hf
    choose h ignores prod using mem
    exact ⟨fun j i => ⟨h j i, ignores j i⟩, Finset.sum_congr rfl fun j _ => prod j⟩
  refine (ncard_le_ncard described).trans ((ncard_range_le _).trans ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, pow_mul, pow_mul]
  refine Nat.pow_le_pow_left ((Finset.prod_le_prod (g := fun _ => 2 ^ 2 ^ (Fintype.card X - b)) fun i _ => ?_).trans
    (by simp)) N
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact (ncard_ignores_le _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (large i) _)))

theorem exists_equal_blocks (n T : ℕ) : ∃ B : Fin T → Set (Fin n), DisjointBlocks B ∧ ∀ i, (B i).ncard = n / T := by
  obtain ⟨place⟩ : Nonempty (Fin T × Fin (n / T) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.mul_div_le n T)
  refine ⟨fun i => range fun k => place (i, k), ?_, fun i => ?_⟩
  · exact fun i i' differ => disjoint_range_iff.2 fun k k' same => differ (congrArg Prod.fst (place.injective same))
  · rw [ncard_range_of_injective fun k k' same => congrArg Prod.snd (place.injective same)]
    simp

theorem random_functions_are_long_sums : RandomFunctionsAreLongSums := by
  intro n T B Λ size short
  refine (ncard_le_ncard (t := sumsOf ⌊(2 : ℝ) ^ Λ⌋₊ (products B)) fun f hf => IsSumOnBlocks.mem hf).trans ?_
  have bound := (Nat.floor_le (rpow_nonneg zero_le_two Λ)).trans (rpow_le_rpow_of_exponent_le one_le_two short)
  generalize ⌊(2 : ℝ) ^ Λ⌋₊ = N at bound ⊢
  rw [rpow_sub two_pos, rpow_sub two_pos, rpow_natCast, rpow_one, le_div_iff₀ two_pos] at bound
  obtain rfl | N_pos := N.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  obtain rfl | T_pos := T.eq_zero_or_pos
  · have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 N_pos
    simp [logb] at bound
    linarith
  rw [two_rpow_logb (Nat.cast_pos.2 T_pos), le_div_iff₀ (Nat.cast_pos.2 T_pos)] at bound
  have count : N * 2 * T ≤ 2 ^ (n / T) := by exact_mod_cast bound
  refine (ncard_sums_le size T_pos N).trans (Nat.pow_le_pow_right (by omega) ?_)
  refine Nat.le_of_mul_le_mul_right (c := 2) ?_ (by omega)
  calc 2 ^ (Fintype.card (Fin n) - n / T) * (T * N) * 2 = 2 ^ (n - n / T) * (N * 2 * T) := by
        rw [Fintype.card_fin]; ring
    _ ≤ 2 ^ (n - n / T) * 2 ^ (n / T) := Nat.mul_le_mul_left _ count
    _ ≤ 2 ^ (n - 1) * 2 := by
      rw [← pow_add, ← pow_succ, Nat.sub_add_cancel (Nat.div_le_self n T)]
      exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **Proposition 1.2.** -/
theorem few_functions_are_shorter_sums : FewFunctionsAreShorterSums := by
  intro n T Λ short
  obtain ⟨B, disjoint, size⟩ := exists_equal_blocks n T
  exact (random_functions_are_long_sums n T B Λ (fun i => (size i).ge) short).trans'
    (ncard_le_ncard fun f hf => hf B disjoint)

end SumsOfProducts
