import QuantumEvenMansour.Ties.Bundle
import QuantumEvenMansour.Embedding
import Shared.Probability.Birthday

/-! # Paths of the permutations are dominated by walks on the database

Suppose that we look at a few paths of the permutations, and then at a part of the state that depends on what we saw. Its
squared length is at most a constant times what it would be if the paths were independent random walks on the database.
This takes the place of Lemma 12.3. It follows by summing `expand_restrict` over all the possible paths. -/

noncomputable section
namespace QuantumEvenMansour.Ties
open Finset Function Equiv
open Fintype (card)
open scoped BigOperators

theorem inv_descFactorial_le {N m : ℕ} (pos : 0 < N) (small : 2 * m ≤ N) :
    1 / (N.descFactorial m : ℝ) ≤ 2 ^ m * (1 / N) ^ m := by
  have le : N ^ m ≤ 2 ^ m * N.descFactorial m :=
    calc N ^ m ≤ (2 * (N + 1 - m)) ^ m := Nat.pow_le_pow_left (by omega) m
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N m)
  have : 0 < N.descFactorial m := Nat.pos_of_mul_pos_left ((pow_pos pos m).trans_le le)
  rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast le

variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] {m ℓ : ℕ}

/-- The entries on the paths. -/
def entriesOf (k : ℕ → X) (z : Bundle m ℓ X) : Database (Fin ℓ) X :=
  fun c => univ.image fun a => entryAt k (fun i => z (a, i)) c

/-- To have given paths is to label their first points correctly and to contain their entries. -/
theorem expect_bundle_eq (k : ℕ → X) (u : Fin (m + 2) → X) (z : Bundle m ℓ X) (f : (Fin ℓ → Perm X) → ℝ) :
    𝔼 H : Layers ℓ X, ind (bundle u H = z) * f (rounds k H) =
      ((unif (Perm X)).pr fun σ => ∀ a, σ (u a) = z (a, 0)) *
        𝔼 P : Fin ℓ → Perm X, ind (∀ c, Extends (P c) (entriesOf k z c)) * f P := by
  have same (H : Layers ℓ X) :
      bundle u H = z ↔ (∀ a, H 0 (u a) = z (a, 0)) ∧ ∀ c, Extends (rounds k H c) (entriesOf k z c) := by
    have paths : bundle u H = z ↔ ∀ a, path H (u a) = fun i => z (a, i) := by simp [funext_iff, bundle, path]
    simp only [paths, path_eq_iff k, forall_and, Extends, entriesOf, forall_mem_image, mem_univ, true_imp_iff]
    exact and_congr_right fun _ => ⟨fun h c a => h a c, fun h a c => @h c a⟩
  simp only [same, ind_and, mul_assoc]
  rw [expect_layers k fun σ P => ind (∀ a, σ (u a) = z (a, 0)) * (ind (∀ c, Extends (P c) (entriesOf k z c)) * f P)]
  simp only [← mul_expect, ← expect_mul, expect_ind]

theorem prod_entriesOf_le (k : ℕ → X) (I : Database (Fin ℓ) X) {z : Bundle m ℓ X}
    (distinct : ∀ i, Injective fun a => z (a, i)) :
    (∏ c, ∏ e ∈ entriesOf k z c, if e ∈ I c then 1 else 1 / (card X : ℝ)) ≤
      ((1 / card X) ^ (m + 2)) ^ ℓ * bundleWeight k I z := by
  have hN : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  calc _ ≤ ∏ c, ∏ a, 1 / (card X : ℝ) * weight (I c) (entryAt k (fun i => z (a, i)) c) := by
        refine prod_le_prod₀ (fun c _ => prod_nonneg fun e _ => by split_ifs <;> positivity) fun c _ => ?_
        rw [entriesOf, prod_image fun a _ b _ same => distinct c.succ (congrArg Prod.snd same)]
        refine prod_le_prod₀ (fun a _ => by split_ifs <;> positivity) fun a _ => ?_
        split_ifs with h
        · rw [weight, ind_pos h, one_div, le_inv_mul_iff₀ hN]; linarith
        · simp [weight, h]
    _ = _ := by simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, bundleWeight]

/-- The constant factor that is lost in passing from paths to walks. -/
def walkFactor (ℓ : ℕ) : ℕ := 16 * (8 * 561 ^ 4) ^ ℓ

/-- **In place of Lemma 12.3.** The state `g z` may depend on the two to four paths `z` that have the labels `u`. -/
theorem expect_expand_bundle_le {t : ℕ} {u : Fin (m + 2) → X} (hm : m ≤ 2) (few : Few X t) (injective : Injective u)
    (k : ℕ → X) (g : Bundle m ℓ X → Database (Fin ℓ) X → ℝ) (bounded : ∀ z I, g z I ≠ 0 → Bounded t I) :
    𝔼 H : Layers ℓ X, expand (g (bundle u H)) (rounds k H) ^ 2 ≤
      walkFactor ℓ * 𝔼 z : Bundle m ℓ X, ∑ I, g z I ^ 2 * bundleWeight k I z := by
  have restrict (z : Bundle m ℓ X) := expand_restrict few (bounded z) (entriesOf k z) fun c =>
    card_image_le.trans (by simp only [card_univ, Fintype.card_fin]; omega)
  have factor : (2 : ℝ) ^ (m + 2) * (8 * 561 ^ 4) ^ card (Fin ℓ) ≤ walkFactor ℓ := by
    rw [Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_right ((8 * 561 ^ 4) ^ ℓ) (Nat.pow_le_pow_right two_pos (by omega : m + 2 ≤ 4))
  have hC : (0 : ℝ) ≤ (8 * 561 ^ 4) ^ card (Fin ℓ) := by positivity
  generalize (8 * 561 ^ 4 : ℝ) ^ card (Fin ℓ) = C at restrict factor hC
  refine le_trans ?_ (mul_le_mul_of_nonneg_right factor (by positivity))
  have large : 2 * (m + 2) ≤ card X := le_trans (by omega) (few.mono t.zero_le)
  have each (z : Bundle m ℓ X) : 𝔼 H : Layers ℓ X, ind (bundle u H = z) * expand (g z) (rounds k H) ^ 2 ≤
      2 ^ (m + 2) * (1 / card X) ^ (m + 2) *
        (C * (((1 / card X) ^ (m + 2)) ^ ℓ * ∑ I, g z I ^ 2 * bundleWeight k I z)) := by
    by_cases distinct : ∀ i, Injective fun a => z (a, i)
    · rw [expect_bundle_eq k u z fun P => expand (g z) P ^ 2, pr_perm_forall_eq injective (distinct 0), Fintype.card_fin]
      refine mul_le_mul (inv_descFactorial_le Fintype.card_pos large) ?_ (by positivity) (by positivity)
      refine le_trans (le_of_eq (expect_congr rfl fun P _ => ?_)) ((restrict z).trans (mul_le_mul_of_nonneg_left ?_ hC))
      · split_ifs with h
        · rw [ind_pos h, one_mul]
        · rw [ind_neg h, zero_mul]
      · rw [mul_sum]
        exact sum_le_sum fun I _ =>
          (mul_le_mul_of_nonneg_left (prod_entriesOf_le k I distinct) (sq_nonneg _)).trans (mul_left_comm _ _ _).le
    · have never (H : Layers ℓ X) : bundle u H ≠ z := fun h => distinct fun i => h ▸ (H i).injective.comp injective
      simp only [never, ind_false, zero_mul, Fintype.expect_const]
      positivity
  calc _ = ∑ z, 𝔼 H : Layers ℓ X, ind (bundle u H = z) * expand (g z) (rounds k H) ^ 2 := by
        simp only [← expect_sum_comm, sum_ind_mul]
    _ ≤ _ := (sum_le_sum fun z _ => each z).trans (le_of_eq ?_)
  simp only [← mul_sum]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    pow_mul, one_div_pow, one_div_pow, pow_succ _ ℓ]
  generalize (card X : ℝ) ^ (m + 2) = A
  ring

end QuantumEvenMansour.Ties
