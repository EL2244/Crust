import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
open Finset
namespace LadderHypertree

/-- b digits in [W] with image a given b-set: b! strings -/
theorem count_layer (b W : ℕ) (A : Finset (Fin W)) (hA : A.card = b) :
    (univ.filter fun f : Fin b → Fin W => univ.image f = A).card = b.factorial := by
  have e : Fintype.card (Fin b ↪ A) = b.factorial := by
    simp [Fintype.card_embedding_eq, hA, Nat.descFactorial_self]
  rw [← e, ← card_univ]
  symm
  refine card_bij (fun g _ r => (g r : Fin W)) ?_ ?_ ?_
  · intro g _
    simp only [mem_filter, mem_univ, true_and]
    refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
    · obtain ⟨r, _, rfl⟩ := mem_image.1 ha; exact (g r).2
    · rw [card_image_of_injective (f := fun r => (g r : Fin W)) _
        (Subtype.val_injective.comp g.injective)]; simp [hA]
  · intro g _ g' _ h
    ext r; exact congrArg Fin.val (congrFun h r)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    have inj : Function.Injective f := by
      have := card_image_iff (s := univ) (f := f)
      rw [hf, hA] at this
      have := this.1 (by simp)
      intro p q h; exact this (by simp) (by simp) h
    exact ⟨⟨fun r => ⟨f r, hf ▸ mem_image_of_mem f (mem_univ r)⟩,
      fun p q h => inj (congrArg Subtype.val h)⟩, mem_univ _, rfl⟩

open Classical in
theorem accept_layer (b W : ℕ) :
    (univ.filter fun f : Fin b → Fin W => Function.Injective f).card = W.descFactorial b := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)]
  simp [Fintype.card_embedding_eq]

variable {T : ℕ} (b W : Fin T → ℕ)
/-- link output: g check bits and the digits of all layers -/
abbrev Dig (g : ℕ) := Fin (2 ^ g) × ((j : Fin T) → Fin (b j) → Fin (W j))

theorem card_dig (g) : Fintype.card (Dig b W g) = 2 ^ g * ∏ j, W j ^ b j := by simp

lemma prod_count (g) (p : (j : Fin T) → (Fin (b j) → Fin (W j)) → Prop) [∀ j, DecidablePred (p j)] :
    (univ.filter fun D : Dig b W g => D.1 = 0 ∧ ∀ j, p j (D.2 j)).card
      = ∏ j, (univ.filter (p j)).card := by
  have : (univ.filter fun D : Dig b W g => D.1 = 0 ∧ ∀ j, p j (D.2 j))
      = {0} ×ˢ Fintype.piFinset fun j => univ.filter (p j) := by
    ext D; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, Fintype.mem_piFinset]
  rw [this, card_product, card_singleton, one_mul, Fintype.card_piFinset]

/-- outputs giving a fixed set sequence -/
theorem count_hit (g) (A : (j : Fin T) → Finset (Fin (W j))) (hA : ∀ j, (A j).card = b j) :
    (univ.filter fun D : Dig b W g => D.1 = 0 ∧ ∀ j, univ.image (D.2 j) = A j).card
      = ∏ j, (b j).factorial := by
  rw [prod_count b W g (fun j f => univ.image f = A j)]
  exact prod_congr rfl fun j _ => count_layer _ _ _ (hA j)

open Classical in
theorem count_accept (g) :
    (univ.filter fun D : Dig b W g => D.1 = 0 ∧ ∀ j, Function.Injective (D.2 j)).card
      = ∏ j, (W j).descFactorial (b j) := by
  convert prod_count b W g (fun j f => Function.Injective f) using 1
  exact prod_congr rfl fun j _ => by convert (accept_layer _ _).symm

/-- profile l = [b_1..b_T], b_0 = 1, W_j = 4 b_(j-1) -/
def pb (l : List ℕ) (j : Fin l.length) : ℕ := l.getD j 0
def pW (l : List ℕ) (j : Fin l.length) : ℕ := 4 * (1 :: l).getD j 0
/-- hit probability ≤ 2^-128; acceptance probability ≥ 1/tries; digest fits 256 bits; rows; nodes -/
def Cert (l : List ℕ) (g tries rows nodes : ℕ) : Prop :=
  (∏ j, (pb l j).factorial) * 2 ^ 128 ≤ 2 ^ g * ∏ j, pW l j ^ pb l j ∧
  2 ^ g * ∏ j, pW l j ^ pb l j ≤ tries * ∏ j, (pW l j).descFactorial (pb l j) ∧
  2 ^ g * ∏ j, pW l j ^ pb l j ≤ 2 ^ 256 ∧ 1 + ∑ j, pb l j = rows ∧ 1 + ∑ j, pW l j = nodes
instance (l g t r n) : Decidable (Cert l g t r n) := by unfold Cert; infer_instance

theorem cert_hit {l g t r n} (h : Cert l g t r n) (A : (j : Fin l.length) → Finset (Fin (pW l j)))
    (hA : ∀ j, (A j).card = pb l j) :
    (univ.filter fun D : Dig (pb l) (pW l) g => D.1 = 0 ∧ ∀ j, univ.image (D.2 j) = A j).card
      * 2 ^ 128 ≤ Fintype.card (Dig (pb l) (pW l) g) := by
  rw [count_hit _ _ _ _ hA, card_dig]; exact h.1

open List in
theorem walk59 : Cert (replicate 59 1) 10 1024 60 237 := by decide +kernel
open List in
theorem cert_1_2_fours_11 : Cert (1 :: 2 :: replicate 11 4) 2 752 48 177 := by decide +kernel

#print axioms count_hit
#print axioms count_accept
#print axioms cert_hit
#print axioms walk59
#print axioms cert_1_2_fours_11
end LadderHypertree
