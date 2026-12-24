import Mathlib

/-! # Some counting -/

namespace RamLinearTime.Certificate

open Finset

/-! ## Sorting a finite set into classes by a key -/

variable {κ : Type} [DecidableEq κ] (s : Finset ℕ) (key : ℕ → κ)

/-- The position of `e` among the members of `s` that have the same key. -/
def position (e : ℕ) : ℕ := #{f ∈ s | key f = key e ∧ f < e}

/-- The ordered pairs of members of `s` that have the same key. -/
def collisions : Finset (ℕ × ℕ) := {x ∈ s ×ˢ s | key x.2 = key x.1}

variable {s key} {e f : ℕ}

theorem position_lt (he : e ∈ s) : position s key e < #{f ∈ s | key f = key e} :=
  card_lt_card ((ssubset_iff_of_subset fun _ => by simp +contextual).2 ⟨e, by simp [he], by simp⟩)

theorem eq_of_position_eq (he : e ∈ s) (hf : f ∈ s) (same : key e = key f) (eq : position s key e = position s key f) : e = f := by
  have mono {e f : ℕ} (he : e ∈ s) (same : key e = key f) (lt : e < f) : position s key e < position s key f :=
    card_lt_card ((ssubset_iff_of_subset fun _ => by simp only [mem_filter]; grind).2 ⟨e, by simp [he, same, lt], by simp⟩)
  have := mono he same
  have := mono hf same.symm
  omega

theorem mem_collisions {x : ℕ × ℕ} : x ∈ collisions s key ↔ (x.1 ∈ s ∧ x.2 ∈ s) ∧ key x.2 = key x.1 := by
  rw [collisions, mem_filter, mem_product]

theorem collisions_mono {s' : Finset ℕ} (h : s ⊆ s') : collisions s key ⊆ collisions s' key :=
  filter_subset_filter _ (product_subset_product h h)

theorem card_collisions : #(collisions s key) = ∑ e ∈ s, #{f ∈ s | key f = key e} := by
  simp only [collisions, card_filter, sum_product]

theorem card_collisions_le {d : ℕ} (h : ∀ c, #{e ∈ s | key e = c} ≤ d) : #(collisions s key) ≤ #s * d :=
  card_collisions.trans_le (sum_le_card_nsmul _ _ _ fun _ _ => h _)

theorem card_collisions_eq_sum_sq [Fintype κ] : #(collisions s key) = ∑ c, #{e ∈ s | key e = c} ^ 2 := by
  rw [card_collisions, ← sum_fiberwise' s key fun c => #{f ∈ s | key f = c}]
  simp [sq]

/-! ## Unions and strings -/

theorem card_biUnion_mul_le {ι : Type} {I : Finset ι} {t : ι → Finset κ} {c b : ℕ} (h : ∀ i, #(t i) * c ≤ b) :
    #(I.biUnion t) * c ≤ #I * b :=
  (Nat.mul_le_mul_right c card_biUnion_le).trans ((sum_mul ..).trans_le (sum_le_card_nsmul _ _ _ fun i _ => h i))

/-- What belongs to a node, together with what belongs to its `k` subtrees. -/
theorem card_tree_mul_le {k c b J : ℕ} {own : Finset κ} {below : Fin k → Finset κ} (h : #own * c ≤ b)
    (h' : ∀ i, #(below i) * c ≤ (k + 1) ^ J * b) : #(own ∪ univ.biUnion below) * c ≤ (k + 1) ^ (J + 1) * b :=
  calc _ ≤ #own * c + #(univ.biUnion below) * c := (Nat.mul_le_mul_right c (card_union_le ..)).trans_eq (add_mul ..)
    _ ≤ (k + 1) ^ J * b + #(univ : Finset (Fin k)) * ((k + 1) ^ J * b) :=
      Nat.add_le_add (h.trans (Nat.le_mul_of_pos_left _ (by positivity))) (card_biUnion_mul_le h')
    _ = _ := by rw [card_univ, Fintype.card_fin]; ring

/-- If one coordinate of a string is determined by the others, then the string lies in a fraction `1 / |Γ|` of all strings. -/
theorem card_mul_le_of_determined {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (S : Finset (ι → Γ)) (i : ι)
    (determined : ∀ g ∈ S, ∀ g' ∈ S, (∀ j ≠ i, g j = g' j) → g i = g' i) : #S * Fintype.card Γ ≤ Fintype.card (ι → Γ) := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun x => Function.update x.1 i x.2) (fun _ _ => mem_univ _) fun x hx y hy eq => ?_
  have others (j) (ne : j ≠ i) : x.1 j = y.1 j := by simpa [ne] using congrFun eq j
  refine Prod.ext (funext fun j => ?_) (by simpa using congrFun eq i)
  rcases eq_or_ne j i with rfl | ne
  exacts [determined _ (mem_product.1 hx).1 _ (mem_product.1 hy).1 others, others j ne]

end RamLinearTime.Certificate
