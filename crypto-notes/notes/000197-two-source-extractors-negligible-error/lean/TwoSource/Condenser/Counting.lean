import TwoSource.Basic

/-!
# Sets with few elements

All counting in the analysis of the condenser is from above, and takes place in infinite types such as that of the
labels.
-/

noncomputable section

namespace TwoSource

variable {α β : Type} {P Q : α → Prop} {N M : ℕ}

/-- At most `N` elements have the property `P`. -/
def AtMost (N : ℕ) (P : α → Prop) : Prop := {a | P a}.encard ≤ N

theorem atMost_mem {B : Finset α} (h : B.card ≤ N) : AtMost N (· ∈ B) :=
  (Set.encard_coe_eq_coe_finsetCard B).trans_le (Nat.cast_le.2 h)

theorem atMost_of_forall_not (h : ∀ a, ¬P a) : AtMost N P := by simp [AtMost, h]

theorem atMost_lt (N : ℕ) : AtMost N (· < N) := (Set.Nat.encard_range N).le

theorem atMost_card [Fintype α] (h : Fintype.card α ≤ N) : AtMost N fun _ : α => True := by simpa [AtMost] using h

theorem atMost_iff_card_filter {P : ℕ → Prop} [DecidablePred P] :
    AtMost N (fun a => a < M ∧ P a) ↔ ((Finset.range M).filter P).card ≤ N := by
  rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
  simp [AtMost]

namespace AtMost

theorem exists_finset (h : AtMost N P) : ∃ B : Finset α, B.card ≤ N ∧ ∀ a, P a ↔ a ∈ B :=
  have finite := Set.finite_of_encard_le_coe h
  ⟨finite.toFinset, Nat.cast_le.1 (finite.encard_eq_coe_toFinset_card.ge.trans h), by simp⟩

theorem mono (h : AtMost N P) (le : N ≤ M) : AtMost M P := le_trans h (Nat.cast_le.2 le)

theorem subset (h : AtMost N P) (sub : ∀ a, Q a → P a) : AtMost N Q := (Set.encard_le_encard sub).trans h

theorem or (hP : AtMost N P) (hQ : AtMost M Q) : AtMost (N + M) fun a => P a ∨ Q a :=
  (Set.encard_union_le _ _).trans (add_le_add hP hQ)

theorem of_injOn {R : β → Prop} (h : AtMost N P) (f : β → α) (maps : ∀ b, R b → P (f b))
    (injective : Set.InjOn f {b | R b}) : AtMost N R := (Set.encard_le_encard_of_injOn maps injective).trans h

theorem image (h : AtMost N P) (f : α → β) : AtMost N fun b => ∃ a, P a ∧ f a = b := (Set.encard_image_le f _).trans h

/-- A choice among `N`, followed by a choice among `M`. -/
theorem bind {R : α → β → Prop} (hP : AtMost N P) (hR : ∀ a, P a → AtMost M (R a)) :
    AtMost (N * M) fun b => ∃ a, P a ∧ R a b := by
  obtain ⟨B, card, mem⟩ := hP.exists_finset
  calc {b | ∃ a, P a ∧ R a b}.encard = (⋃ a ∈ B, {b | R a b}).encard := congrArg _ (by ext; simp [mem])
    _ ≤ B.card • (M : ℕ∞) :=
        (B.set_encard_biUnion_le _).trans (B.sum_le_card_nsmul _ _ fun a ha => hR a ((mem a).2 ha))
    _ ≤ (N * M : ℕ) := by rw [nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right M card

end AtMost

end TwoSource
