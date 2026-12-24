import ShannonKEM.Specification.Fields.SymbolSums
import ShannonKEM.DecryptionFailures.Steps.BlockBounds
import ShannonKEM.Specification.Sampler.FromRanks
/-! This file proves elementary lemmas for ranking the symbols of an inner block: some facts about
the number `cn p` of elements that satisfy `p`, and that a symbol is determined by its integer
value. Its main lemma, `kth_spec`, says that if at least `k` symbols have metric at most `y`, then
the `k`th least metric `kthMetric s k` is at most `y`, and at least `k` symbols have metric at most
`kthMetric s k`. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting Sum
variable {α β : Type} {h u m : ℕ}
theorem cn_inj [Finite β] {p : α → Prop} {q : β → Prop} (e : α → β)
    (i : ∀ a a', e a = e a' → a = a') (w : ∀ a, p a → q (e a)) : cn p ≤ cn q :=
  Nat.card_le_card_of_injective _ (Subtype.map_injective w i)
theorem cn_one [Finite α] {p : α → Prop} {a : α} (w : p a) : 1 ≤ cn p :=
  Finite.card_pos_iff.2 ⟨⟨a, w⟩⟩
theorem cn_two [Finite α] {p : α → Prop} {a b : α} (n : a ≠ b) (w : p a) (w' : p b) : 2 ≤ cn p :=
  Finite.one_lt_card_iff_nontrivial.2 ⟨⟨a, w⟩, ⟨b, w'⟩, fun e => n (congrArg Subtype.val e)⟩
theorem some_of [Finite α] {p : α → Prop} (w : 1 ≤ cn p) : ∃ a, p a :=
  nonempty_subtype.1 (Finite.card_pos_iff.1 w)
theorem other_of [Finite α] {p : α → Prop} (w : 2 ≤ cn p) (a : α) : ∃ b, b ≠ a ∧ p b := by
  have : Nontrivial {b // p b} := Finite.one_lt_card_iff_nontrivial.1 w
  obtain ⟨b, ne⟩ := (Subtype.val_injective (p := p)).exists_ne a
  exact ⟨b, ne, b.2⟩
/-- The `k`th least metric is the least bound that `k` symbols meet. -/
theorem kth_spec {s : Symbol h → ℕ} {k y : ℕ} (w : k ≤ cn fun a => s a ≤ y) :
    kthMetric s k ≤ y ∧ k ≤ cn fun a => s a ≤ kthMetric s k := by
  rw [kthMetric_eq]
  exact ⟨Nat.sInf_le w, Nat.sInf_mem (s := {y | k ≤ cn fun a => s a ≤ y}) ⟨y, w⟩⟩
theorem val_inj {a b : Symbol h} (e : val a = val b) : a = b := funext fun i => by simpa only [bitAt, dite_eq_left i.2] using (Scheme.num_inj _ _ _).1 e i i.2
end ShannonKEM.ReedSolomon
