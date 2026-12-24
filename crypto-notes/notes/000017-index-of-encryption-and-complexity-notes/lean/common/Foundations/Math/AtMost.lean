import Foundations.Math.Counting

/-! Finite sets of bounded cardinality. -/

noncomputable section

namespace Pke

variable {α β : Type}

/-- `s` is a finite set of cardinality at most `n`. -/
structure AtMost (s : Set α) (n : ℕ) : Prop where
  finite : s.Finite
  ncard_le : s.ncard ≤ n

namespace AtMost

variable {s s' : Set α} {r : Set β} {n n' U : ℕ}

theorem mono (h : AtMost s n) (hs : s' ⊆ s) (hn : n ≤ n') : AtMost s' n' :=
  ⟨h.finite.subset hs, (Set.ncard_le_ncard hs h.finite).trans (h.ncard_le.trans hn)⟩

theorem le (h : AtMost s n) (hn : n ≤ n') : AtMost s n' := h.mono subset_rfl hn

theorem univ [Finite α] (h : Nat.card α ≤ n) : AtMost (Set.univ : Set α) n :=
  ⟨Set.finite_univ, (Set.ncard_univ α).trans_le h⟩

theorem singleton (a : α) : AtMost {a} 1 := ⟨Set.finite_singleton a, (Set.ncard_singleton a).le⟩

theorem Iio (n : ℕ) : AtMost (Set.Iio n) n := by
  rw [← Finset.coe_range]
  exact ⟨Finset.finite_toSet _, (Set.ncard_coe_finset _).trans_le (Finset.card_range n).le⟩

theorem union (h : AtMost s n) (h' : AtMost s' n') : AtMost (s ∪ s') (n + n') :=
  ⟨h.finite.union h'.finite, (Set.ncard_union_le s s').trans (Nat.add_le_add h.ncard_le h'.ncard_le)⟩

theorem union_pow {e e' : ℕ} (h : AtMost s (U ^ e)) (h' : AtMost s' (U ^ e')) (he : e ≤ e') (hU : 2 ≤ U) :
    AtMost (s ∪ s') (U ^ (e' + 1)) := by
  have : U ^ e ≤ U ^ e' := Nat.pow_le_pow_right (by omega) he
  have : U ^ e' * 2 ≤ U ^ e' * U := Nat.mul_le_mul_left _ hU
  exact (h.union h').le (by rw [pow_succ]; omega)

theorem image (h : AtMost s n) (f : α → β) : AtMost (f '' s) n :=
  ⟨h.finite.image f, (Set.ncard_image_le h.finite).trans h.ncard_le⟩

theorem range [Finite α] (h : Nat.card α ≤ n) (f : α → β) : AtMost (Set.range f) n :=
  Set.image_univ ▸ (univ h).image f

/-- A set covered by at most `n` sets, each with at most `n'` elements, has at most `n * n'` elements. -/
theorem cover (h : AtMost s n) {f : α → Set β} (hf : ∀ a ∈ s, AtMost (f a) n') (hr : ∀ b ∈ r, ∃ a ∈ s, b ∈ f a) :
    AtMost r (n * n') :=
  mono ⟨h.finite.biUnion fun a ha => (hf a ha).finite, ncard_biUnion_le_mul h.finite fun a ha => (hf a ha).ncard_le⟩
    (fun b hb => by simpa using hr b hb) (Nat.mul_le_mul_right _ h.ncard_le)

/-- A bound on the number of words of a given length. -/
theorem words (h : AtMost s n) (i : ℕ) : AtMost {w : List α | w.length = i ∧ ∀ a ∈ w, a ∈ s} (n ^ i) := by
  induction i with
  | zero => exact (singleton []).mono (fun w hw => List.eq_nil_of_length_eq_zero hw.1) le_rfl
  | succ i ih =>
    refine pow_succ n i ▸ ih.cover (fun w _ => h.image (· :: w)) ?_
    rintro (_ | ⟨a, w⟩) ⟨hl, hw⟩
    · cases hl
    · rw [List.forall_mem_cons] at hw
      exact ⟨w, ⟨Nat.succ.inj hl, hw.2⟩, a, hw.1, rfl⟩

/-- A bound on the number of subsets of bounded cardinality. -/
theorem subsets (h : AtMost s n) (i : ℕ) : AtMost {θ : Finset α | ↑θ ⊆ s ∧ θ.card ≤ i} ((n + 1) ^ i) := by
  obtain ⟨hs, hn⟩ := h
  lift s to Finset α using hs
  classical
  refine mono (s := ↑(s.powerset.filter fun θ => θ.card ≤ i)) ⟨Finset.finite_toSet _, ?_⟩
    (fun θ hθ => by simpa using hθ) le_rfl
  rw [Set.ncard_coe_finset] at hn ⊢
  exact (card_filter_powerset_card_le s i).trans (Nat.pow_le_pow_left (by omega) i)

theorem subsets_pow {e : ℕ} (h : AtMost s (U ^ e)) (hU : 2 ≤ U) (i : ℕ) :
    AtMost {θ : Finset α | ↑θ ⊆ s ∧ θ.card ≤ i} (U ^ ((e + 1) * i)) := by
  have : 1 ≤ U ^ e := Nat.one_le_pow _ _ (by omega)
  have : U ^ e * 2 ≤ U ^ e * U := Nat.mul_le_mul_left _ hU
  exact (h.subsets i).le (pow_mul U _ i ▸ Nat.pow_le_pow_left (by rw [pow_succ]; omega) i)

/-- The cardinality bound, stated for the set regarded as a subtype. -/
theorem card_le (h : AtMost s n) : Nat.card s ≤ n := (Nat.card_coe_set_eq s).trans_le h.ncard_le

end AtMost

end Pke
