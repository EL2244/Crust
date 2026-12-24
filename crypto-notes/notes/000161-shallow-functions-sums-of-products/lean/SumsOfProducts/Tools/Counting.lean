import Mathlib

/-! # Short lists, and changes of scale -/

namespace SumsOfProducts

open Filter

variable {α ι : Type*}

theorem ncard_range_le [Fintype ι] (g : ι → α) : (Set.range g).ncard ≤ Fintype.card ι :=
  (Finite.card_range_le g).trans_eq Nat.card_eq_fintype_card

theorem ncard_biUnion_le {s : Finset ι} {A : ι → Set α} {m : ℕ} (h : ∀ i ∈ s, (A i).ncard ≤ m) :
    (⋃ i ∈ s, A i).ncard ≤ s.card * m :=
  (s.set_ncard_biUnion_le A).trans (s.sum_le_card_nsmul _ m h)

theorem ncard_iUnion_le [Fintype ι] {A : ι → Set α} {m : ℕ} (h : ∀ i, (A i).ncard ≤ m) :
    (⋃ i, A i).ncard ≤ Fintype.card ι * m := by
  simpa using ncard_biUnion_le (s := Finset.univ) fun i _ => h i

/-- `Γ` is a list of at most `m` members of `S`. The order of a list never matters, so it is kept as a set. -/
structure IsList (m : ℕ) (S Γ : Set α) : Prop where
  finite : Γ.Finite
  length_le : Γ.ncard ≤ m
  subset : Γ ⊆ S

namespace IsList

variable {m m' : ℕ} {S S' Γ Γ' : Set α}

theorem mono (h : IsList m S Γ) (hm : m ≤ m') (hS : S ⊆ S') : IsList m' S' Γ :=
  ⟨h.finite, h.length_le.trans hm, h.subset.trans hS⟩

theorem empty : IsList m S ∅ := ⟨Set.finite_empty, by simp, Set.empty_subset _⟩

theorem singleton {a : α} (hm : 0 < m) (ha : a ∈ S) : IsList m S {a} :=
  ⟨Set.finite_singleton a, (Set.ncard_singleton a).trans_le hm, Set.singleton_subset_iff.2 ha⟩

theorem range [Fintype ι] {g : ι → α} (hm : Fintype.card ι ≤ m) (h : ∀ i, g i ∈ S) : IsList m S (Set.range g) :=
  ⟨Set.finite_range g, (ncard_range_le g).trans hm, Set.range_subset_iff.2 h⟩

theorem union (h : IsList m S Γ) (h' : IsList m' S Γ') : IsList (m + m') S (Γ ∪ Γ') :=
  ⟨h.finite.union h'.finite, (Set.ncard_union_le _ _).trans (Nat.add_le_add h.length_le h'.length_le),
    Set.union_subset h.subset h'.subset⟩

theorem iUnion [Fintype ι] {Γ : ι → Set α} (h : ∀ i, IsList m S (Γ i)) : IsList (Fintype.card ι * m) S (⋃ i, Γ i) :=
  ⟨Set.finite_iUnion fun i => (h i).finite, ncard_iUnion_le fun i => (h i).length_le,
    Set.iUnion_subset fun i => (h i).subset⟩

/-- Number the entries of a list, after lengthening it by zeros. -/
theorem exists_tuple [Zero α] (h : IsList m S Γ) (h0 : 0 ∈ S) : ∃ g : Fin m → α, (∀ i, g i ∈ S) ∧ Γ ⊆ Set.range g := by
  have := h.finite.fintype
  obtain ⟨e⟩ : Nonempty (Γ ↪ Fin m) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact h.length_le
  refine ⟨Function.extend e Subtype.val 0, fun i => ?_, fun a ha => ⟨e ⟨a, ha⟩, e.injective.extend_apply ..⟩⟩
  obtain ⟨a, rfl⟩ | unused := em (∃ a, e a = i)
  · rw [e.injective.extend_apply]
    exact h.subset a.2
  · rwa [Function.extend_apply' _ _ _ unused]

end IsList

/-- Passing from the scale `u` to a scale `t` that is about its `κ`-th root. The new scale is a power of two, so that
there is a field with `t` elements, and it is as large as one likes if `u` is large. -/
theorem eventually_exists_root {κ : ℕ} (hκ : 0 < κ) {large : ℕ → Prop} (h : ∀ᶠ t in atTop, large t) :
    ∀ᶠ u : ℕ in atTop, ∃ t, large t ∧ (∃ a ≠ 0, t = 2 ^ a) ∧ t ^ κ ≤ u ∧ u ≤ t ^ (2 * κ) := by
  obtain ⟨t₀, h⟩ := eventually_atTop.1 h
  have base : 1 < 2 ^ κ := Nat.one_lt_two_pow hκ.ne'
  filter_upwards [eventually_ge_atTop ((2 ^ κ) ^ (t₀ + 1))] with u hu
  have pos : u ≠ 0 := (lt_of_lt_of_le (by positivity) hu).ne'
  have big : t₀ + 1 ≤ Nat.log (2 ^ κ) u := Nat.le_log_of_pow_le base hu
  refine ⟨2 ^ Nat.log (2 ^ κ) u, h _ (le_trans (by omega) Nat.lt_two_pow_self.le), ⟨_, by omega, rfl⟩, ?_, ?_⟩
  · rw [pow_right_comm]
    exact Nat.pow_log_le_self _ pos
  · refine (Nat.lt_pow_succ_log_self base u).le.trans ?_
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by simp only [Nat.succ_eq_add_one]; nlinarith)

end SumsOfProducts
