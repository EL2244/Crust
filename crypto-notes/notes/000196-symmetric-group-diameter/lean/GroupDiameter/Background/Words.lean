import GroupDiameter.Definitions
import Shared.Algebra.Groups.WordLength
import Shared.Probability.Basic

/-! # Products of generators -/

open SimpleGraph
open scoped Pointwise

namespace GroupDiameter

variable {G : Type*} [Group G] {S : Set G} {g g' : G} {d d' : ℝ}

/-- A product of at most `d` elements of `S` is the value of a word of length at most `d`, without inverses. -/
theorem isProductOfAtMost_iff_exists_list :
    IsProductOfAtMost d S g ↔ ∃ w : List G, w.length ≤ d ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = g := by
  constructor
  · rintro ⟨k, short, mem⟩
    obtain ⟨letter, prod⟩ := Set.mem_pow.1 mem
    exact ⟨_, by simpa using short, by simp, prod⟩
  · rintro ⟨w, short, mem, rfl⟩
    exact ⟨w.length, short, Set.mem_pow.2 ⟨fun i => ⟨w.get i, mem _ (w.get_mem i)⟩, by simp⟩⟩

namespace IsProductOfAtMost

theorem mono (h : IsProductOfAtMost d S g) (le : d ≤ d') : IsProductOfAtMost d' S g :=
  h.imp fun _ hk => ⟨hk.1.trans le, hk.2⟩

theorem mul (h : IsProductOfAtMost d S g) (h' : IsProductOfAtMost d' S g') : IsProductOfAtMost (d + d') S (g * g') := by
  obtain ⟨k, short, mem⟩ := h
  obtain ⟨k', short', mem'⟩ := h'
  exact ⟨k + k', by simpa using add_le_add short short', pow_add S k k' ▸ Set.mul_mem_mul mem mem'⟩

theorem mem_closure (h : IsProductOfAtMost d S g) : g ∈ Subgroup.closure S :=
  h.elim fun _ hk => Subgroup.pow_subset Subgroup.subset_closure hk.2

theorem of_step (h : g ∈ insert 1 S) : IsProductOfAtMost 1 S g := by
  obtain rfl | h := h
  exacts [⟨0, by simp⟩, ⟨1, by simpa⟩]

/-- A product can be found in a larger group. -/
theorem of_image {H : Type*} [Group H] {f : G →* H} (injective : Function.Injective f)
    (h : IsProductOfAtMost d (f '' S) (f g)) : IsProductOfAtMost d S g := by
  simpa only [IsProductOfAtMost, ← Set.image_pow, injective.mem_set_image] using h

/-- Whatever a lazy walk can reach in `m` steps is a product of at most `m` generators. -/
theorem of_walk {μ : Law G} (steps : ↑μ.support ⊆ insert 1 S) {m : ℕ} (h : g ∈ (μ ^ m).support) :
    IsProductOfAtMost m S g := by
  induction m generalizing g with
  | zero => exact ⟨0, le_rfl, Finset.mem_singleton.1 (Law.support_pure (1 : G) ▸ h)⟩
  | succ m ih =>
    obtain ⟨g, hg, last⟩ := Law.mem_support_bind.1 (pow_succ μ m ▸ h)
    obtain ⟨s, hs, rfl⟩ := Law.mem_support_map.1 last
    exact_mod_cast (ih hg).mul (of_step (steps hs))

/-- The directed diameter is at most the order of the group. -/
theorem card [Finite G] (h : g ∈ Subgroup.closure S) : IsProductOfAtMost (Nat.card G) S g := by
  obtain ⟨w, short, mem, prod⟩ := Group.exists_list_prod_eq (Subgroup.closure_closure_coe_preimage (k := S)) ⟨g, h⟩
  refine isProductOfAtMost_iff_exists_list.2
    ⟨w.map (Subgroup.subtype _), ?_, List.forall_mem_map.2 mem, by rw [← map_list_prod, prod]; rfl⟩
  rw [List.length_map, Nat.cast_le]
  exact short.le.trans (Subgroup.card_le_card_group _)

/-- A bound on the directed diameter bounds the diameter of the Cayley graph. -/
theorem ediam_le (h : ∀ g, IsProductOfAtMost d S g) : (mulCayley S).ediam ≤ ⌊d⌋₊ := by
  have step (u : G) {s : G} (hs : s ∈ S) : (mulCayley S).edist u (u * s) ≤ 1 :=
    edist_le_one_iff_adj_or_eq.2 (or_iff_not_imp_right.2 fun ne => (mulCayley_adj' ..).2 ⟨ne, s, hs, .inl rfl⟩)
  have path (u : G) (k : ℕ) : ∀ g ∈ S ^ k, (mulCayley S).edist u (u * g) ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rintro _ ⟨g, hg, s, hs, rfl⟩
      simpa only [mul_assoc, Nat.cast_succ] using SimpleGraph.edist_triangle.trans (add_le_add (ih g hg) (step _ hs))
  refine ediam_le_of_edist_le fun u v => ?_
  obtain ⟨k, short, mem⟩ := h (u⁻¹ * v)
  simpa only [mul_inv_cancel_left] using (path u k _ mem).trans (Nat.cast_le.2 (Nat.le_floor short))

end IsProductOfAtMost

end GroupDiameter
