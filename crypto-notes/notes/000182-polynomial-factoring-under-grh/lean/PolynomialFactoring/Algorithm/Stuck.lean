import PolynomialFactoring.Algorithm.Coherent
import PolynomialFactoring.Background.Index

/-!
# Some rule always applies

Suppose that the counting rule does not apply, and that the points still form one class. If the width suffices, the
configuration on a fiber is not closed. This file reads that back in the whole family: some class is the graph of a
permutation, or two classes generate blocks with a small index.
-/

noncomputable section

namespace PolynomialFactoring

open Finset Relation Classical

namespace Family

variable {K : Type} [Field K] (F : Family K) (W : ℕ) (col : List K → ℕ) (s k k₁ k₂ : ℕ)

/-- The tuples of length `s` and color `k`. -/
def colorClass : Finset (List K) := (F.tuples W).filter fun u => u.length = s ∧ col u = k

/-- (No matchings) fails: the tuples `u a a'` of color `k`, with `u` of length `s`, describe a nontrivial permutation
`u a ↦ u a'` inside one class. -/
structure IsMatching : Prop where
  injOn : Set.InjOn (List.take (s + 1)) (F.colorClass W col (s + 2) k : Set (List K))
  image : (F.colorClass W col (s + 2) k).image (fun v => v.take s ++ v.drop (s + 1)) =
    (F.colorClass W col (s + 2) k).image (List.take (s + 1))
  moves : ∃ v ∈ F.colorClass W col (s + 2) k, v.take s ++ v.drop (s + 1) ≠ v.take (s + 1)
  one : ∃ i, ∀ v ∈ F.colorClass W col (s + 2) k, col (v.take (s + 1)) = i

/-- The pair of `s`-tuples `(x, y)` has color `k₁` or `k₂`. -/
def Linked (x y : List K) : Prop :=
  x.length = s ∧ y.length = s ∧ x ++ y ∈ F.tuples W ∧ (col (x ++ y) = k₁ ∨ col (x ++ y) = k₂)

/-- The equivalence relation on `s`-tuples that the pairs of the colors `k₁` and `k₂` generate. -/
abbrev Joined : List K → List K → Prop := EqvGen (F.Linked W col s k₁ k₂)

/-- (Large index) fails: among the `s`-tuples of color `k`, some block that `k₁` and `k₂` generate consists of between
`2` and `d` of the blocks that `k₁` generates alone. -/
def HasSmallIndex (d : ℕ) : Prop :=
  3 * s ≤ W ∧ ∃ u ∈ F.colorClass W col s k, (∀ v, F.Joined W col s k₁ k₂ u v → col v = k) ∧
    index (F.Joined W col s k₁ k₁) (F.Joined W col s k₁ k₂) u ∈ Set.Icc 2 d

variable {F W col s k k₁ k₂} {w : ℕ} {x : K}

/-! ## Matchings -/

/-- If `b` is in the class of `a` over `u`, and `u a` singles it out, then the class of `u a b` is a matching. -/
theorem Coherent.isMatching (h : F.Coherent W col) {u : List K} {a b : K} (room : 2 * (u.length + 2) ≤ W)
    (mem : u ++ [a] ++ [b] ∈ F.tuples W) (same : col (u ++ [b]) = col (u ++ [a])) (ne : b ≠ a)
    (unique : #(F.extensions W col (u ++ [a]) (col (u ++ [a] ++ [b]))) = 1) :
    F.IsMatching W col u.length (col (u ++ [a] ++ [b])) := by
  set R := F.colorClass W col (u.length + 2) (col (u ++ [a] ++ [b]))
  have memR {v : List K} (alike : F.Alike W col (u ++ [a] ++ [b]) v) : v ∈ R :=
    mem_filter.2 ⟨alike.right, by simp [← h.length_eq alike], alike.eq.symm⟩
  have shape : ∀ v ∈ R, ∃ u' a' b', v = u' ++ [a'] ++ [b'] ∧ u'.length = u.length ∧
      F.Alike W col (u ++ [a] ++ [b]) (u' ++ [a'] ++ [b']) := by
    intro v hv
    obtain ⟨hv, len, color⟩ := mem_filter.1 hv
    obtain ⟨a', b', last⟩ : ∃ a' b', v.drop u.length = [a', b'] := List.length_eq_two.1 (by simp [len])
    have eq : v = v.take u.length ++ [a'] ++ [b'] := by simpa [last] using (List.take_append_drop u.length v).symm
    exact ⟨_, a', b', eq, by simp [len], eq ▸ ⟨mem, hv, color.symm⟩⟩
  have first {u' : List K} (len : u'.length = u.length) (a' b' : K) :
      (u' ++ [a'] ++ [b']).take (u.length + 1) = u' ++ [a'] := List.take_left' (by simp [len])
  have second {u' : List K} (len : u'.length = u.length) (a' b' : K) :
      (u' ++ [a'] ++ [b']).take u.length ++ (u' ++ [a'] ++ [b']).drop (u.length + 1) = u' ++ [b'] := by
    rw [List.drop_left' (by simp [len]), List.append_assoc, List.take_left' len]
  refine ⟨fun v hv v' hv' eq => ?_, Subset.antisymm (image_subset_iff.2 fun v hv => ?_)
    (image_subset_iff.2 fun v hv => ?_), ⟨_, memR ⟨mem, mem, rfl⟩, by rw [first rfl, second rfl]; simpa using ne⟩,
    col (u ++ [a]), fun v hv => ?_⟩ <;> obtain ⟨u', a', b', rfl, len, alike⟩ := shape v hv
  · -- Like `u a`, the tuple `u' a'` has only one extension in the class.
    obtain ⟨u'', a'', b'', rfl, len', alike'⟩ := shape v' hv'
    rw [first len, first len'] at eq
    rw [← eq] at alike' ⊢
    rw [h.card_extensions (h.of_append_left alike rfl) (by simp; omega)] at unique
    rw [card_le_one.1 unique.le b' (mem_extensions.2 ⟨alike.right, alike.eq.symm⟩) b''
      (mem_extensions.2 ⟨alike'.right, alike'.eq.symm⟩)]
  · -- The target `u' b'` has the color of `u a`, so it is also a source.
    have target := h.of_append_left (h.swap_last alike room) rfl
    obtain ⟨c, next⟩ := h.extend ⟨(h.of_append_left alike rfl).left, target.right, same.symm.trans target.eq⟩ mem
    exact mem_image.2 ⟨_, memR next, by rw [first len, second len]⟩
  · -- The source `u' a'` has the color of `u b`, so it is also a target.
    have source := h.of_append_left alike rfl
    have swapped := h.swap_last alike room
    obtain ⟨c, previous⟩ :=
      h.extend ⟨(h.of_append_left swapped rfl).left, source.right, same.trans source.eq⟩ swapped.left
    exact mem_image.2 ⟨_, memR (h.swap_last previous room), by rw [first len, second len]⟩
  · rw [first len, (h.of_append_left alike rfl).eq]

/-- If the family has no matching, then the configuration on a fiber has none. -/
theorem Coherent.noMatchings (h : F.Coherent (2 * w) col) (hx : x ∈ F.points)
    (none : ∀ s k, ¬F.IsMatching (2 * w) col s k) (u : Fin s → F.fiber x) (a b : F.fiber x) (room : s + 2 ≤ w)
    (same : b ∈ (h.configuration hx).classOver u a) (ne : b ≠ a) :
    (h.configuration hx).classOver (Fin.snoc u a) b ≠ {b} := by
  intro unique
  replace same : col (entries (Fin.snoc u b)) = col (entries (Fin.snoc u a)) := same
  have mem := entries_mem (W := 2 * w) hx (Fin.snoc (Fin.snoc u a) b) (by omega)
  have count := (ncard_extensions (W := 2 * w) hx (Fin.snoc u a) (by omega)).symm.trans
    ((congrArg Set.ncard unique).trans (Set.ncard_singleton b))
  simp only [configuration, entries_snoc] at same mem count
  exact none _ _ (h.isMatching (by simp; omega) mem same (fun eq => ne (Subtype.ext eq)) count)

/-! ## Blocks -/

theorem Joined.add_color {u v : List K} (h : F.Joined W col s k₁ k₁ u v) : F.Joined W col s k₁ k₂ u v :=
  EqvGen.mono (fun _ _ ⟨left, right, mem, color⟩ => ⟨left, right, mem, .inl (or_self_iff.1 color)⟩) u v h

theorem entries_injective : (entries : (Fin s → F.fiber x) → List K).Injective :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun (List.ofFn_injective h) i)

theorem mem_range_entries {u : List K} :
    u ∈ Set.range (entries : (Fin s → F.fiber x) → List K) ↔ u.length = s ∧ ∀ y ∈ u, y ∈ F.fiber x := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨by simp, fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact (u i).2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨fun i => ⟨u[i], h _ (by simp)⟩, by simp [entries]⟩

/-- Linked tuples lie in one fiber. -/
theorem Linked.stays {u v : List K} (h : F.Linked W col s k₁ k₂ u v) :
    u ∈ Set.range (entries : (Fin s → F.fiber x) → List K) ↔
      v ∈ Set.range (entries : (Fin s → F.fiber x) → List K) := by
  obtain ⟨hu, hv, mem, -⟩ := h
  have along {p q : List K} (len : p.length = q.length) (hp : p ⊆ u ++ v) (hq : q ⊆ u ++ v)
      (inside : ∀ y ∈ p, y ∈ F.fiber x) (y : K) (hy : y ∈ q) : y ∈ F.fiber x := by
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (len ▸ List.length_pos_of_mem hy : 0 < p.length)
    exact fiber_eq (inside z hz) ▸ mem_fiber_of_mem mem (hp hz) (hq hy)
  rw [mem_range_entries, mem_range_entries, and_iff_right hu, and_iff_right hv]
  exact ⟨along (by omega) (by simp) (by simp), along (by omega) (by simp) (by simp)⟩

/-- An index is the same whether it is counted in the family or in the configuration on a fiber. -/
theorem Coherent.index_entries (h : F.Coherent (2 * w) col) (hx : x ∈ F.points) (room : s ≤ w)
    (u v₁ v₂ : Fin s → F.fiber x) :
    index (F.Joined (2 * w) col s (col (entries u ++ entries v₁)) (col (entries u ++ entries v₁)))
        (F.Joined (2 * w) col s (col (entries u ++ entries v₁)) (col (entries u ++ entries v₂))) (entries u) =
      index (EqvGen ((h.configuration hx).classOfPair u v₁))
        (EqvGen fun p q => (h.configuration hx).classOfPair u v₁ p q ∨ (h.configuration hx).classOfPair u v₂ p q)
        u := by
  have pair (p q : Fin s → F.fiber x) := entries_append_mem (W := 2 * w) hx p q (by omega)
  refine index_image entries_injective ?_ ?_ u <;>
    refine block_eq_image entries_injective (fun p q => ?_) fun _ _ => Linked.stays <;>
    simp [Linked, pair, Configuration.classOfPair, configuration, entries_append]

/-- Pairs from one class generate blocks inside that class. -/
theorem Coherent.color_eq_of_joined (h : F.Coherent W col) (hx : x ∈ F.points) (room : 3 * s ≤ W)
    {u v₁ v₂ : Fin s → F.fiber x} (same₁ : col (entries v₁) = col (entries u))
    (same₂ : col (entries v₂) = col (entries u)) (t : List K)
    (joined : F.Joined W col s (col (entries u ++ entries v₁)) (col (entries u ++ entries v₂)) (entries u) t) :
    col t = col (entries u) := by
  refine (iff_along_eqvGen (P := fun v => col v = col (entries u)) ?_ joined).1 rfl
  rintro p q ⟨hp, hq, mem, color⟩
  obtain ⟨v, same, color⟩ : ∃ v : Fin s → F.fiber x,
      col (entries v) = col (entries u) ∧ col (p ++ q) = col (entries u ++ entries v) :=
    color.elim (⟨v₁, same₁, ·⟩) (⟨v₂, same₂, ·⟩)
  have alike : F.Alike W col _ _ := ⟨mem, entries_append_mem hx u v (by omega), color⟩
  exact iff_of_true (h.of_append_left alike (by simpa)).eq
    ((h.of_append_right alike (by simpa) (by omega)).eq.trans same)

/-- **If the width suffices, and neither counting nor a permutation helps, then recursion does.** -/
theorem Coherent.exists_smallIndex {η : ℝ} {d : ℕ} (h : F.Coherent (2 * w) col) (one : F.OneClass col)
    (none : ∀ s k, ¬F.IsMatching (2 * w) col s k) (hx : x ∈ F.points) (two : 2 ≤ #(F.fiber x))
    (enough : WidthSuffices η w #(F.fiber x)) (hd : ∀ i : ℕ, i ≤ (#(F.fiber x) : ℝ) ^ (1 - η) → i ≤ d) :
    ∃ s k, ∃ p₁ ∈ F.tuples (2 * w), ∃ p₂ ∈ F.tuples (2 * w), F.HasSmallIndex (2 * w) col s k (col p₁) (col p₂) d := by
  by_contra large
  -- Otherwise the configuration on the fiber is closed,
  have closed : (h.configuration hx).IsClosed η := by
    refine ⟨h.noMatchings hx none, ?_⟩
    intro s u v₁ v₂ room same₁ same₂ R₁ R₂ i
    by_contra! small
    have pos : 0 < i := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, u, .refl u, rfl⟩
    refine large ⟨s, col (entries u), _, entries_append_mem hx u v₁ (by omega), _,
      entries_append_mem hx u v₂ (by omega), by omega, entries u,
      mem_filter.2 ⟨entries_mem hx u (by omega), length_entries u, rfl⟩,
      h.color_eq_of_joined hx (by omega) same₁ same₂, ?_⟩
    rw [h.index_entries hx (by omega)]
    exact ⟨show 2 ≤ i by omega, hd i (by simpa using small.2)⟩
  -- so it tells its points apart. But there are two of them, and they have the same color.
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.1 two
  refine ne (congrArg Subtype.val (enough _ _ (Fintype.card_coe _) closed ⟨a, ha⟩ ⟨b, hb⟩ ?_))
  simpa [configuration, entries] using one b (mem_fiber.1 hb).1 a (mem_fiber.1 ha).1

end Family

end PolynomialFactoring
