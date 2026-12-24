import GraphIsomorphism.Configurations.Definitions

/-!
# The first four guesses

The tuples of a query first differ at some length between two and six. After at most four points are fixed, the
difference shows in the pairs of the other points, while these points still look alike.
-/

noncomputable section

namespace GraphIsomorphism

variable {V C : Type}

/-- A coloring of pairs, in which the points outside `S` are fixed, those in `S` look alike, and the pairs in `S` do
not. -/
structure Regular (c : V → V → C) (S : Set V) : Prop where
  /-- The color of a pair tells whether its points are equal, and names the second one if it is fixed. -/
  pattern {a b a' b' : V} : c a b = c a' b' → (a = b ↔ a' = b') ∧ (b ∉ S → b = b')
  /-- It determines the color of the reversed pair. -/
  reverse {a b a' b' : V} : c a b = c a' b' → c b a = c b' a'
  /-- Each color is a regular digraph. -/
  degree : ∀ a ∈ S, ∀ a' ∈ S, ∀ k, {b | c a b = k}.ncard = {b | c a' b = k}.ncard
  /-- Pairs of the same color lie in the same kinds of triangle. -/
  triangle {a b a' b' : V} : c a b = c a' b' → ∀ w, ∃ w', c a w = c a' w' ∧ c w b = c w' b'
  /-- The pairs of distinct points have more than one color. -/
  differ : ∀ k, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ c a b ≠ k

variable [Fintype V] {χ : List V → C} {u : List V}

/-- Tuples of the same color can be extended to the same colors. -/
private theorem exists_extension (h : IsCoherent 7 χ) {s t : List V} (hs : s.length < 7) (ht : t.length < 7)
    (eq : χ s = χ t) (a : V) : ∃ b, χ (a :: s) = χ (b :: t) := by
  have pos : 0 < {b | χ (b :: s) = χ (a :: s)}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨a, rfl⟩
  rw [h.ncard_eq hs ht eq, Set.ncard_pos (Set.toFinite _)] at pos
  exact pos.imp fun _ => Eq.symm

omit [Fintype V] in
/-- Condition (b) for the colors over `u`. -/
private theorem rearrange_over (h : IsCoherent 7 χ) (short : u.length ≤ 4) (z z' : List (V × V))
    (eq : χ (z.map Prod.fst ++ u) = χ (z.map Prod.snd ++ u)) (ok : z' ⊆ z ∧ z.length ≤ 3 ∧ z'.length ≤ 3 := by simp) :
    χ (z'.map Prod.fst ++ u) = χ (z'.map Prod.snd ++ u) := by
  have zip : (z.map Prod.fst ++ u).zip (z.map Prod.snd ++ u) = z ++ u.map fun a => (a, a) := by
    rw [List.zip_append (by simp)]
    simp [List.zip_eq_zipWith]
  simpa [Function.comp_def] using h.rearrange (by simp; omega) (by simp; omega) eq (z' ++ u.map fun a => (a, a))
    (zip ▸ List.append_subset.2 ⟨List.subset_append_of_subset_left _ ok.1, List.subset_append_right ..⟩)
    (by simp; omega)

/-- Over at most four points, the colors of the pairs of a query are regular. -/
theorem IsQuery.exists_regular (h : IsQuery χ) :
    ∃ u : List V, u.length ≤ 4 ∧ Regular (fun a b => χ (b :: a :: u)) {a | a ∉ u} := by
  -- The tuples first differ at length `l + 2`.
  obtain ⟨l, le, alike, differ⟩ : ∃ l ≤ 4, Homogeneous χ (l + 1) .univ ∧ ¬Homogeneous χ (l + 2) .univ := by
    by_contra! step
    exact h.differ (step 4 le_rfl (step 3 (by omega) (step 2 (by omega)
      (step 1 (by omega) (step 0 (by omega) h.alike)))))
  replace h := h.coherent
  simp only [Homogeneous, Finset.mem_univ, implies_true, forall_const] at alike differ
  push Not at differ
  -- Take two that differ, `b :: a :: u` and `b' :: a' :: u'`, and fix `u`.
  obtain ⟨s, t, hs, ht, len, same, ne⟩ := differ
  have long : l + 1 < s.length := not_le.1 fun le => ne (alike s t hs ht le same)
  obtain _ | ⟨b, _ | ⟨a, u⟩⟩ := s <;> obtain _ | ⟨b', _ | ⟨a', u'⟩⟩ := t <;>
    simp only [List.length_cons, List.length_nil] at len long same <;> try omega
  have short : u.length ≤ 4 := by omega
  obtain ⟨hb, hs⟩ := List.nodup_cons.1 hs
  obtain ⟨ha, hu⟩ := List.nodup_cons.1 hs
  obtain ⟨hb', ht⟩ := List.nodup_cons.1 ht
  refine ⟨u, short, fun {a b a' b'} eq => ?_, fun {a b a' b'} eq => ?_, fun a ha a' ha' => ?_,
    fun {a b a' b'} eq w => ?_, fun k => ?_⟩
  · have iff := h.eq_iff (by simp; omega) (by simp; omega) eq
    refine ⟨iff (a, a') (by simp) (b, b') (by simp), fun mem => ((iff (b, b') (by simp) (b, b) ?_).1 rfl).symm⟩
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (show _ ∈ u.zip u by
      simpa [List.zip_eq_zipWith] using mem))
  · exact rearrange_over h short [(b, b'), (a, a')] [(a, a'), (b, b')] eq
  · exact h.ncard_eq (by simp; omega) (by simp; omega)
      (alike _ _ (List.nodup_cons.2 ⟨ha, hu⟩) (List.nodup_cons.2 ⟨ha', hu⟩) (by simp; omega) rfl)
  · obtain ⟨w', eq⟩ := exists_extension h (by simp; omega) (by simp; omega) eq w
    exact ⟨w', rearrange_over h short [(w, w'), (b, b'), (a, a')] [(w, w'), (a, a')] eq,
      rearrange_over h short [(w, w'), (b, b'), (a, a')] [(b, b'), (w, w')] eq⟩
  -- Both colors occur on extensions of the same shorter tuple.
  obtain ⟨w, eq⟩ := exists_extension h (by simp; omega) (by simp; omega)
    (alike _ _ ht hs (by simp; omega) (by simp; omega)) b'
  have hw : w ∉ a :: u := fun mem => by
    rw [← List.map_snd_zip (l₁ := a' :: u') (l₂ := a :: u) (by simp; omega)] at mem
    obtain ⟨p, hp, e⟩ := List.mem_map.1 mem
    have : p.1 = b' :=
      (h.eq_iff (by simp; omega) (by simp; omega) eq p (List.mem_cons_of_mem _ hp) (b', w) (by simp)).2 e
    exact hb' (this ▸ (List.of_mem_zip hp).1)
  rw [List.mem_cons, not_or] at hw hb
  by_cases e : χ (b :: a :: u) = k
  · exact ⟨a, ha, w, hw.2, Ne.symm hw.1, fun e' => ne (e.trans (eq.trans e').symm)⟩
  · exact ⟨a, ha, b, hb.2, Ne.symm hb.1, e⟩

end GraphIsomorphism
