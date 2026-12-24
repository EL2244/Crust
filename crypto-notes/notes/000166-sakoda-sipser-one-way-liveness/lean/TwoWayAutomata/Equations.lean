import TwoWayAutomata.BetterExponent

/-!
# From a system of equations to a linear cover (Sections 3.3 and 3.4)

The paper proves Lemma 3.3 and Proposition 3.5 for the equations of an automaton, and remarks in Section 6 that the
proofs apply to any system of equations. We prove them in that generality.
-/

namespace TwoWayAutomata.LinearSystem

open BoolMatrix Module

variable {F α V H : Type} [Field F] [AddCommGroup V] [Module F V] (S : LinearSystem F α V)

/-- **Definition 3.2.** The relation `R_w` says which vectors at the left end of `w` go with which at its right end. -/
def relation (w : List α) : LinearRelation F V := (w.map fun a => ⟨S.letter a⟩).prod

theorem relation_append (w w' : List α) : S.relation (w ++ w') = S.relation w * S.relation w' := by
  simp only [relation, List.map_append, List.prod_append]

theorem solvable_iff (w : List α) :
    S.Solvable w ↔ ∃ ξ η, (1, ξ) ∈ S.leftEnd ∧ (ξ, η) ∈ S.relation w ∧ η ∈ S.rightEnd := by
  -- A solution is a path in a layered graph whose lanes are the vectors.
  let layer (a : α) : BoolMatrix V := S.letter a
  have : (w.map layer).prod = S.relation w := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [List.map_cons, List.prod_cons, ih]; rfl
  exact (exists_path_iff layer w (fun ξ => (1, ξ) ∈ S.leftEnd) (· ∈ S.rightEnd)).trans (by rw [this]; rfl)

variable {S} in
/-- **Lemma 3.3.** If `R_w ⊆ R_w'`, then `w'` can replace `w` in any solution. -/
theorem Solvable.replace {t w w' t' : List α} (h : S.Solvable (t ++ w ++ t')) (le : S.relation w ≤ S.relation w') :
    S.Solvable (t ++ w' ++ t') := by
  rw [solvable_iff, relation_append, relation_append] at h ⊢
  obtain ⟨ξ, η, left, ⟨η', ⟨ξ', before, middle⟩, after⟩, right⟩ := h
  exact ⟨ξ, η, left, ⟨η', ⟨ξ', before, le middle⟩, after⟩, right⟩

/-- **Proposition 3.5.** Let every product of elementary matrices be spelled by some word. If the system is solvable on
exactly the words that are not live, then the relations of the words form a linear cover, with `R_w` a lift of
`π(w)`. -/
def cover [Finite H] (layer : α → BoolMatrix H) (spelled : ∀ A ∈ elementary H, ∃ w : List α, (w.map layer).prod = A)
    (hS : ∀ w, S.Solvable w ↔ (w.map layer).prod = ∅) : LinearCover F V H where
  Lifts x A := ∃ w, S.relation w = x ∧ (w.map layer).prod = A
  lifts_mul := by
    rintro _ _ _ _ ⟨w, rfl, rfl⟩ ⟨w', rfl, rfl⟩
    exact ⟨w ++ w', S.relation_append w w', by simp⟩
  exists_lift hA := have ⟨w, hw⟩ := spelled _ hA; ⟨_, w, rfl, hw⟩
  reverses := by
    rintro _ _ _ _ ⟨w, rfl, rfl⟩ ⟨w', rfl, rfl⟩ le ⟨u, v⟩
    -- Between a prefix that keeps only the lane `u` and a suffix that keeps only `v`, a word is live if it joins them.
    obtain ⟨t, ht⟩ := spelled _ (diagonal_mem {u})
    obtain ⟨t', ht'⟩ := spelled _ (diagonal_mem {v})
    have test (w : List α) : S.Solvable (t ++ w ++ t') ↔ (u, v) ∉ (w.map layer).prod := by
      rw [hS, ← not_iff_not, ← ne_eq, ne_empty_iff]
      simp only [List.map_append, List.prod_append, ht, ht', BoolMatrix.mem_mul, mem_diagonal, Set.mem_singleton_iff,
        not_not]
      exact ⟨by grind, fun h => ⟨u, v, v, ⟨u, ⟨rfl, rfl⟩, h⟩, rfl, rfl⟩⟩
    rw [← not_imp_not, ← test, ← test]
    exact fun h => h.replace le

/-- Over an alphabet that has the four letters, equations for liveness give a linear cover. -/
theorem nonempty_cover {h : ℕ} [NeZero h] (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h))
    (four : fourLetters h ⊆ Set.range layer) (hS : ∀ w, S.Solvable w ↔ (w.map layer).prod = ∅) :
    Nonempty (LinearCover F V (Fin h)) :=
  ⟨S.cover layer (fun _ => exists_word hh layer four) hS⟩

/-- Equations for liveness need exponential dimension, over any finite field and any alphabet that has the four
letters. -/
theorem two_pow_le_finrank [Finite V] {h : ℕ} [NeZero h] (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h))
    (four : fourLetters h ⊆ Set.range layer) (hS : ∀ w, S.Solvable w ↔ (w.map layer).prod = ∅) :
    2 ^ ((h - 2) / 7) ≤ finrank F V := by
  obtain ⟨C⟩ := S.nonempty_cover hh layer four hS
  simpa using C.two_pow_le_finrank (by simpa using hh)

/-- The same with the better exponent. -/
theorem rpow_le_finrank [Finite V] {h : ℕ} [NeZero h] (hh : 2 ≤ h) (layer : α → BoolMatrix (Fin h))
    (four : fourLetters h ⊆ Set.range layer) (hS : ∀ w, S.Solvable w ↔ (w.map layer).prod = ∅) :
    (2 : ℝ) ^ (2 * (h - 10 : ℝ) / 7) ≤ finrank F V := by
  obtain ⟨C⟩ := S.nonempty_cover hh layer four hS
  simpa using C.rpow_le_finrank (by simpa using hh)

/-- A system can be written in coordinates. -/
theorem exists_coordinates [FiniteDimensional F V] {d : ℕ} (hd : finrank F V = d) :
    ∃ S' : LinearSystem F α (Fin d → F), ∀ w, S'.Solvable w ↔ S.Solvable w := by
  let e : (Fin d → F) ≃ₗ[F] V := .ofFinrankEq _ _ (by rw [hd, finrank_fin_fun])
  refine ⟨⟨S.leftEnd.comap (LinearMap.id.prodMap e.toLinearMap),
    fun a => (S.letter a).comap (e.toLinearMap.prodMap e.toLinearMap), S.rightEnd.comap e.toLinearMap⟩, fun w => ?_⟩
  exact ⟨fun ⟨ξ, h⟩ => ⟨fun i => e (ξ i), h⟩, fun ⟨ξ, h⟩ => ⟨fun i => e.symm (ξ i), by simpa using h⟩⟩

end TwoWayAutomata.LinearSystem
