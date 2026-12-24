import AaronsonAmbainis.DisjointSupports.Trees

/-!
# The decision tree for functions with disjoint supports (Theorem 9.1)

Let `k` be the first index for which `a k` does not vanish on the current subcube. What stands in our way are the monomials of
the `b j` with `j > k` (`Monomials`). A fractional certificate that `a k` is nonzero puts weight at least `1` on each maximal one
(`Weights`). Running totals turn these weights into queries (`RunningTotals`, `Trees`). Once no such monomial is left, `k` is the
only index that can be active.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset
open scoped Real

variable {Ω : ProductSpace} {K U V : Type} [LinearOrder K] [AddCommGroup U] [AddCommGroup V]
  {a : K → Ω → U} {b : K → Ω → V} {A B : ℕ}

/-- The monomials of those `b j` for which some earlier `a k` does not vanish on the subcube. -/
def laterMonomials (a : K → Ω → U) (b : K → Ω → V) : Obstacles Ω where
  At C S := ∃ k j, k < j ∧ (∃ x, C.Contains x ∧ a k x ≠ 0) ∧ InMonomial (b j) C S
  mono := fun ⟨k, j, lt, ⟨x, hx, nonzero⟩, hS⟩ subset => ⟨k, j, lt, ⟨x, subset x hx, nonzero⟩, hS.mono subset⟩

theorem laterMonomials_small (degree : ∀ k, DegreeAtMost B (b k)) (C : Subcube Ω) (S : Finset Ω.Coord) :
    (laterMonomials a b).At C S → S.card ≤ B :=
  fun ⟨_, j, _, _, hS⟩ => hS.card_le (degree j)

/-- A certificate for the first `a k` that does not vanish covers all these monomials. If every `a k` vanishes, there is nothing
to cover. -/
theorem laterMonomials_covered [Finite K] (disjoint : HaveDisjointSupports a b) (C : Subcube Ω) :
    (∃ k x, C.Contains x ∧ a k x ≠ 0 ∧ ∀ w, CertifiesNonzero (a k) C w → (laterMonomials a b).CoveredBy w C) ∨
      (laterMonomials a b).CoveredBy (fun _ => 0) C := by
  by_cases h : ∃ k x, C.Contains x ∧ a k x ≠ 0
  · obtain ⟨k, ⟨x, hx, nonzero⟩, first⟩ := Set.exists_min_image {k | ∃ x, C.Contains x ∧ a k x ≠ 0} id (Set.toFinite _) h
    refine .inl ⟨k, x, hx, nonzero, fun w hw => ⟨hw.toIsWeighting, ?_⟩⟩
    rintro S ⟨k', j, lt, hk', hS⟩
    obtain ⟨F, hSF, hF, heavy⟩ := hw.covers (disjoint k j ((first k' hk').trans_lt lt)) hS
    exact ⟨F, hSF, ⟨k', j, lt, hk', hF⟩, heavy⟩
  · exact .inr ⟨⟨by simp, by simp, by simp⟩, fun _ ⟨k, _, _, hk, _⟩ => (h ⟨k, hk⟩).elim⟩

theorem laterMonomials_covered_of_degree [Finite K] [Module ℝ U] (degree : ∀ k, DegreeAtMost A (a k))
    (disjoint : HaveDisjointSupports a b) (C : Subcube Ω) :
    ∃ w, (laterMonomials a b).CoveredBy w C ∧ ∑ i, w i ≤ π ^ 2 * A ^ 2 / 2 := by
  obtain ⟨k, x, hx, nonzero, covers⟩ | trivial := laterMonomials_covered disjoint C
  · exact (exists_certifiesNonzero (degree k) hx nonzero).imp fun w => And.imp_left (covers w)
  · exact ⟨_, trivial, by rw [sum_const_zero]; positivity⟩

theorem laterMonomials_covered_of_subcubes [Finite K] (subcubes : ∀ k, SupportIsUnionOfSubcubes A (a k))
    (disjoint : HaveDisjointSupports a b) (C : Subcube Ω) :
    ∃ Q : Finset _, (laterMonomials a b).CoveredBy (fun i => if i ∈ Q then 1 else 0) C ∧ Q.card ≤ A := by
  obtain ⟨k, x, hx, nonzero, covers⟩ | trivial := laterMonomials_covered disjoint C
  · exact ((subcubes k).exists_certifiesNonzero hx nonzero).imp fun Q => And.imp_left (covers _)
  · exact ⟨∅, by simpa using trivial, by simp⟩

theorem Subcube.whole_contains (x : Ω) : (whole Ω).Contains x := fun i hi => (hi (mem_univ i)).elim

/-- A tree that gets rid of these monomials has at most one active index on each leaf, and can be made to output it. -/
theorem exists_separates [Nonempty K] {t : QueryTree Ω (Subcube Ω)} (clears : (laterMonomials a b).ClearedBy t (.whole Ω)) :
    ∃ t' : QueryTree Ω K, t'.Separates a b ∧ t'.queries = t.queries ∧ t'.rounds = t.rounds := by
  let Active (C : Subcube Ω) (k : K) := (∃ x, C.Contains x ∧ a k x ≠ 0) ∧ InMonomial (b k) C ∅
  refine ⟨t.map fun C => Classical.epsilon (Active C), ?_, funext (t.queries_map _), funext (t.rounds_map _)⟩
  rintro x k ⟨y, hy, ay⟩ ⟨z, hz, bz⟩
  rw [QueryTree.leaf_map] at hy hz
  have inside {z} (hz : z ∈ t.leaf x) : (t.eval x).Contains z :=
    t.eval_eq_of_mem_leaf hz ▸ (clears z (Subcube.whole_contains z)).1
  have unique {k j} (hk : Active (t.eval x) k) (hj : Active (t.eval x) j) : j ≤ k :=
    not_lt.1 fun lt => (clears x (Subcube.whole_contains x)).2 ∅ ⟨k, j, lt, hk.1, hj.2⟩
  have active : Active (t.eval x) k := ⟨⟨y, inside hy, ay⟩, inMonomial_empty (inside hz) bz⟩
  have chosen := Classical.epsilon_spec ⟨k, active⟩
  rw [QueryTree.eval_map]
  exact le_antisymm (unique active chosen) (unique chosen active)

/-- **Theorem 9.1(a).** -/
theorem separating_tree : SeparatingTree := by
  intro Ω K U V _ _ _ _ _ _ _ a b A B degree_a degree_b disjoint
  obtain ⟨t, clears, depth⟩ := Obstacles.exists_tree_small_steps (laterMonomials_covered_of_degree degree_a disjoint)
    (laterMonomials_small degree_b (.whole Ω))
  obtain ⟨t', separates, queries, -⟩ := exists_separates clears
  exact ⟨t', separates, fun x => queries ▸ (depth x).trans_eq (by ring)⟩

/-- **Theorem 9.1(b).** -/
theorem separating_tree_in_few_rounds : SeparatingTreeInFewRounds := by
  intro Ω K U V _ _ _ _ _ _ _ a b A B hA hB degree_a degree_b disjoint
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * B := ⟨2 * B - 1, by omega⟩
  obtain ⟨t, clears, depth, few⟩ := Obstacles.exists_tree_full_steps (laterMonomials_covered_of_degree degree_a disjoint)
    (laterMonomials_small degree_b (.whole Ω)) hr
  obtain ⟨t', separates, queries, rounds⟩ := exists_separates clears
  refine ⟨t', separates, fun x => ?_⟩
  rw [queries, rounds]
  refine ⟨?_, (few x).trans_lt (by omega)⟩
  have fewer : (r : ℝ) < 2 * B := by exact_mod_cast (by omega : r < 2 * B)
  calc (t.queries x : ℝ) ≤ π ^ 2 * A ^ 2 / 2 * r := depth x
    _ < π ^ 2 * A ^ 2 / 2 * (2 * B) := by gcongr
    _ = π ^ 2 * A ^ 2 * B := by ring

/-- **Theorem 9.1(c).** -/
theorem separating_tree_for_subcubes : SeparatingTreeForSubcubes := by
  intro Ω K U V _ _ _ _ _ _ _ a b A B subcubes degree_b disjoint
  obtain ⟨t, clears, cost⟩ := Obstacles.exists_tree_whole_weights (laterMonomials_covered_of_subcubes subcubes disjoint)
    fun S hS => (card_le_card inter_subset_left).trans (laterMonomials_small degree_b (.whole Ω) S hS)
  obtain ⟨t', separates, queries, rounds⟩ := exists_separates clears
  exact ⟨t', separates, by rwa [queries, rounds]⟩

/-- The case of two functions: in a subcube without obstacles, one of them vanishes identically. -/
theorem find_vanishing : FindVanishing := by
  classical
  intro Ω U V _ _ _ _ a b A B degree_a degree_b disjoint
  obtain ⟨t, clears, depth⟩ := Obstacles.exists_tree_small_steps
    (laterMonomials_covered_of_degree (K := Fin 2) (b := fun _ => b) (fun _ => degree_a) fun _ _ _ => disjoint)
    (laterMonomials_small (fun _ => degree_b) (.whole Ω))
  refine ⟨t.map fun C => decide (∃ z, C.Contains z ∧ a z ≠ 0), fun x => ?_, fun x => ?_⟩
  · rw [QueryTree.queries_map]
    exact (depth x).trans_eq (by ring)
  · obtain ⟨inside, clear⟩ := clears x (Subcube.whole_contains x)
    simp only [QueryTree.eval_map, decide_eq_true_eq]
    split_ifs with h
    · exact by_contra fun nonzero => clear ∅ ⟨0, 1, by decide, h, inMonomial_empty inside nonzero⟩
    · exact by_contra fun nonzero => h ⟨x, inside, nonzero⟩

end AaronsonAmbainis
