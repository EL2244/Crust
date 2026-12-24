import QuantumIdealCipher.Simulator
import QuantumIdealCipher.Programs.Growth

/-! # The cost of the simulator

With `s` cells the simulator makes `O(s²)` queries and draws, its equality cost is `O(s³)`, and its uniformity cost is
`O(s²)`, which are the orders that Lemma 13.2 allows. All four bounds come from one count, in which a query, a draw and
a unit of uniformity cost each weigh `s`. The count is read off the text of the program.

The largest terms are the `s` searches for a window, with `O(s⁴)` equality tests and so cost `O(s²)` each, and the
`O(s²)` queries for the outer pairs. -/

noncomputable section
namespace QuantumIdealCipher.Sim
open Program Complexity

/-- A new cycle forms only `O(s)` new pairs. -/
theorem length_pairsWith {net : Network} {s : ℕ} (j : Fin s) :
    (pairsWith (net := net) j).length ≤ 2 * (net.r * Fintype.card (Slot net s)) := by
  let pair (k : Bool × Fin net.r × Slot net s) : Slot net s × Slot net s :=
    if k.1 then (.inr (j, k.2.1), k.2.2) else (k.2.2, .inr (j, k.2.1))
  rw [pairsWith, ← List.toFinset_card_of_nodup (nodup_allOf.filter _)]
  refine (Finset.card_le_card (t := Finset.univ.image pair) fun π hπ => ?_).trans (Finset.card_image_le.trans (by simp))
  obtain ⟨i, first | second⟩ := of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hπ)).2
  · exact Finset.mem_image.2 ⟨(true, i, π.2), Finset.mem_univ _, Prod.ext first.symm rfl⟩
  · exact Finset.mem_image.2 ⟨(false, i, π.1), Finset.mem_univ _, Prod.ext rfl second.symm⟩

/-- The weight of one stage of `explore`: a search, a completion, and the queries for the new pairs. -/
def stageWeight (net : Network) (s : ℕ) : ℕ :=
  2 * ((Fintype.card (Search.Test net (Slot net s))).sqrt + 1) +
    (2 * s + 6 * (net.r * (2 * ((Fintype.card (Slot net s ⊕ Fin s)).sqrt + 1) + s))) +
    2 * (net.r * Fintype.card (Slot net s)) * s

theorem weight_stage_le {net : Network} {s : ℕ} {E : Type} (j : Fin s) :
    (logNext j ;; check (j + 1) (pairsWith j) : Routine net s E).weight s ≤ stageWeight net s := by
  simp only [weight, logNext, check, price, price_xorInto, price_askAll, Slots.price_complete, ↓reduceIte, smul_eq_mul,
    one_mul, zero_add, add_zero]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (length_pairsWith j)) _

theorem degree_stageWeight (r : ℕ) : Degree r 2 stageWeight := by
  unfold stageWeight
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  degree

theorem weight_explore (r : ℕ) : Degree r 3 fun net s => (explore (net := net) (s := s)).weight s := by
  have stages : Degree r 3 fun net s => (each (List.finRange s) fun j =>
      logNext j ;; check (j + 1) (pairsWith j) : Routine net s net.roundShape.Request).weight s := by
    refine (Degree.size.mul (degree_stageWeight r)).of_le fun net s => ?_
    rw [weight, price_each, ← Fin.sum_univ_def]
    exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => weight_stage_le j).trans_eq (by simp)
  have checks (net : Network) (s : ℕ) (pairs) (c : TestKind → ℕ → ℕ) :
      (check 0 pairs : Routine net s net.roundShape.Request).price s s c = pairs.length * s := price_askAll ..
  simp only [weight] at stages
  simp only [weight, explore, price, fetch, Slots.price_lookUpOrDraw, checks, length_allOf, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ite_true]
  degree

theorem weight_simulator (r : ℕ) : Degree r 3 fun net s => (simulator net s).weight s := by
  have explore := weight_explore r
  simp only [weight] at explore
  simp only [weight, simulator, decompress, build, forget, respond, compare, recover, findFree, testFree, detachAll,
    detach, flagOld, fetch, price, price_each, price_xorInto, price_askAll, TableAt.price_store,
    Slots.price_lookUpOrDraw]
  simp only [List.map_const', List.sum_replicate, List.length_finRange, length_allOf, Nat.card_eq_fintype_card,
    smul_eq_mul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ite_true, reduceCtorEq, ite_false]
  degree

/-- The costs of the simulator, and the number of its words. The constant depends only on the number of rounds. -/
theorem simulator_cost (r : ℕ) : ∃ C : ℕ, ∀ (net : Network) (s : ℕ), net.r = r → 1 ≤ s →
    (simulator net s).queries ≤ C * s ^ 2 ∧
    (simulator net s).draws ≤ C * s ^ 2 ∧
    (simulator net s).cost .equality ≤ C * s ^ 3 ∧
    (simulator net s).cost .uniformity ≤ C * s ^ 2 ∧
    Fintype.card (Reg net s) ≤ C * s ^ 2 := by
  obtain ⟨C, weight⟩ := weight_simulator r
  obtain ⟨D, words⟩ : Degree r 2 fun net s => Fintype.card (Reg net s) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    degree
  refine ⟨C + D, fun net s hr hs => ?_⟩
  have bound : (simulator net s).weight s ≤ s * ((C + D) * s ^ 2) :=
    (weight net s hr hs).trans ((Nat.mul_le_mul_right _ (C.le_add_right D)).trans_eq (by ring))
  have realBound : ((simulator net s).weight s : ℝ) ≤ s * ((C + D : ℕ) * s ^ 2) := by exact_mod_cast bound
  obtain ⟨queries, draws, equality, uniformity⟩ := (simulator net s).le_weight s
  exact ⟨Nat.le_of_mul_le_mul_left (queries.trans bound) hs,
    Nat.le_of_mul_le_mul_left (draws.trans bound) hs,
    (equality.trans realBound).trans_eq (by ring),
    le_of_mul_le_mul_left (uniformity.trans realBound) (by exact_mod_cast hs),
    (words net s hr hs).trans (Nat.mul_le_mul_right _ (D.le_add_left C))⟩

end QuantumIdealCipher.Sim
