import MaxCutOneWay.Verifier.Proofs

/-!
# A list as long as the count certifies that there is no solution

This is the idea of Carmosino, Gao, Impagliazzo, Mihajlin, Paturi and Schneider. The prover chooses a coarse test that
every solution passes. The verifier counts the candidates that pass it, the prover lists the false positives, and the
verifier checks each of them.
-/

noncomputable section
namespace MaxCutOneWay.Verifier
open MerklePuzzles Finset

section
variable {J : Type} {L : ℕ}

/-- A list may repeat itself, so its different entries are counted at their first occurrences. -/
theorem card_first_occurrences [Fintype J] [DecidableEq J] (list : Fin L → J) (p : J → Prop) [DecidablePred p] :
    #{i | (first fun k => list k = list i) = some i ∧ p (list i)} = #{j | (∃ i, list i = j) ∧ p j} := by
  refine card_bij (fun i _ => list i) ?_ ?_ ?_ <;> simp only [mem_filter, mem_univ, true_and, exists_prop]
  · exact fun i h => ⟨⟨i, rfl⟩, h.2⟩
  · exact fun i h i' h' same => Option.some.inj (h.1.symm.trans (same ▸ h'.1))
  · rintro j ⟨⟨i, listed⟩, holds⟩
    obtain ⟨k, found⟩ :=
      Option.ne_none_iff_exists'.1 fun none => (first_eq_none (p := fun k => list k = j)).1 none i listed
    obtain rfl : list k = j := (first_eq_some.1 found).1
    exact ⟨k, ⟨found, holds⟩, rfl⟩

/-- The list has as many false positives as there are candidates exactly if it has every candidate, and none of them is
a solution. -/
theorem list_as_long_as_count [Fintype J] (list : Fin L → J) (candidate solution : J → Prop) [DecidablePred candidate]
    [DecidablePred solution] :
    (∑ i, if (first fun k => list k = list i) = some i ∧ candidate (list i) ∧ ¬ solution (list i) then 1 else 0) =
      #{j | candidate j} ↔ ∀ j, candidate j → (∃ i, list i = j) ∧ ¬ solution j := by
  classical
  rw [← card_filter, card_first_occurrences list fun j => candidate j ∧ ¬ solution j, card_filter, card_filter,
    sum_eq_sum_iff_of_le fun j _ => by split_ifs <;> simp_all]
  refine forall_congr' fun j => ?_
  by_cases passes : candidate j <;> simp [passes]

theorem exists_list [Nonempty J] {s : Finset J} (le : #s ≤ L) : ∃ list : Fin L → J, ∀ j ∈ s, ∃ i, list i = j := by
  obtain ⟨place⟩ : Nonempty (s ↪ Fin L) := Function.Embedding.nonempty_of_card_le (by simpa using le)
  exact ⟨Function.extend place Subtype.val fun _ => Classical.arbitrary J,
    fun j mem => ⟨place ⟨j, mem⟩, place.injective.extend_apply _ _ _⟩⟩

end

variable [Scale] [Model] {X Test J : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Test N)] [∀ N, Stored (J N)]
  [∀ N, Numbered (J N)] [Index J] [∀ N, Fintype (J N)] [∀ N, Nonempty (J N)] {a : ℝ}
  {solution : ∀ N, X N → J N → Prop} {candidate : ∀ N, X N × Test N → J N → Prop} [∀ N p, DecidablePred (candidate N p)]

/-- **The cost of the proof is that of counting, plus the length `L` of the list,** as in (2.2). Every solution has to
pass every test, and if there is no solution then some test has to leave at most `L` candidates. -/
theorem provable_by_counting (input : Sized X 0) (tests : Sendable Test 0) (entries : Sized J 0)
    (isSolution : Local solution) (isCandidate : Local candidate) (counting : Fast a fun N p => #{j | candidate N p j})
    {L : ℕ → ℕ} [Param L] (length : Grows L a) (coarse : ∀ N x test j, solution N x j → candidate N (x, test) j)
    (few : ∀ N x, (∀ j, ¬ solution N x j) → ∃ test, #{j | candidate N (x, test) j} ≤ L N) :
    Provable a fun N x => ∀ j, ¬ solution N x j := by
  classical
  have := tests.sized
  have := length.nonneg
  -- A proof is a test and a list. The verifier checks the list, counts the candidates, and compares.
  have list : Fast a fun N (p : X N × Test N × (Fin (L N) → J N)) => p.2.2 := Fast.of_local
  have checked := (Fast.first list list).step fun N p firsts (i : Fin (L N)) =>
    if firsts i = some i ∧ candidate N (p.1, p.2.1) (p.2.2 i) ∧ ¬ solution N p.1 (p.2.2 i) then 1 else 0
  have falsePositives := (Fast.total (I := fun N => Fin (L N))).comp checked
  have candidates := counting.call fun N (p : X N × Test N × (Fin (L N) → J N)) => (p.1, p.2.1)
  have verifier := (falsePositives.pair candidates).step fun _ _ counts => decide (counts.1 = counts.2)
  refine ⟨fun N => Test N × (Fin (L N) → J N), inferInstance, _, .infer, verifier, fun N x => ?_⟩
  have accepts (test) (list : Fin (L N) → J N) := list_as_long_as_count list (candidate N (x, test)) (solution N x)
  refine ⟨?sound, ?complete⟩
  case sound =>
    rintro ⟨⟨test, list⟩, accepted⟩ j solves
    exact ((accepts test list).1 (of_decide_eq_true accepted) j (coarse N x test j solves)).2 solves
  case complete =>
    intro none
    obtain ⟨test, short⟩ := few N x none
    obtain ⟨list, all⟩ := exists_list short
    refine ⟨(test, list), decide_eq_true ((accepts test list).2 fun j passes => ?_)⟩
    exact ⟨all j (mem_filter.2 ⟨mem_univ j, passes⟩), none j⟩

end MaxCutOneWay.Verifier
