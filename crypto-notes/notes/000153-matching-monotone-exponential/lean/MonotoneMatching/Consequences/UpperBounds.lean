import MonotoneMatching.Statements
import MonotoneMatching.Circuits.Building
import MonotoneMatching.Graph.Hardness

/-!
# The exponents are right up to their constants

Going through the subsets of one side decides perfect matching with `O(n 2ⁿ)` gates, and every monotone function of `N` bits is a
DNF with at most `2 ^ N` terms.
-/

namespace MonotoneMatching

open Finset

variable {n : ℕ} {X : BipartiteGraph (Fin n)} {S : Finset (Fin n)}

/-- The set `S` of right vertices can be matched to the first `|S|` left vertices. -/
def MatchesFirst (X : BipartiteGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ mate : Fin n → Fin n, Set.InjOn mate S ∧ ∀ w ∈ S, (mate w : ℕ) < #S ∧ (mate w, w) ∈ X

/-- In addition, the next left vertex is adjacent to `w`. -/
def MatchesNext (X : BipartiteGraph (Fin n)) (S : Finset (Fin n)) (w : Fin n) : Prop :=
  MatchesFirst X S ∧ ∀ u : Fin n, u = #S → (u, w) ∈ X

theorem matchesFirst_univ : MatchesFirst X univ ↔ HasPerfectMatching X := by
  rw [hasPerfectMatching_iff]
  constructor
  · rintro ⟨mate, inj, edges⟩
    let σ := Equiv.ofBijective mate (Finite.injective_iff_bijective.1 fun w w' => inj (by simp) (by simp))
    refine ⟨σ.symm, σ.surjective.forall.2 fun w => ?_⟩
    rw [σ.symm_apply_apply]
    exact (edges w (mem_univ w)).2
  · rintro ⟨σ, edges⟩
    exact ⟨σ.symm, σ.symm.injective.injOn, fun w _ => ⟨by simp, by simpa using edges (σ.symm w)⟩⟩

/-- The recurrence: some `w ∈ S` is matched to the last of the first `|S|` left vertices. -/
theorem matchesFirst_iff (nonempty : S.Nonempty) : MatchesFirst X S ↔ ∃ w ∈ S, MatchesNext X (S.erase w) w := by
  have pos := nonempty.card_pos
  constructor
  · rintro ⟨mate, inj, edges⟩
    obtain ⟨w, hw, last⟩ : ∃ w ∈ S, (mate w : ℕ) = #S - 1 := by
      by_contra! missed
      have := card_le_card_of_injOn (s := S) (t := range (#S - 1)) (fun w => (mate w : ℕ))
        (fun w hw => mem_coe.2 (mem_range.2 ((Nat.le_sub_one_of_lt (edges w hw).1).lt_of_ne (missed w hw))))
        fun w hw w' hw' eq => inj hw hw' (Fin.ext eq)
      rw [card_range] at this
      omega
    have smaller := card_erase_of_mem hw
    refine ⟨w, hw, ⟨mate, inj.mono (coe_subset.2 (erase_subset w S)), fun w' hw' => ?_⟩, fun u hu => ?_⟩
    · obtain ⟨ne, hw'⟩ := mem_erase.1 hw'
      have : (mate w' : ℕ) ≠ mate w := fun eq => ne (inj hw' hw (Fin.ext eq))
      exact (edges w' hw').imp_left (by omega)
    · obtain rfl : u = mate w := Fin.ext (by omega)
      exact (edges w hw).2
  · rintro ⟨w, hw, ⟨mate, inj, edges⟩, next⟩
    have smaller := card_erase_of_mem hw
    have fits : #S ≤ n := by simpa using card_le_univ S
    obtain ⟨u, hu⟩ : ∃ u : Fin n, u = #(S.erase w) := ⟨⟨#(S.erase w), by omega⟩, rfl⟩
    have edge := next u hu
    simp only [Set.InjOn, mem_coe, mem_erase] at inj edges
    refine ⟨fun w' => if w' = w then u else mate w', fun a (ha : a ∈ S) b (hb : b ∈ S) => ?_, fun a ha => ?_⟩
    · have := edges a; have := edges b; have := @inj a
      grind
    · have := edges a
      grind

/-- **The circuit of the introduction** has an input gate for each edge, an OR gate for each set `S` of right vertices, and an AND
gate for each pair of a set and a right vertex. -/
theorem exists_circuit_matching (n : ℕ) :
    ∃ C : MonotoneCircuit (Fin n × Fin n), C.Decides HasPerfectMatching ∧ C.size = n * n + (2 ^ n + 2 ^ n * n) := by
  obtain ⟨C, decides, size⟩ := exists_circuit_of_gates (ι := Fin n × Fin n)
    (G := (Fin n × Fin n) ⊕ Finset (Fin n) ⊕ Finset (Fin n) × Fin n)
    (gate := fun
      | .inl e => .input e
      | .inr (.inl S) => if S.Nonempty then .or ((fun w => .inr (.inr (S.erase w, w))) '' S) else .and ∅
      | .inr (.inr (S, w)) => .and (insert (.inr (.inl S)) ((fun u => .inl (u, w)) '' {u : Fin n | u = #S})))
    (rank := fun | .inl _ => 0 | .inr (.inl S) => 2 * #S + 1 | .inr (.inr (S, _)) => 2 * #S + 2)
    (value := fun X => fun | .inl e => e ∈ X | .inr (.inl S) => MatchesFirst X S | .inr (.inr (S, w)) => MatchesNext X S w)
    (output := .inr (.inl univ))
    (acyclic := by
      rintro (e | S | ⟨S, w⟩)
      · simp [Gate.children]
      · by_cases nonempty : S.Nonempty
        · simp only [ite_eq_left nonempty, Gate.children, Set.forall_mem_image]
          exact fun w hw => by have := card_erase_lt_of_mem (mem_coe.1 hw); omega
        · simp [ite_eq_right nonempty, Gate.children]
      · simp only [Gate.children, Set.forall_mem_insert, Set.forall_mem_image]
        simp)
    (consistent := by
      rintro X (e | S | ⟨S, w⟩)
      · rfl
      · obtain rfl | nonempty := S.eq_empty_or_nonempty
        · simpa using ⟨id, by simp, by simp⟩
        · simp only [ite_eq_left nonempty, Gate.GivesOne, Set.exists_mem_image]
          exact matchesFirst_iff nonempty
      · simp only [Gate.GivesOne, Set.forall_mem_insert, Set.forall_mem_image]
        rfl)
  exact ⟨C, fun X => (decides X).trans matchesFirst_univ, by simpa using size⟩

/-- **`O(n 2ⁿ)` gates are enough for perfect matching.** -/
theorem matching_upper_bound : MatchingUpperBound := by
  refine ⟨3, fun n pos => ?_⟩
  obtain ⟨C, decides, size⟩ := exists_circuit_matching n
  have inputs : n * n ≤ n * 2 ^ n := Nat.mul_le_mul_left n Nat.lt_two_pow_self.le
  have ors : 2 ^ n ≤ n * 2 ^ n := Nat.le_mul_of_pos_left _ pos
  exact ⟨C, decides, by linarith⟩

/-- **Every monotone function of `N` bits has a monotone circuit of size at most `2 ^ (N + 1)`,** the DNF with one term for each
accepted input. -/
theorem every_monotone_function : EveryMonotoneFunction := by
  intro N f monotone
  obtain ⟨C, decides, size⟩ := exists_circuit_dnf fun y : {y // f y} => {i | y.1 i}
  refine ⟨C, fun x => (decides _).trans ⟨fun ⟨y, below⟩ => ?_, fun accepted => ⟨⟨x, accepted⟩, subset_rfl⟩⟩, ?_⟩
  · exact Bool.le_iff_imp.1 (monotone fun i => Bool.le_iff_imp.2 fun hi => below hi) y.2
  · have terms : Fintype.card {y // f y} ≤ 2 ^ N := (Fintype.card_subtype_le _).trans (by simp)
    have inputs := @Nat.lt_two_pow_self N
    rw [size, Fintype.card_fin]
    omega

end MonotoneMatching
