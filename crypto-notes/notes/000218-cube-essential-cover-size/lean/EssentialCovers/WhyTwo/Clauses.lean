import EssentialCovers.Background
import EssentialCovers.Staircase
import Shared.ProofSystems.Expansion.Basic

/-!
# Tarsi's lemma (Section 3)

The argument of Section 2 also works for clauses, with one variable for each clause. The counterpart of Lemma 2.1 is Hall's theorem.
-/

open Finset ProofSystems

namespace EssentialCovers

variable {V : Type} [DecidableEq V]

/-- If every `k` of the clauses `C` have at least `k` variables outside `F`, then each clause can be matched with one of these. That
variable satisfies it, whatever the values `x` at which `F` is frozen. -/
theorem exists_satisfying {C : Finset (Clause V)} {F : Finset V} (hall : ∀ J ⊆ C, #J ≤ #(J.biUnion Clause.vars \ F))
    (x : V → Bool) : ∃ y : V → Bool, (∀ i ∈ F, y i = x i) ∧ ∀ c ∈ C, c.Holds y := by
  obtain ⟨v, matched⟩ := exists_matching (fun c : Clause V => c.vars \ F) (C := C)
    (by simpa only [← sup_eq_biUnion, Finset.sup_sdiff_right] using hall)
  choose sign literal using fun c => Clause.mem_vars.1 (mem_sdiff.1 (matched c)).1
  refine ⟨Function.extend v sign x, fun i frozen => Function.extend_apply' _ _ _ ?_,
    fun c hc => ⟨_, literal ⟨c, hc⟩, v.injective.extend_apply _ _ _⟩⟩
  rintro ⟨c, rfl⟩
  exact (mem_sdiff.1 (matched c)).2 frozen

/-- **Tarsi's lemma.** -/
theorem card_vars_lt_length {Φ : CNF V} (unsatisfiable : ¬ Φ.Satisfiable)
    (irredundant : ∀ Ψ : CNF V, Ψ.Sublist Φ → Ψ ≠ Φ → Ψ.Satisfiable) : #Φ.vars < Φ.length := by
  have nonempty : Φ.toFinset.Nonempty := by
    by_contra empty
    exact unsatisfiable ⟨fun _ => true, fun c hc => (empty ⟨c, List.mem_toFinset.2 hc⟩).elim⟩
  suffices #Φ.vars + 1 ≤ 1 * #Φ.toFinset by have := Φ.toFinset_card_le; omega
  refine staircase one_pos nonempty fun D proper => ?_
  -- Some assignment `x` satisfies all the clauses of `D`.
  obtain ⟨x, hx⟩ := irredundant (Φ.filter (· ∈ D)) List.filter_sublist (by simpa using exists_of_ssubset proper)
  -- If there were no next step, then we could freeze the variables of `D` at `x` and satisfy the other clauses too.
  by_contra! hall
  obtain ⟨y, frozen, others⟩ := exists_satisfying (C := Φ.toFinset \ D) (F := D.biUnion Clause.vars)
    (fun J hJ => by have := hall J hJ; omega) x
  refine unsatisfiable ⟨y, fun c hc => ?_⟩
  by_cases inside : c ∈ D
  · obtain ⟨l, hl, satisfied⟩ := hx c (by simp [hc, inside])
    exact ⟨l, hl, (frozen _ (mem_biUnion.2 ⟨c, inside, Clause.mem_vars.2 ⟨_, hl⟩⟩)).trans satisfied⟩
  · exact others c (by simp [hc, inside])

/-- The two clauses `x` and `¬ x` meet the hypotheses, with one more clause than variables. -/
theorem tarsi_sharp : ∃ Φ : CNF Unit,
    ¬ Φ.Satisfiable ∧ (∀ Ψ : CNF Unit, Ψ.Sublist Φ → Ψ ≠ Φ → Ψ.Satisfiable) ∧ #Φ.vars = 1 ∧ Φ.length = 2 := by
  refine ⟨[[((), true)], [((), false)]], fun ⟨x, hx⟩ => ?_, fun Ψ sublist proper => ?_, by decide, rfl⟩
  · cases h : x () <;> simp [CNF.Holds, Clause.Holds, h] at hx
  have cases : Ψ ∈ [[], [[((), true)]], [[((), false)]], [[((), true)], [((), false)]]] := List.mem_sublists.2 sublist
  simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => true, by simp [CNF.Holds]⟩
  · exact ⟨fun _ => true, by simp [CNF.Holds, Clause.Holds]⟩
  · exact ⟨fun _ => false, by simp [CNF.Holds, Clause.Holds]⟩
  · exact absurd rfl proper

end EssentialCovers
