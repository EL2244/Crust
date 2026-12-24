import DepthHierarchy.Arithmetic.Provable.Lift
import DepthHierarchy.Arithmetic.Provable.DecodingLift
import DepthHierarchy.Arithmetic.FalseClause
import Shared.Complexity.Boolean.DecisionTree
/-!
# Provability (Section 17.3)

The oracle is read as an assignment to `η_d(a)`, the ordering principle lifted `d` times, and the problem is to find a clause
that it falsifies. Induction at level 2 proves that the ordering principle has such a clause, and each lift costs one more level.
-/
namespace DepthHierarchy.Arithmetic
open Shared FirstOrder Provable

/-- **Proposition 17.3.** -/
theorem refutes_eta : ∀ d, Refutes (d + 2) (etaFamily d)
  | 0 => refutes_orderings
  | d + 1 => (refutes_eta d).lift

namespace Provable
variable {M : Type} [Numbers M] {α : M → Prop} {η : Family}

/-- `x` is a clause of the `a`th 3-CNF that the oracle falsifies. For `a = 0` the only solution is 0. -/
def FalseClause (η : Family) (α : M → Prop) (a x : M) : Prop :=
  (a = 0 ∧ x = 0) ∨ η.Some a fun c => x = tuple [c 0, c 1, c 2] ∧ ¬ClauseTrue α c

def clauseBound (η : Family) (a : M) : M := tuple [η.bound a, η.bound a, η.bound a]

theorem falseClause_definable (η : Family) {n : ℕ} (a x : Fin n) : Definable 1 true fun _ _ α v => FalseClause η α (v a) (v x) := by
  simp only [FalseClause, Family.Some, ClauseTrue]
  definable

theorem FalseClause.le_bound {a x : M} (h : FalseClause η α a x) : x ≤ clauseBound η a := by
  obtain ⟨-, rfl⟩ | h := h
  · exact zero_le
  · obtain ⟨c, hc, rfl, -⟩ := h.exists
    have small := η.le_bound hc
    exact pair_le_pair (small 0) (pair_le_pair (small 1) (pair_le_pair (small 2) le_rfl))

theorem Refutes.exists_falseClause {i : ℕ} (refutes : Refutes i η) (T : Induction i α) (a : M) :
    ∃ x, FalseClause η α a x := by
  by_cases zero : a = 0
  · exact ⟨0, .inl ⟨zero, rfl⟩⟩
  obtain ⟨c, hc, h⟩ : ∃ c, η.Has a c ∧ ¬ClauseTrue α c := by simpa using refutes M α T a (pos_of_ne_zero zero)
  exact ⟨tuple [c 0, c 1, c 2], .inr (η.some hc ⟨rfl, h⟩)⟩

/-- In the natural numbers, a solution can be read as a false clause. -/
theorem Reading.falsifies {a x : ℕ} {τ : ThreeCNF} (R : Reading η a τ) (pos : a ≠ 0) {ξ : τ.Var → Bool}
    (h : FalseClause η (fun v => ξ (R.var v) = true) a x) : τ.Falsifies ξ (R.clause fun j => (entries x).getD j 0) := by
  obtain ⟨c, hc, rfl, false_clause⟩ := (h.resolve_left fun h => pos h.1).exists
  have same : (fun j : Fin 3 => [c 0, c 1, c 2].getD j 0) = c := funext fun | 0 | 1 | 2 => rfl
  intro j
  rw [entries_tuple, same, ← R.reads c hc j, Ne, ← isTrue_iff]
  exact fun h => false_clause (clauseTrue_of_isTrue j h)

/-- Three queries check a solution. -/
theorem falseClause_tree (η : Family) (a x : ℕ) :
    Complexity.HasDecisionTree (fun α => FalseClause η (fun v => α v = true) a x) 3 := by
  let v j := half ((entries x).getD j 0)
  have only (α β : ℕ → Bool) (same : ∀ i ∈ ({v 0, v 1, v 2} : Finset ℕ), α i = β i) :
      FalseClause η (fun v => α v = true) a x → FalseClause η (fun v => β v = true) a x := Or.imp_right fun h => by
    obtain ⟨c, hc, rfl, false_clause⟩ := h.exists
    obtain ⟨e₀, e₁, e₂⟩ : _ ∧ _ ∧ _ := by simpa [v] using same
    exact η.some hc ⟨rfl, by simpa only [ClauseTrue, IsTrue, e₀, e₁, e₂] using false_clause⟩
  exact .mono (.of_dependsOn _ fun α β same => propext ⟨only α β same, only β α fun i hi => (same i hi).symm⟩) Finset.card_le_three

end Provable

/-- The problem `P(a, x)` of finding a false clause of `η_d(a)`, and the sentence `Unsat(η_d)` that says that there is one. -/
structure FalseClauseProblem (d : ℕ) (P : Formula 2) (unsat : Formula 1) : Prop where
  problem_sigma : IsSigma 1 P
  easy : EasyToCheck P
  sentence_sigma : IsSigma 1 unsat
  proves : T₂ (d + 2) ⊨ᵇ ∀' unsat
  total : ∀ i, T₂ i ⊨ᵇ ∀' unsat → ProvesTotal i P
  /-- If the oracle spells out an assignment `ξ`, then a solution names a clause that `ξ` falsifies. -/
  finds : ∀ a ≠ 0, ∃ (var : ℕ → (eta d a).Var) (clause : ℕ → (eta d a).Clause),
    ∀ ξ x, Holds (fun v => ξ (var v) = true) P ![a, x] → (eta d a).Falsifies ξ (clause x)

theorem exists_falseClauseProblem (d : ℕ) : ∃ P unsat, FalseClauseProblem d P unsat := by
  let η := etaFamily d
  obtain ⟨P, hP, P_says⟩ := falseClause_definable η (n := 2) 0 1
  obtain ⟨φ, hφ, φ_says⟩ : Definable (n := 1) 1 true fun _ _ α v => ∃ x ≤ clauseBound η (v 0), FalseClause η α (v 0) x := by
    apply Definable.exists_le
    · unfold clauseBound
      definable
    · exact falseClause_definable η _ _
  have P_holds (α a x) : Holds α P ![a, x] ↔ FalseClause η α a x := holds_iff_sat.trans (P_says ℕ α _)
  refine ⟨P, φ, hP, ?_, hφ, ?_, ?_, ?_⟩
  · have poly : PolyBounded η.bound := polyBounded_eta d
    have : PolyBounded fun a => clauseBound η a := by simp only [clauseBound, tuple, pair]; fun_prop
    obtain ⟨c, small⟩ := polyBounded_iff_le_pow.1 this
    refine ⟨c + 3, fun a x => ⟨fun α h => ?_, ?_⟩⟩
    · exact Nat.le_trans ((P_holds α a x).1 h).le_bound
        ((small a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact ((falseClause_tree η a x).mono (by omega)).congr fun α => propext (P_holds _ a x)
  · refine proves_of_sat fun M _ α T v a => ?_
    obtain ⟨x, h⟩ := (refutes_eta d).exists_falseClause T a
    exact (φ_says M α _).2 ⟨x, h.le_bound, h⟩
  · intro i proves
    have weaker : T₂ i ⊨ᵇ ∀' φ ⟹ ∀' ∃' P := proves_of_sat fun M _ α _ v all a none =>
      let ⟨x, _, h⟩ := (φ_says M α _).1 (all a)
      none x ((P_says M α _).2 h)
    exact fun M e v => weaker M e v (proves M e v)
  · intro a pos
    have : NeZero a := ⟨pos⟩
    obtain ⟨R⟩ := reading_eta a d
    exact ⟨R.var, fun x => R.clause fun j => (entries x).getD j 0, fun ξ x h => R.falsifies pos ((P_holds _ a x).1 h)⟩

end DepthHierarchy.Arithmetic
