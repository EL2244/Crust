import TractableCSP.Hardness.Positions
import TractableCSP.Hardness.Identifying
import TractableCSP.RunningTime.Constraints
import Shared.Complexity.Circuit.CookLevin

/-!
# Languages without a Taylor polymorphism (Section 12)

The reduction from 3-SAT encodes a satisfying assignment of each clause by a polymorphism of arity 7. Projections encode
such assignments faithfully. In a core without a Taylor polymorphism, every other polymorphism can be decoded as if it were
a projection.

The paper also has an operation f_u of arity 2 for each variable u, and identifies its entries with entries of the
clauses that contain u. Here those entries are identified with each other directly.
-/

noncomputable section
namespace TractableCSP
open Complexity

variable {D : Type} {Γ : ConstraintLanguage D}

/-- Constraints on the entries of a table can say that the table is that of a polymorphism. -/
theorem exists_polymorphism_constraints [Finite D] (Γ : ConstraintLanguage D) (X : Type) [Finite X] :
    ∃ I : Instance Γ (X → D), ∀ g, (∀ c ∈ I, (fun j => g (c.2 j)) ∈ Γ.rel c.1) ↔ Preserves Γ g := by
  classical
  have := Fintype.ofFinite (Constraint Γ (X → D))
  refine ⟨Finset.toList {c | ∀ m, (fun j => c.2 j m) ∈ Γ.rel c.1}, fun g => ?_⟩
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun solves i t => solves ⟨i, fun j m => t m j⟩, fun preserves c => preserves c.1 fun m j => c.2 j m⟩

/-! ## Step 3: the reduction

The formula has n variables and m clauses. Clause c asks that the variable `var c i` have the value `sign c i` for some i. -/

namespace Reduction

/-- The seven ways to satisfy a clause: each says which of its three literals are true. -/
abbrev Satisfying := {α : Fin 3 → Bool // ∃ i, α i = true}

instance : Nontrivial Satisfying := ⟨⟨fun _ => true, 0, rfl⟩, ⟨fun i => i = 0, 0, rfl⟩, fun h => by cases congrArg (·.1 1) h⟩

variable {n m : ℕ} (var : Fin m → Fin 3 → Fin n) (sign : Fin m → Fin 3 → Bool)

/-- The value that α gives to the ith variable of clause c. -/
def value (c : Fin m) (i : Fin 3) (α : Satisfying) : Bool := α.1 i == sign c i

/-- The variables of the instance are the entries g_c(x) of the tables of the clauses. -/
abbrev Entry (m : ℕ) (D : Type) := Fin m × (Satisfying → D)

/-- Two entries are identified if both stand for f_u(x_false, x_true), where u is a variable of both clauses. -/
def Identified (p q : Entry m D) : Prop :=
  ∃ (i j : Fin 3) (x : Bool → D), var p.1 i = var q.1 j ∧
    p.2 = (fun α => x (value sign p.1 i α)) ∧ q.2 = fun α => x (value sign q.1 j α)

/-- **The reduction is correct.** -/
theorem satisfiable_iff [Finite D] (core : IsCore Γ) (hard : ¬ Tractable Γ) :
    (∃ β : Fin n → Bool, ∀ c, ∃ i, β (var c i) = sign c i) ↔
      ∃ g : Entry m D → D, (∀ c, Preserves Γ fun x => g (c, x)) ∧ ∀ p q, Identified var sign p q → g p = g q := by
  classical
  constructor
  · -- A satisfying assignment selects one position of each table. The projections onto these positions are a solution.
    intro ⟨β, satisfies⟩
    let ξ (c : Fin m) : Satisfying := ⟨fun i => β (var c i) == sign c i, by simpa using satisfies c⟩
    have agrees (c : Fin m) (i : Fin 3) : value sign c i (ξ c) = β (var c i) := by simp [value, ξ]
    refine ⟨fun p => p.2 (ξ p.1), fun c i t mem => mem (ξ c), fun p q ⟨i, j, x, shared, hp, hq⟩ => ?_⟩
    simp only [hp, hq, agrees, shared]
  · -- Given a solution, choose a position of each table. These satisfying assignments agree on their shared variables.
    intro ⟨g, preserves, identified⟩
    obtain ⟨ξ, respects⟩ := choose_positions core hard preserves
    let decoded (p : Fin m × Fin 3) := value sign p.1 p.2 (ξ p.1)
    have agree : decoded.FactorsThrough var.uncurry := fun (c, i) (c', j) shared =>
      respects c c' (value sign c i) (value sign c' j) fun x => identified _ _ ⟨i, j, x, shared, rfl, rfl⟩
    refine ⟨Function.extend var.uncurry decoded default, fun c => ?_⟩
    obtain ⟨i, holds⟩ := (ξ c).2
    exact ⟨i, (agree.extend_apply _ (c, i)).trans (by simp [decoded, value, holds])⟩

end Reduction

open Reduction in
/-- The reduction takes polynomial time. -/
theorem np_hard_of_core [Finite D] [Nonempty D] (core : IsCore Γ) (hard : ¬ Tractable Γ) : HardFor NP (CSP Γ) := by
  classical
  have := Fintype.ofFinite D
  let _ : Coded D := .comap _ (Finite.equivFin D).injective
  intro L mem
  -- By the Cook–Levin theorem, it is enough to reduce from 3-SAT.
  obtain ⟨n, m, var, sign, hn, hm, hvar, hsign, -, formula⟩ := (mem_iff_pIn.1 mem).reducesToThreeCNF
  -- Each clause gets a copy of one fixed list of constraints, and then entries are identified.
  obtain ⟨table, polymorphism⟩ := exists_polymorphism_constraints Γ Satisfying
  obtain ⟨f, computed, solutions⟩ := identify_variables (Γ := Γ) (e := enc) (V := fun a => Entry (m a) D)
    (I := fun a => (List.finRange (m a)).flatMap fun c => table.map fun t => ⟨t.1, fun j => (c, t.2 j)⟩)
    (same := fun a => Identified (var a) (sign a)) (by polytime) (by polytime) (by polytime)
    fun a p q ⟨i, j, x, shared, hp, hq⟩ => ⟨j, i, x, shared.symm, hq, hp⟩
  refine ⟨f, computed.polyTime, fun a => (formula a).trans ?_⟩
  rw [solutions, satisfiable_iff _ _ core hard]
  simp only [← polymorphism, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange, true_imp_iff]

/-- A solution is a witness. -/
theorem csp_mem_NP [Finite D] (Γ : ConstraintLanguage D) : language (CSP Γ) ∈ NP := by
  let _ : Coded D := .comap _ (Finite.equivFin D).injective
  refine language_mem_NP (W := fun I : Input Γ => Fin I.1 → D) (fun I s => ∀ c ∈ I.2, (fun j => s (c.2 j)) ∈ Γ.rel c.1)
    (fun _ => Iff.rfl) ?_ (hW := .pi (by polytime) (.of_listed (.const D)))
  exact pdec_constraints (fun i t => t ∈ Γ.rel i) (s := fun x : Σ I : Input Γ, Fin I.1 → D => x.2)
    (by polytime) (by polytime)

/-- **Theorem 12.1.** If a language has no Taylor polymorphism, then its problem is NP-complete. -/
theorem np_complete [Finite D] [Nonempty D] (hard : ¬ Tractable Γ) : CompleteFor NP (CSP Γ) := by
  obtain ⟨e, preserves, core⟩ := exists_core Γ
  have same_problem : CSP (Γ.on (Set.range e)) = CSP Γ := Set.ext fun I => preserves.hasSolution_on_range I.2
  exact ⟨csp_mem_NP Γ, same_problem ▸ np_hard_of_core core (mt preserves.tractable_of_on_range hard)⟩

end TractableCSP
