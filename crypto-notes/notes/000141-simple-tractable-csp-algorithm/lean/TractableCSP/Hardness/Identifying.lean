import TractableCSP.Statements
import Shared.Complexity.PolyTime.Search.Graphs
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Complexity.PolyTime.Tactic

/-!
# Identifying variables

A language need not contain the equality relation, but a reduction may still ask that some pairs of variables be equal. It
finds the connected components of these pairs, and replaces each variable by the number of its component.
-/

namespace TractableCSP
open Finset Complexity Relation

variable {α D : Type} {Γ : ConstraintLanguage D} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
  {same : ∀ a, V a → V a → Prop}

/-- The connected components of a graph can be numbered in polynomial time. -/
theorem number_components (vertices : Listed e V) (edges : PDec (ext e fun a => V a × V a) fun x => same x.1 x.2.1 x.2.2)
    (symmetric : ∀ a u v, same a u v → same a v u) :
    ∃ (n : α → ℕ) (name : ∀ a, V a → Fin (n a)), PTime e n ∧ PTime e name ∧
      ∀ a u v, name a u = name a v ↔ ReflTransGen (same a) u v := by
  classical
  have (a : α) : Std.Symm (same a) := ⟨symmetric a⟩
  -- Number the vertices, and name each component after its last vertex.
  obtain ⟨number, computed, -⟩ := vertices.exists_equivFin
  let component (a : α) (u : V a) : Finset (V a) := {v | ReflTransGen (same a) u v}
  let last (a : α) (u : V a) : ℕ := (component a u).sup fun v => (number a v).1
  have attained (a : α) (u : V a) : ∃ v, ReflTransGen (same a) u v ∧ last a u = number a v := by
    simpa [component] using (component a u).exists_mem_eq_sup ⟨u, mem_filter.2 ⟨mem_univ u, .refl⟩⟩ fun v => (number a v).1
  have bound (a : α) (u : V a) : last a u < Fintype.card (V a) := (attained a u).elim fun v h => h.2 ▸ (number a v).2
  refine ⟨fun a => Fintype.card (V a), fun a u => ⟨last a u, bound a u⟩, by polytime, by polytime, fun a u v => ?_⟩
  rw [Fin.mk.injEq]
  constructor
  · obtain ⟨u', from_u, hu⟩ := attained a u
    obtain ⟨v', from_v, hv⟩ := attained a v
    intro equal
    obtain rfl : u' = v' := (number a).injective (Fin.ext (by omega))
    exact from_u.trans (symm from_v)
  · intro path
    have : component a u = component a v := filter_congr fun _ _ => ⟨(symm path).trans, path.trans⟩
    simp only [last, this]

/-- An instance in which some variables have to be equal can be turned into an ordinary one in polynomial time. -/
theorem identify_variables [Nonempty D] (listed : Listed e V) {I : ∀ a, Instance Γ (V a)} (constraints : PTime e I)
    (pairs : PDec (ext e fun a => V a × V a) fun x => same x.1 x.2.1 x.2.2)
    (symmetric : ∀ a u v, same a u v → same a v u) :
    ∃ f : α → Input Γ, PTime e f ∧ ∀ a, f a ∈ CSP Γ ↔
      ∃ s : V a → D, (∀ c ∈ I a, (fun j => s (c.2 j)) ∈ Γ.rel c.1) ∧ ∀ u v, same a u v → s u = s v := by
  obtain ⟨n, name, hn, computed, names⟩ := number_components listed pairs symmetric
  refine ⟨fun a => ⟨n a, (I a).map fun c => ⟨c.1, fun j => name a (c.2 j)⟩⟩, by polytime, fun a => ⟨?_, ?_⟩⟩
  · intro ⟨s, solves⟩
    exact ⟨fun v => s (name a v), List.forall_mem_map.1 solves, fun u v h => congrArg s ((names a u v).2 (.single h))⟩
  · intro ⟨s, solves, respects⟩
    have factors : s.FactorsThrough (name a) := fun u v equal => by
      replace equal := (names a u v).1 equal
      induction equal with
      | refl => rfl
      | tail _ edge ih => exact ih.trans (respects _ _ edge)
    refine ⟨Function.extend (name a) s fun _ => Classical.arbitrary D, List.forall_mem_map.2 fun c mem => ?_⟩
    simpa only [factors.extend_apply] using solves c mem

end TractableCSP
