import Mathlib

/-!
# From true equations to a system

A short list of true equations becomes a satisfiable system in two steps: the values that occur are numbered, and the
list is padded with a trivial equation.
-/

namespace RigidMatrices

variable {A V E : Type} {W : ℕ}

/-- If each of few equations mentions few values, then all these values can be named by numbers below `W`. The name of
`zero` serves for padding. -/
theorem exists_names (facts : List A) (values : A → List V) (zero : V) {arity : ℕ}
    (short : ∀ f, (values f).length ≤ arity) (room : arity * facts.length < W) :
    ∃ (name : V → Fin W) (X : ℕ → V), X (name zero) = zero ∧ ∀ f ∈ facts, ∀ x ∈ values f, X (name x) = x := by
  classical
  let all := zero :: facts.flatMap values
  have length : (facts.flatMap values).length ≤ arity * facts.length := by
    simpa [mul_comm] using List.sum_le_length_nsmul (facts.map fun f => (values f).length) arity (by simp [short])
  have named (x : V) : ∃ i : Fin W, x ∈ all → all[i.val]?.getD zero = x := by
    by_cases mem : x ∈ all
    · obtain ⟨i, lt, e⟩ := List.getElem_of_mem mem
      exact ⟨⟨i, lt.trans_le (show _ + 1 ≤ W by omega)⟩, fun _ => by rw [List.getElem?_eq_getElem lt]; exact e⟩
    · exact ⟨⟨0, by omega⟩, fun h => (mem h).elim⟩
  choose name correct using named
  exact ⟨name, fun i => all[i]?.getD zero, correct _ List.mem_cons_self,
    fun f hf x hx => correct x (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, hx⟩))⟩

/-- A table of `W` true entries, with one for each member of a list. -/
theorem exists_table (facts : List A) (room : facts.length ≤ W) {Holds : E → Prop} (States : E → A → Prop) {padding : E}
    (trivial : Holds padding) (each : ∀ f ∈ facts, ∃ e, Holds e ∧ States e f) :
    ∃ table : Fin W → E, (∀ i, Holds (table i)) ∧ ∀ f ∈ facts, ∃ i, States (table i) f := by
  choose entry holds states using each
  refine ⟨fun i => if h : i.val < facts.length then entry _ (List.getElem_mem h) else padding, fun i => ?_,
    fun f mem => ?_⟩
  · dsimp only
    split_ifs
    exacts [holds _ _, trivial]
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, lt.trans_le room⟩, by simpa only [dite_eq_left lt] using states _ mem⟩

end RigidMatrices
