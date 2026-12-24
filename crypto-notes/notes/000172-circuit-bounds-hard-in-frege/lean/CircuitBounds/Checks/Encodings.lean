import CircuitBounds.Seeded
/-!
# Which formulas the theorems for every encoding cover

The conditions of Definition 9.1 may be written as any CNF, and a refutation may use further variables.
-/
namespace CircuitBounds
open ProofSystems
variable {V : Type} {n s : ℕ} {f : Input n → Bool}

/-- **A CNF in the variables of Circuit_s(f) is an encoding if each clause holds as soon as one gate is right on one input.** -/
theorem isEncoding_of_local {Φ : CNF (Var n s)}
    (isLocal : ∀ C ∈ Φ, ∃ α g, ∀ K : Description n s, K.RightAt f α g → Clause.Holds C K.assignment) : IsEncoding Φ s f :=
  fun U fits => U.reduces_of_local f fits Description.assignment (U.describe_isAtomic f fits) isLocal

/-- **An encoding remains one if the variables in `W` are added to the language.** -/
theorem IsEncoding.further_variables {Φ : CNF V} (encoding : IsEncoding Φ s f) (W : Type) :
    IsEncoding (V := V ⊕ W) (Φ.map (List.map fun l => (.inl l.1, l.2))) s f := fun U fits => by
  obtain ⟨ρ, reduces⟩ := encoding U fits
  refine ⟨Sum.elim ρ fun _ => .const false, ?_⟩
  rintro _ ⟨_, mem, rfl⟩
  obtain ⟨C, old, rfl⟩ := List.mem_map.1 mem
  exact (reduces _ ⟨C, old, rfl⟩).mono fun y ⟨l, literal, value⟩ => ⟨_, List.mem_map_of_mem literal, value⟩

end CircuitBounds
