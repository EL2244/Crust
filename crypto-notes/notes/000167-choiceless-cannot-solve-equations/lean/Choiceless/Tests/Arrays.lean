import Choiceless.Runs.Used
/-! The other tests keep their data in nullary symbols. Here a rule fills an array that is indexed by sets, and an
attempt to pick an atom ends in a clash. -/
namespace Choiceless.Tests
open HF

/-- A single unary dynamic symbol `F`. -/
inductive ArraySymbol : ℕ → Type
  | F : ArraySymbol 1

abbrev array : Vocabulary := ⟨ArraySymbol, fun _ => Empty⟩

variable {τ : Vocabulary} (𝔄 : FinStructure τ) (S : State array 𝔄.Elem)

/-- The state after the rule "forall `v ∈ Atoms` do `F(index) := v`". -/
noncomputable def writeAtoms (index : Term τ array 1) : State array 𝔄.Elem :=
  let rule : Rule τ array 0 := .forAll (.static .atoms Fin.elim0) (.assign .F (fun _ => index) (.var 0))
  successor S (rule.updates 𝔄 S Fin.elim0)

/-- With the index `{v}`, all the entries are written in one step. -/
theorem array_is_filled (a : 𝔄.Elem) :
    writeAtoms 𝔄 S (.static .pair fun _ => .var 0) ⟨.F, fun _ => .set {atom a}⟩ = atom a := by
  refine successor_eq_iff.2 (.inl ⟨?_, ?_⟩)
  · rintro ⟨l, y, y', h, h', ne⟩
    obtain ⟨v, -, h⟩ := Set.mem_iUnion₂.1 h
    obtain ⟨v', -, h'⟩ := Set.mem_iUnion₂.1 h'
    simp_all [Rule.updates, Term.value, Static.apply, funext_iff]
  · simp [Rule.updates, Term.value, Static.apply]

/-- With the index `0` and at least two atoms, the updates clash and nothing changes. -/
theorem picking_fails [Nontrivial 𝔄.Elem] : writeAtoms 𝔄 S (.static .zero Fin.elim0) = S := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne 𝔄.Elem
  refine funext fun l => dite_eq_right fun h => h.1 ⟨⟨.F, fun _ => 0⟩, atom a, atom b, ?_⟩
  simpa [Rule.updates, Term.value, Static.apply] using ne

end Choiceless.Tests
