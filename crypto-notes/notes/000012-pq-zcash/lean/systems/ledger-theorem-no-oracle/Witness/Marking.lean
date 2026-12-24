import MainLines.Statements
/-! A small marking game. -/
namespace TapeTheorems.Witness
open MarkingGame in
/-- The event Two can occur under the hypothesis on paths. -/
theorem two_occurs : let σ : Hist Bool → List Bool := fun h => [!h.isEmpty]
    (∀ h l e l', σ h = l ++ e :: l' → l = []) ∧ Two (fun _ => []) (hist σ (fun _ => true) 2) :=
  ⟨fun h l e l' => by cases l <;> simp, false, true, by decide, rfl, ⟨([false], some false), by decide, rfl⟩,
    ⟨([true], some true), by decide, rfl⟩⟩
end TapeTheorems.Witness
