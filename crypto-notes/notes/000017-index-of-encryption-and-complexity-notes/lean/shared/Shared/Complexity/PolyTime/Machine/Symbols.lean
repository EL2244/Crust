import Shared.Complexity.PolyTime.Machine.TM2

/-! Only finitely many symbols are used by a Turing machine with finite control; its initial and final
configurations. -/

noncomputable section

namespace Complexity

open Turing TM2 Function

section
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- The set of symbols that a statement can push. -/
def pushed : Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => ⟨k, f v⟩) ∪ pushed q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushed q
  | .branch _ q q' => pushed q ∪ pushed q'
  | .goto _ | .halt => ∅

theorem finite_pushed [Finite σ] (q : Stmt Γ Λ σ) : (pushed q).Finite := by
  induction q with
  | push _ _ _ ih => exact (Set.finite_range _).union ih
  | branch _ _ _ ih ih' => exact ih.union ih'
  | goto | halt => exact Set.finite_empty
  | _ => assumption
end

variable (tm : FinTM2)

/-- The input symbols, the output symbols, and the symbols that the machine can push. -/
def symbols : Set (Σ k, tm.Γ k) := Set.range (Sigma.mk tm.k₀) ∪ Set.range (Sigma.mk tm.k₁) ∪ ⋃ l, pushed (tm.m l)

theorem input_mem_symbols (b : tm.Γ tm.k₀) : ⟨_, b⟩ ∈ symbols tm := .inl (.inl ⟨b, rfl⟩)
theorem output_mem_symbols (b : tm.Γ tm.k₁) : ⟨_, b⟩ ∈ symbols tm := .inl (.inr ⟨b, rfl⟩)
theorem pushed_subset_symbols (l : tm.Λ) : pushed (tm.m l) ⊆ symbols tm := fun _ h => .inr (Set.mem_iUnion_of_mem l h)

theorem finite_symbols (A : TM2ComputableAux Bool Bool) : (symbols A.tm).Finite :=
  have := A.tm.ΛFin
  have := A.tm.σFin
  have := A.tm.Γk₀Fin
  have := Finite.of_equiv _ A.outputAlphabet.symm
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_iUnion fun _ => finite_pushed _)

theorem initList_eq (l : List (tm.Γ tm.k₀)) :
    initList tm l = ⟨some tm.main, tm.initialState, update (fun _ => []) tm.k₀ l⟩ :=
  congrArg _ (funext fun k => by by_cases e : k = tm.k₀ <;> [subst e; skip] <;> simp [*])

theorem haltList_stk (l : List (tm.Γ tm.k₁)) : (haltList tm l).stk tm.k₁ = l := by simp [haltList]

end Complexity
