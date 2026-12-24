import Shared.ProofSystems.Derivation.Basic
import Superquadratic.Tautologies.Meaning
import Superquadratic.Balancing.Inferences
/-!
# Balanced refutations exist

Trying all assignments refutes unsatisfiable constraints with exponentially many lines, all of them short.
-/
namespace Superquadratic
open ProofSystems ProofSystems.Frege
variable {V : Type}

private def rule (premises : List (Formula ℕ)) (conclusion : Formula ℕ)
    (sound : Entails premises conclusion := by intro x; simp [Formula.eval] <;> grind) : Rule :=
  ⟨premises, conclusion, sound⟩

/-- Rules for clauses. -/
def clauseRules : System :=
  [rule [] (∼(.var 0) ⋎ .var 0 ⋎ .var 2), rule [.var 1 ⋎ .var 2] (.var 1 ⋎ .var 0 ⋎ .var 2),
    rule [.var 0] (.var 0 ⋎ .var 2), rule [(.var 0 ⋎ .var 1) ⋎ .var 2, ∼(.var 0) ⋎ .var 2] (.var 1 ⋎ .var 2),
    rule [.const false ⋎ .var 2] (.var 2), rule [.var 0 ⋎ .var 2, ∼(.var 0) ⋎ .var 2] (.var 2)]

/-- The clause that fails exactly if the variables in the list have the values x. -/
def differs (x : V → Bool) (vs : List V) : Formula V := any vs fun v => .literal (v, !x v)

theorem size_differs_le (x : V → Bool) (vs : List V) : (differs x vs).size ≤ 3 * vs.length + 1 := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih => exact Nat.succ_le_succ ((Nat.add_le_add (Formula.size_literal_le _) ih).trans (by simp; omega))

theorem vars_differs (x : V → Bool) (vs : List V) : (differs x vs).vars = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact (congrArg _ ih).trans (by dsimp only; cases x v <;> rfl)

theorem exists_derivation_of_short_lines [DecidableEq V] {cs : List (Formula V)} {r : ℕ} (pos : 0 < r)
    (unsatisfiable : ∀ x, ∃ C ∈ cs, C.eval x = false) (small : ∀ C ∈ cs, C.vars.length ≤ r) :
    ∃ lines, Derivation (clauseRules.Infers (InitialFormula cs r)) lines ∧ .const false ∈ lines ∧
      ∀ A ∈ lines, A.size ≤ 3 * (cs.flatMap Formula.vars).length + 10 * r := by
  generalize hn : (cs.flatMap Formula.vars).length = n
  let R (ps : List (Formula V)) (A : Formula V) := clauseRules.Infers (InitialFormula cs r) ps A ∧ A.size ≤ 3 * n + 10 * r
  suffices Derivable R (differs (fun _ => false) []) from
    let ⟨lines, derived, mem⟩ := this
    ⟨lines, derived.mono fun _ _ => And.left, mem, derived.forall_mem fun _ _ h _ => h.2⟩
  have by_rule (i : Fin 6) (P Q K : Formula V) (h : ∀ A ∈ (clauseRules.get i).premises, Derivable R (A.subst ([P, Q].getD · K)))
      (short : ((clauseRules.get i).conclusion.subst ([P, Q].getD · K)).size ≤ 3 * n + 10 * r) :
      Derivable R ((clauseRules.get i).conclusion.subst ([P, Q].getD · K)) :=
    .infer ⟨.rule _ (List.get_mem ..), short⟩ (List.forall_mem_map.2 h)
  -- A literal of a clause implies the clause.
  have member (x : V → Bool) (us : List V) (few : us.length ≤ n) (v) (hv : v ∈ us) :
      Derivable R (∼(.literal (v, !x v)) ⋎ differs x us) := by
    have short (us : List V) (few : us.length ≤ n) : (∼(.literal (v, !x v)) ⋎ differs x us).size ≤ 3 * n + 10 * r := by
      have := size_differs_le x us
      have := Formula.size_literal_le (v, !x v)
      simp only [Formula.size]
      omega
    induction hv with
    | head us => exact by_rule 0 (.literal (v, !x v)) (.const false) (differs x us) nofun (short _ few)
    | @tail v' us _ ih =>
      exact by_rule 1 (.literal (v', !x v')) ∼(.literal (v, !x v)) (differs x us)
        (List.forall_mem_singleton.2 (ih (Nat.le_of_succ_le few))) (short _ few)
  -- Once all the variables have values, a constraint fails.
  have leaf (x : V → Bool) (us : List V) (few : us.length ≤ n) (all : cs.flatMap Formula.vars ⊆ us) :
      Derivable R (differs x us) := by
    obtain ⟨C, hC, fails⟩ := unsatisfiable x
    have size := size_differs_le x us
    have short (vs : List V) (h : vs.length ≤ r) : (differs x vs ⋎ differs x us).size ≤ 3 * n + 10 * r := by
      have := size_differs_le x vs
      simp only [Formula.size]
      omega
    have shrink (vs : List V) (sub : vs ⊆ us) (h : vs.length ≤ r) (derived : Derivable R (differs x vs ⋎ differs x us)) :
        Derivable R (differs x us) := by
      induction vs with
      | nil =>
        exact by_rule 4 (.const false) (.const false) _ (List.forall_mem_singleton.2 derived)
          (show (differs x us).size ≤ _ by omega)
      | cons v vs ih =>
        obtain ⟨hv, sub⟩ := List.cons_subset.1 sub
        exact ih sub (Nat.le_of_succ_le h) (by_rule 3 (.literal (v, !x v)) (differs x vs) (differs x us)
          (List.forall_mem_cons.2 ⟨derived, List.forall_mem_singleton.2 (member x us few v hv)⟩)
          (short vs (Nat.le_of_succ_le h)))
    have := size_differs_le x C.vars
    have := small C hC
    have initial : InitialFormula cs r (differs x C.vars) := ⟨by omega, C, hC, by simp [vars_differs], fun y holds => by
      by_contra none
      rw [differs, eval_any] at none
      have same : C.eval y = C.eval x := Formula.eval_congr fun v hv => by
        by_contra ne
        exact none ⟨v, hv, (Formula.eval_literal y _).2 (Bool.eq_not_iff.2 ne)⟩
      simp [same, fails] at holds⟩
    exact shrink C.vars (List.Subset.trans (fun _ hv => List.mem_flatMap_of_mem hC hv) all) this
      (by_rule 2 (differs x C.vars) (.const false) (differs x us)
        (List.forall_mem_singleton.2 (.infer ⟨.hypothesis initial, initial.1.trans (Nat.le_add_left ..)⟩ nofun)) (short _ this))
  -- Both values of each remaining variable are tried.
  have tree (vs us : List V) (x : V → Bool) (few : us.length + vs.length ≤ n) (all : cs.flatMap Formula.vars ⊆ vs ++ us) :
      Derivable R (differs x us) := by
    induction vs generalizing us x with
    | nil => exact leaf x us few all
    | cons v vs ih =>
      rw [List.length_cons] at few
      by_cases old : v ∈ us
      · exact ih us x (by omega) fun a ha => by have := all ha; grind
      have branch (c : Bool) : Derivable R (.literal (v, !c) ⋎ differs x us) := by
        have := ih (v :: us) (Function.update x v c) (by rw [List.length_cons]; omega) fun a ha => by have := all ha; grind
        have same : differs (Function.update x v c) us = differs x us :=
          congrArg (List.foldr _ _) (List.map_congr_left fun a ha => by
            rw [Function.update_of_ne (ne_of_mem_of_not_mem ha old)])
        rwa [show differs _ (v :: us) = .literal (v, !Function.update x v c v) ⋎ differs _ us from rfl,
          Function.update_self, same] at this
      have := size_differs_le x us
      exact by_rule 5 (.var v) (.var v) (differs x us)
        (List.forall_mem_cons.2 ⟨branch false, List.forall_mem_singleton.2 (branch true)⟩)
        (show (differs x us).size ≤ _ by omega)
  exact tree (cs.flatMap Formula.vars) [] _ ((Nat.zero_add _).trans hn).le (by simp)

end Superquadratic
