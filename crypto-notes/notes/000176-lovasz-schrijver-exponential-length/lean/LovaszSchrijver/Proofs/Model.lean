import LovaszSchrijver.Proofs.Simulations

/-!
# The proof systems prove what they should

The lower bound does not use this file, which tests the definitions. Each of the three systems refutes exactly the
unsatisfiable formulas. This holds even when the supply of variables is infinite, as it is in Theorem 1.1.
-/

namespace LSLowerBound
open ProofSystems
variable {V : Type} [DecidableEq V] {Φ : CNF V}

/-- LS refutes every unsatisfiable CNF, because it can imitate each step of resolution. -/
theorem exists_refutation (unsatisfiable : ¬Φ.Satisfiable) : ∃ lines, LovaszSchrijver.Refutation Φ lines := by
  have I := LovaszSchrijver.imitation Φ
  let Derived (C : Clause V) : Prop :=
    ∃ k, DerivableAtCost (LovaszSchrijver.Infers Φ) (fun _ => 1) [] (LovaszSchrijver.ofClause C) k
  have weaken {A C : Clause V} (sub : A ⊆ C) : Derived A → Derived C := fun ⟨_, hA⟩ =>
    ⟨_, I.congr (C ++ A) C (fun l => by simpa using @sub l) ▸ hA.cut (I.append C A)⟩
  have step (ps C) (rule : Resolution.Infers Φ ps C) (premises : ∀ A ∈ ps, Derived A) : Derived C := by
    cases rule with
    | clause mem sub => exact weaken sub ⟨_, I.clause _ mem⟩
    | weaken sub => exact weaken sub (premises _ (by simp))
    | resolve v hA hB =>
      have positive := weaken hA (premises _ (by simp))
      have negative := weaken hB (premises _ (by simp))
      by_cases ht : (v, true) ∈ C
      · exact weaken (by simp [ht]) positive
      by_cases hf : (v, false) ∈ C
      · exact weaken (by simp [hf]) negative
      obtain ⟨⟨_, positive⟩, _, negative⟩ := And.intro positive negative
      exact ⟨_, positive.cut ((negative.weaken (by simp)).cut ((I.cut C v ht hf).weaken (by simp)))⟩
  obtain ⟨R, derivation, empty⟩ := Resolution.refutable_iff.2 unsatisfiable
  obtain ⟨_, derived⟩ := derivation.forall_mem step _ empty
  obtain ⟨lines, valid, -, mem, -⟩ := derived [] .nil (by simp)
  exact ⟨lines, valid, by simpa [LovaszSchrijver.ofClause] using mem⟩

/-- All three systems are sound and complete. -/
theorem refutable_tfae (Φ : CNF V) : [¬Φ.Satisfiable, ∃ lines, LovaszSchrijver.Refutation Φ lines,
    ∃ lines, LovaszSchrijver.RefutationPlus Φ lines, ∃ lines, BranchAndCut.Refutation Φ lines].TFAE := by
  tfae_have 1 → 2 := exists_refutation
  tfae_have 2 → 3 := fun ⟨_, h⟩ => ⟨_, h.plus⟩
  tfae_have 3 → 4 := fun ⟨_, h⟩ => ⟨_, .ofPlus h⟩
  tfae_have 4 → 1 := fun ⟨_, h⟩ => h.sound
  tfae_finish

open BranchAndCut in
/-- The Branch rule at work: under either value of `v`, one of the clauses `v` and `¬v` reads `-1 ≥ 0`. -/
theorem branch_example (v : V) : Derivation (Infers [[(v, true)], [(v, false)]])
    [contradiction, ⟨Function.update (fun _ => none) v (some true), fun _ => -1⟩,
      ⟨Function.update (fun _ => none) v (some false), fun _ => -1⟩] := by
  have case (b : Bool) : Infers [[(v, true)], [(v, false)]] []
      ⟨Function.update (fun _ => none) v (some b), fun _ => -1⟩ :=
    .clause (C := [(v, !b)]) (by cases b <;> simp) fun x hx => by
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
      simp [literal, hx v b (by simp)]
  exact ((Derivation.nil.cons (case false) (by simp)).cons (case true) (by simp)).cons
    (.branch (p := ⟨Function.update (fun _ => none) v (some false), fun _ => -1⟩)
      (q := ⟨Function.update (fun _ => none) v (some true), fun _ => -1⟩) v (Line.everywhere_linear (.const _)) rfl
      ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ => rfl⟩) (by simp)

end LSLowerBound
