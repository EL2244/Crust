import FregeModP.Background.OrdinaryFrege
import FregeModP.Sanity.Definitions
import FregeModP.Sanity.Formulas
import FregeModP.Sanity.Reckhow
import FregeModP.Functionals
import FregeModP.LowerBounds.Pigeons
/-!
# Tests of the definitions

A lower bound would be empty if there were no refutations at all, and an upper bound if the system were unsound or if no
system were complete. This file excludes all three. It also shows that interpretations on a board exist, and that they
are not free. There are more tests in other files.

* `Background/OrdinaryFrege`: ordinary Frege systems, as the shared library defines them, are systems in our sense.
* `Sanity/Formulas`: the formulas are unsatisfiable exactly when they should be, and the grid carries a small Tseitin
  formula.
* `Sanity/Definitions`: depth, ε and ρ are the paper's, and further variables would not shorten a refutation.
* `Sanity/Reckhow`: for one modulus, different sets of rules do simulate each other.
-/
namespace FregeModP
open ProofSystems

/-- Shoenfield's system is complete, and every complete system refutes exactly the unsatisfiable CNFs in one constant
depth. -/
theorem sound_and_complete (p : ℕ) :
    (System.ofFrege p (Frege.shoenfield connectives)).Complete ∧ ∀ F : System p, F.Complete →
      ∃ d, ∀ (V : Type) (Φ : CNF V), (∃ lines, F.Refutation Φ d lines) ↔ ¬Φ.Satisfiable := by
  refine ⟨complete_ofFrege (Frege.shoenfield_complete (by decide) (by decide)) (List.Subset.refl _), fun F complete =>
    ?_⟩
  obtain ⟨d, refutes⟩ := complete.refutes
  exact ⟨d, fun V Φ => ⟨fun ⟨_, refutation⟩ => refutation.unsatisfiable, refutes V Φ⟩⟩

/-- The MOD_p axioms alone are not complete. -/
theorem not_complete_nil (p : ℕ) : ¬System.Complete ([] : System p) := by
  intro complete
  obtain ⟨lines, derivation, mem, -⟩ :=
    complete [] (.const true) (by simp [Formula.ModFree]) (by simp [Entails, Formula.eval])
  obtain ⟨premises, infers, -⟩ := derivation.exists_premises _ mem
  generalize eq : Formula.const true = A at infers
  cases infers with
  | hypothesis h => cases h
  | modAxiom h => cases h <;> cases eq
  | rule σ h => cases h

/-- So Theorem 1.1 is about refutations that exist, in every complete system and from some depth on. -/
theorem pigeonhole_refutable {p : ℕ} {F : System p} (complete : F.Complete) :
    ∃ d₀, ∀ d ≥ d₀, ∀ n, ∃ lines, F.Refutation (PHP (n + 1) n) d lines := by
  obtain ⟨d₀, refutes⟩ := (sound_and_complete p).2 F complete
  refine ⟨d₀, fun d hd n => ?_⟩
  obtain ⟨lines, refutation⟩ := (refutes _ _).2 (mt PHP_satisfiable_iff.1 n.not_succ_le_self)
  exact ⟨lines, refutation.mono (List.Subset.refl _) hd⟩

/-- Every board interprets its own bijection, in degree 2. -/
theorem board_interprets (p m n : ℕ) : (board p m n).Interprets 2 (ontoFPHP m n) :=
  (locallyTrue_ontoFPHP m n).interprets

/-- The boards of Theorem 11.1 do not interpret everything: below the degree 2^s, the empty clause does not follow. -/
theorem not_interprets_empty (p : ℕ) [Fact p.Prime] {a s n c : ℕ} (room : a * (p + 2) ^ s ≤ n) (low : c < 2 ^ s) :
    ¬(board p (n + a * p ^ s) n).Interprets c ([[]] : CNF Empty) := by
  rintro ⟨X, -, follows⟩
  obtain ⟨Λ, one, tests⟩ := exists_design p (a := a) (s := s) (n := n) (by omega)
  exact one_ne_zero (one.symm.trans (tests 1 (Equations.mono_I _ (by simpa using follows [] (.head _))
    (Nat.le_sub_one_of_lt low))))

end FregeModP
