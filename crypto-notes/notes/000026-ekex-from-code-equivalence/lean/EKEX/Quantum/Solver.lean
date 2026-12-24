import EKEX.Quantum.Basic
import Shared.Quantum.Programs.Extraction

/-! # A program that finds permutations refutes the assumption -/

noncomputable section
namespace EKEX
open Complexity Shared.Quantum
set_option exponentiation.threshold 3000
variable {G : GateSet} {p N k P : ℕ} [Modulus p]

/-- The bits of the program's input and output are named as the assumption names them. On the instance `(X, π)` it finds a permutation
with probability at least `chance H X π`. -/
theorem not_PCE_of_program {α β : Type} [Register α] [Register β] (solve : letI := longModel G; Program α β)
    (input : Idx (Code p (Fin N) × Code p (Fin N)) ≃ Idx α) (output : Idx (Fin N → Fin N) ↪ Idx β)
    (cost : letI := longModel G; solve.cost ≤ 2 ^ P) (small : P ≤ 2000) {chance : LongHash → Code p (Fin N) → Equiv.Perm (Fin N) → ℝ}
    (wins : Mostly fun H => 0.50001 ≤ (randomCode p (Fin N) k).ex fun X => (unif (Equiv.Perm (Fin N))).ex (chance H X))
    (finds : letI := longModel G
      ∀ H X π, 0 < chance H X π → ∃ a : α, (∀ i, bit (input i) a = bit i (X, X.restrict π)) ∧
        chance H X π ≤ outcomeProb ((solve.op H).mulVec (ket a)) fun y =>
          ∃ π' : Equiv.Perm (Fin N), (∀ j, bit (output j) y.1 = bit j (⇑π')) ∧ X.restrict π' = X.restrict π) :
    ¬PCE G p N k P := by
  letI := longModel G
  obtain ⟨A, gates, close⟩ := solve.runs.exists_algorithm input (output.trans ⟨.inl, Sum.inl_injective⟩)
  have precise := mul_precision_le cost small
  have same : Solver.gates (G := G) (p := p) (N := N) A = Model.cost A.circuit :=
    congrArg List.sum (List.map_congr_left fun step _ => by cases step <;> rfl)
  refine fun hard => absurd (hard A (same.trans_le (by exact_mod_cast gates.trans cost))) (not_lt.2 ?_)
  classical
  let Wins H := 0.50001 ≤ (randomCode p (Fin N) k).ex fun X => (unif (Equiv.Perm (Fin N))).ex (chance H X)
  refine le_trans ?_ (Law.ex_mono _ (φ := fun H => if Wins H then 0.50001 - 1 / 2 ^ 100 else 0) fun H => ?_)
  · have : 1 - (unif LongHash).pr Wins ≤ 1 / 2 ^ 200 := (Law.pr_not _ _).ge.trans wins
    rw [Law.ex_ite]; linarith
  split_ifs with win
  · refine (sub_le_sub_right win _).trans ?_
    rw [← Law.ex_const (randomCode p (Fin N) k) (1 / 2 ^ 100), ← Law.ex_sub]
    refine Law.ex_mono _ fun X => ?_
    rw [← Law.ex_const (unif (Equiv.Perm (Fin N))) (1 / 2 ^ 100), ← Law.ex_sub]
    refine Law.ex_mono _ fun π => ?_
    rcases le_or_gt (chance H X π) 0 with none | some
    · exact le_trans (by linarith) (outcomeProb_nonneg _ _)
    obtain ⟨a, reads, found⟩ := finds H X π some
    have close := (abs_le.1 (close H a fun out => ∃ π' : Equiv.Perm (Fin N), out = wiresOf (⇑π') ∧ X.restrict π' = X.restrict π)).1
    rw [show qubits a ∘ input = wiresOf (X, X.restrict π) from funext fun i => congrArg (fun b : F2 => decide (b = 1)) (reads i),
      le_sub_iff_add_le] at close
    refine le_trans ?_ (close.trans_eq (by congr <;> exact Subsingleton.elim _ _))
    rw [neg_add_eq_sub]
    exact sub_le_sub (found.trans (outcomeProb_mono _ fun y ⟨π', writes, right⟩ =>
      ⟨π', funext fun j => congrArg (fun b : F2 => decide (b = 1)) (writes j), right⟩)) precise
  · exact Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => outcomeProb_nonneg _ _

/-- **The contradiction.** -/
theorem Quantum.not_PCE {K : LongHash → Code p (Fin N) × Code p (Fin N) → Law (Fin N → Fin N)}
    (h : Quantum G K (0.999 * 2 ^ P)) (short : N ≤ 2 ^ 14) (large : 100 ≤ P) (small : P ≤ 950)
    (wins : Mostly fun H => 0.5001 ≤ (randomCode p (Fin N) k).ex fun X => (unif (Equiv.Perm (Fin N))).ex fun π =>
      (K H (X, X.restrict π)).pr fun f => ∃ π' : Equiv.Perm (Fin N), f = π' ∧ X.restrict π' = X.restrict π) :
    ¬PCE G p N k P := by
  letI := longModel G
  obtain ⟨g, q, ⟨R, h, close⟩, size⟩ := h
  obtain ⟨g0, q0⟩ := h.nonneg
  obtain ⟨solve, cost, law⟩ := h.program
  have : g ^ 2 ≤ (2 ^ 950) ^ 2 := pow_le_pow_left₀ g0 (by linarith [pow_le_pow_right₀ (one_le_two (α := ℝ)) small]) 2
  refine not_PCE_of_program solve ⟨(⟨·, ()⟩), (·.1), fun _ => rfl, fun _ => rfl⟩ ⟨(⟨·, ()⟩), fun _ _ => congrArg Sigma.fst⟩ (by linarith) (by omega)
    (chance := fun H X π => ((K H (X, X.restrict π)).pr fun f => ∃ π' : Equiv.Perm (Fin N), f = π' ∧ X.restrict π' = X.restrict π) - 1 / 2 ^ 100)
    (wins.mono fun H win => by simp only [Law.ex_sub, Law.ex_const]; linarith) fun H X π _ => ⟨bits (X, X.restrict π), fun _ => rfl, ?_⟩
  let Right (r : Raw (Fin N → Fin N)) := ∃ π' : Equiv.Perm (Fin N), (∀ j, r j = bit j (⇑π')) ∧ X.restrict π' = X.restrict π
  refine sub_le_iff_le_add.2 (le_trans ?_ (((close H (X, X.restrict π)).symm.pr_le Right).trans (add_le_add (law H _ Right).ge (by linarith))))
  exact Law.pr_mono _ fun f ⟨π', e, right⟩ => ⟨π', fun _ => e ▸ rfl, right⟩

end EKEX
