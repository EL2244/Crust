import NumberPartitioning.Background.Calls
import NumberPartitioning.Background.Coefficients

/-! # Solvers that have small quantum circuits -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum

variable {ι κ : Type} [Fintype ι] [Fintype κ] {q M K s s' : ℕ} [NeZero q] {φ φ' : ℝ}

/-- The probability that a solver fails on uniform residues. -/
def failureRate (S : Solver q ι K) : ℝ := (unif (ι → ZMod q)).ex fun a => (S a).pr fun x => ¬IsRelation a x

theorem failureRate_eq (S : Solver q ι K) : failureRate S = 1 - successRate S := by
  simp only [failureRate, successRate, Law.pr_not, Law.ex_sub, Law.ex_const]

theorem failureRate_nonneg (S : Solver q ι K) : 0 ≤ failureRate S := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
theorem failureRate_le_one (S : Solver q ι K) : failureRate S ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- The probability that `S` solves `⟨x, a⟩ = t`, for uniform `a` and `t`. -/
def solutionRate (S : (ι → ZMod q) × ZMod q → Law (ι → Coeff K)) : ℝ :=
  (unif ((ι → ZMod q) × ZMod q)).ex fun v => (S v).pr fun x => combination x v.1 = v.2

/-- There is an **(M, K, φ)-SIS solver** of size `s`: given `M` uniform residues, it returns a relation with coefficients up
to `K`, except with probability `φ`. -/
def HasSolver (q : ℕ) [NeZero q] (M K : ℕ) (φ : ℝ) (s : ℕ) : Prop :=
  ∃ S : Solver q (Fin M) K, HasQuantumCirc S s ∧ failureRate S ≤ φ

theorem HasSolver.mono : HasSolver q M K φ s → φ ≤ φ' → s ≤ s' → HasSolver q M K φ' s'
  | ⟨S, size, fails⟩, hφ, hs => ⟨S, size.mono hs, fails.trans hφ⟩

theorem HasSolver.nonneg : HasSolver q M K φ s → 0 ≤ φ
  | ⟨S, _, fails⟩ => (failureRate_nonneg S).trans fails

/-- The empty list has no relation. -/
theorem HasSolver.length_pos : HasSolver q M K φ s → φ < 1 → 0 < M
  | ⟨S, _, fails⟩, lt => Nat.pos_of_ne_zero <| by
    rintro rfl
    refine (fails.trans_lt lt).not_ge (Law.const_le_ex _ fun a => (Law.pr_eq_one _ ?_).ge)
    exact fun x ⟨⟨i, _⟩, _⟩ => i.elim0

/-- The names of the positions do not matter. -/
theorem exists_solver_of_equiv (e : ι ≃ κ) {S : Solver q ι K} (size : HasQuantumCirc S s) :
    ∃ S' : Solver q κ K, HasQuantumCirc S' s ∧ failureRate S' = failureRate S := by
  refine ⟨fun a => (S fun i => a (e i)).map fun x k => x (e.symm k), ?_, ?_⟩
  · have injective {ι κ : Type} (e : ι ≃ κ) (β : Type) :
        Function.Injective fun j : Σ _ : ι, β => (⟨e j.1, j.2⟩ : Σ _ : κ, β) :=
      (Equiv.sigmaCongrLeft (β := fun _ => β) e).injective
    have input := size.restrict (Z := κ → ZMod q) (fun a i => a (e i)) _ (injective e (Idx (ZMod q))) fun _ _ => rfl
    exact input.select (Z := κ → Coeff K) (fun x k => x (e.symm k)) _ (injective e.symm (Idx (Coeff K))) fun _ _ => rfl
  · have renamed : (law fun (a : κ → ZMod q) i => a (e i)) = unif (ι → ZMod q) := law_bijective e.bijective.comp_right
    rw [failureRate, failureRate, ← ex_unif_comp renamed]
    refine Law.ex_congr _ fun a => (Law.pr_map ..).trans (Law.pr_congr _ fun x => not_congr (and_congr ?_ ?_))
    · exact ⟨fun ⟨k, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨e i, by simpa using h⟩⟩
    · rw [combination, combination, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply]

theorem hasSolver_iff (card : Fintype.card ι = M) :
    HasSolver q M K φ s ↔ ∃ S : Solver q ι K, HasQuantumCirc S s ∧ failureRate S ≤ φ := by
  have e := Fintype.equivFinOfCardEq card
  constructor <;> rintro ⟨S, size, fails⟩
  · exact (exists_solver_of_equiv e.symm size).imp fun _ h => ⟨h.1, h.2.trans_le fails⟩
  · exact (exists_solver_of_equiv e size).imp fun _ h => ⟨h.1, h.2.trans_le fails⟩

end NumberPartitioning
