import LinearLength.Attacks.LowNoise.Algorithm
import LinearLength.Attacks.Tests

/-! # Without noise, Gaussian elimination recognizes the equations -/

noncomputable section

namespace LinearLength
open Complexity Filter Fintype Matrix

variable {n : ℕ}

/-- Some secret satisfies all the equations. -/
def Solvable {K : Type} [Field K] (H : Triples) (y : H.Edge → Equation K) : Prop :=
  ∃ x : H.Unknown → K, ∀ e, (y e).2 = ∑ i, (y e).1 i * x (H.unknown e i)

open Classical in
theorem exists_solvable_circuits (H : ℕ → Triples) (few : ∀ m, card (H m).Unknown ≤ (H m).M) : ∃ c, ∀ m,
    HasCirc (fun y : (H m).Edge → Equation (GF n) => if Solvable (H m) y then (1 : F2) else 0) (((H m).M + 2) ^ c) := by
  have few_edges : PBound (fun m => enc (H m).M) fun m => (H m).M := PTime.pbound PTree.self
  obtain ⟨_, _, e, -, short, unknowns, triples, -⟩ :=
    exists_computed_from_advice (F := GF n) H (fun _ => ⊥) few_edges (few_edges.of_le few)
  have edges := triples.listed
  have coefficients : PTime (ext e fun m => (H m).Edge → Equation (GF n)) fun p j v =>
      LowNoise.column (H p.1) (fun j => (p.2 j).1) v j := by polytime
  have machine : PDec (ext e fun m => (H m).Edge → Equation (GF n)) fun p => Solvable (H p.1) p.2 :=
    (PDec.solvable (b := fun p j => (p.2 j).2) (.const _) (unknowns.pull _ ptree_ext) coefficients.matrixOf
      (by polytime)).congr fun p => by
        simp only [Solvable, funext_iff, mulVec, dotProduct, of_apply, LowNoise.sum_column_mul, eq_comm]
  obtain ⟨size, polynomial, circuits⟩ := machine.hasCirc (p := fun m => Solvable (H m)) (.arrow edges (.const _))
  obtain ⟨c, small⟩ := exists_le_pow_of_pbound (polynomial.pull_of_size id short)
  exact ⟨c, fun m => (hasCirc_decide.1 (circuits m)).mono (small m)⟩

/-- Equations without noise have a solution, and random ones rarely do if they outnumber the unknowns. -/
theorem solvable_separates {K : Type} [Field K] [Fintype K] {H : Triples} (κ : Law K)
    (many : card H.Unknown + 2 ≤ H.M) : Separates H κ 0 (Solvable H) (1 / 4) where
  noisy x := by
    have none := Law.pr_exists_le_card_mul_const (equationsOf H κ 0 x) (p := 0)
      (E := fun e y => (y e).2 ≠ ∑ i, (y e).1 i * x (H.unknown e i)) fun e =>
        (Law.pr_pi_apply (fun e => noisyEquation κ 0 fun i => x (H.unknown e i)) e
          fun y => y.2 ≠ ∑ i, y.1 i * x (H.unknown e i)).trans_le
            ((κ.iid (Fin 3)).ex_le_const fun _ => pr_corrupt_ne le_rfl _)
    refine (Law.pr_mono _ fun y unsolvable => ?_).trans (none.trans (by norm_num))
    exact not_forall.1 fun solves => unsolvable ⟨x, solves⟩
  random := by
    classical
    have two : (2 : ℝ) ≤ card K := by exact_mod_cast one_lt_card
    have each (x : H.Unknown → K) : (randomEquations H κ).pr
        (fun y => ∀ e, (y e).2 = ∑ i, (y e).1 i * x (H.unknown e i)) ≤ (1 / card K) ^ H.M := by
      refine (Law.pr_pi_forall _ fun e (y : Equation K) => y.2 = ∑ i, y.1 i * x (H.unknown e i)).trans_le ?_
      simp [randomEquation, Law.pr_prod, pr_unif_eq, Hypergraph.M]
    obtain ⟨d, length⟩ := Nat.exists_eq_add_of_le many
    calc _ ≤ card (H.Unknown → K) * (1 / card K : ℝ) ^ H.M := Law.pr_exists_le_card_mul_const _ each
      _ = (1 / card K) ^ (2 + d) := by
          rw [length, card_fun, add_assoc, pow_add, Nat.cast_pow, ← mul_assoc, ← mul_pow,
            mul_one_div_cancel (by linarith), one_pow, one_mul]
      _ ≤ (1 / 2) ^ (2 + d) := by gcongr
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num

/-- **Without noise the problem is not hard,** on any lists with twice as many equations as unknowns. -/
theorem not_hard_at_rate_zero {H : ℕ → Triples} (κ : Law (GF n)) (grow : Tendsto (fun m => (H m).M) atTop atTop)
    (few : ∀ m, 2 * card (H m).Unknown ≤ (H m).M) : ¬Hard H κ 0 := fun hard => by
  classical
  obtain ⟨c, circuits⟩ := exists_solvable_circuits (n := n) H fun m => by linarith [few m]
  obtain ⟨m, hard, long⟩ := ((hard (2 * c)).and (grow.eventually_ge_atTop 4)).exists
  have test := (solvable_separates κ (by linarith [few m])).hasTest (circuits m)
  refine (test.mono ?_ le_rfl).not_looksRandom (by norm_num) hard
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) c

end LinearLength
