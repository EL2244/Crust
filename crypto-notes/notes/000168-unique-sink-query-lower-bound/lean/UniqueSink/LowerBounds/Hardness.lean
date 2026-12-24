import UniqueSink.Statements
import UniqueSink.LowerBounds.Hybrid

/-!
# Hard distributions

`Resists μ T δ` collects what Proposition 6.2 says about the four models of algorithms. It follows from predictability
(`HoldsOut.resists`), and it implies each kind of lower bound in `Statements.lean`.
-/

noncomputable section
namespace UniqueSink
open Cryptography Finset Shared.Quantum

variable {n : ℕ} {p : Problem n}

/-- On `μ`, an algorithm with `Q` queries in fewer than `T` rounds succeeds with probability at most `(Q + 1) δ`, or
`(2 Q + 1)² δ` if it is quantum. A decision tree may overrun its budget, but then it counts as having failed. -/
structure Resists (μ : Law p.Input) (T : ℕ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  tree (tree : QueryAlg (Vertex n) p.Answer (Vertex n)) (Q : ℕ) : Q < T →
    μ.pr (fun x => p.IsSolution x (tree.run (p.answer x)) ∧ (tree.asked (p.answer x)).length ≤ Q) ≤ (Q + 1) * δ
  treeInRounds (tree : QueryAlg (List (Vertex n)) (List p.Answer) (Vertex n)) (Q : ℕ) :
    μ.pr (fun x => p.IsSolution x (tree.run (List.map (p.answer x))) ∧
      (tree.asked (List.map (p.answer x))).flatten.length ≤ Q ∧ (tree.asked (List.map (p.answer x))).length < T) ≤ (Q + 1) * δ
  quantum (A : Quantum p) : A.queries < T → A.success μ ≤ (2 * A.queries + 1) ^ 2 * δ
  quantumInRounds (A : QuantumInRounds p) : A.rounds < T → A.success μ ≤ (2 * A.queries + 1) ^ 2 * δ

/-- **Proposition 6.2.** -/
theorem HoldsOut.resists {C V : Type} [Finite C] [Finite V] [Nonempty V] {time : C → ℕ} {input : (C → V) → p.Input} {T : ℕ}
    {δ : ℝ} (holds : HoldsOut time (fun I => p.answer (input I)) (fun I => p.IsSolution (input I)) T δ) (nonneg : 0 ≤ δ) :
    Resists (law input) T δ where
  nonneg := nonneg
  tree tree _ inTime := holds.classical nonneg tree inTime
  treeInRounds := holds.classical_rounds nonneg
  quantum A inTime := by
    refine le_of_le_of_eq (holds.quantum nonneg (fun _ => standardOracle) (fun _ r => {r.1}) (fun _ => 1)
      (fun _ => isUnitary_standardOracle) (by simp) (fun _ O O' => ?_) A.step_isUnitary A.start_isState A.output inTime) (by simp)
    exact (agreeOff_standardOracle (B := fun x => O x ≠ O' x) fun _ => not_not.1).mono (by simp)
  quantumInRounds A inTime := by
    refine holds.quantum nonneg (fun t O => tensorPi fun j => if j ∈ A.active t then standardOracle O else 1)
      (fun t r => (A.active t).image fun j => (r j).1) (fun t => #(A.active t)) (fun t O => isIsometry_tensorPi fun j => ?_)
      (fun _ _ => card_image_le) (fun t O O' r same r' => ?_)
      A.step_isUnitary A.start_isState A.output inTime
    · split
      exacts [isUnitary_standardOracle O, isUnitary_one]
    · rw [tensorPi_apply, tensorPi_apply]
      refine prod_congr rfl fun j _ => ?_
      split_ifs with active
      · exact agreeOff_standardOracle (B := fun x => O x ≠ O' x) (fun _ => not_not.1) (r j)
          (fun differ => same ⟨_, mem_image_of_mem _ active, differ⟩) (r' j)
      · rfl

/-- Fixing the random choices of an algorithm. -/
theorem ex_pr_le {α β : Type} {μ : Law α} {A : Law β} {E : α → β → Prop} {ε : ℝ} (each : ∀ b ∈ A.support, μ.pr (E · b) ≤ ε) :
    (μ.ex fun a => A.pr (E a)) ≤ ε :=
  (Law.ex_comm ..).trans_le (A.ex_le_const_support each)

/-- An algorithm that always wins, but at most half of the time at a cost of `Q` or less, has an expected cost of at
least `(Q + 1) / 2`. -/
theorem le_ex_cost {α β : Type} {μ : Law α} {A : Law β} {Wins : α → β → Prop} (cost : α → β → ℕ) {Q : ℕ}
    (always : (μ.ex fun a => A.pr (Wins a)) = 1) (slow : ∀ b ∈ A.support, μ.pr (fun a => Wins a b ∧ cost a b ≤ Q) ≤ 1 / 2) :
    (Q + 1) / 2 ≤ μ.ex fun a => A.ex fun b => cost a b := by
  have pos : (0 : ℝ) < Q + 1 := by positivity
  have markov (a) : A.pr (Wins a) ≤ A.pr (fun b => Wins a b ∧ cost a b ≤ Q) + (A.ex fun b => cost a b) / (Q + 1) :=
    (A.pr_le_add fun b wins => (le_or_gt (cost a b) Q).imp (And.intro wins) fun long => by exact_mod_cast long).trans
      (add_le_add le_rfl (A.pr_ge_le (φ := fun b => cost a b) (fun _ => Nat.cast_nonneg _) pos))
  have := μ.ex_mono markov
  rw [always, Law.ex_add, Law.ex_div_const] at this
  have half : 1 / 2 ≤ (μ.ex fun a => A.ex fun b => cost a b) / (Q + 1) := by
    linarith [ex_pr_le (E := fun a b => Wins a b ∧ cost a b ≤ Q) slow]
  linarith [(le_div_iff₀ pos).1 half]

namespace Resists
variable {μ : Law p.Input} {T Q q : ℕ} {δ B ε : ℝ} (hard : Resists μ T δ)
include hard

theorem randomizedInRounds {A : RandomizedInRounds p} {R : ℕ} (budget : A.AtMost Q R) (inTime : R < T) :
    A.success μ ≤ (Q + 1) * δ :=
  ex_pr_le fun tree possible => le_trans (μ.pr_mono fun x wins =>
    ⟨wins, (budget x tree possible).1, (budget x tree possible).2.trans_lt inTime⟩) (hard.treeInRounds tree Q)

private theorem quantum_le (small : (2 * Q + 1) ^ 2 * δ ≤ ε) (le : q ≤ Q) : (2 * q + 1) ^ 2 * δ ≤ ε := by
  have := hard.nonneg
  exact le_trans (by gcongr) small

private theorem classical_le (small : (2 * Q + 1) ^ 2 * δ ≤ ε) (le : q ≤ Q) : (q + 1) * δ ≤ ε :=
  le_trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (q : ℝ), q.cast_nonneg (α := ℝ)]) hard.nonneg)
    (hard.quantum_le small le)

theorem needsRounds (small : (2 * Q + 1) ^ 2 * δ ≤ 1 / n) (long : B ≤ T) : NeedsRounds μ Q B where
  randomized _ _ budget wins := long.trans <| Nat.cast_le.2 <| not_lt.1 fun inTime =>
    wins.not_ge ((hard.randomizedInRounds budget inTime).trans (hard.classical_le small le_rfl))
  quantum A budget wins := long.trans <| Nat.cast_le.2 <| not_lt.1 fun inTime =>
    wins.not_ge ((hard.quantumInRounds A inTime).trans (hard.quantum_le small budget))

theorem needsQueries (small : (2 * T + 1) ^ 2 * δ ≤ 1 / n) (long : B ≤ T) : NeedsQueries μ B where
  randomized _ Q budget wins := long.trans <| Nat.cast_le.2 <| not_lt.1 fun inTime =>
    wins.not_ge <| ex_pr_le fun tree possible => le_trans (μ.pr_mono fun x wins => ⟨wins, budget x tree possible⟩)
      ((hard.tree tree Q inTime).trans (hard.classical_le small inTime.le))
  quantum A wins := long.trans <| Nat.cast_le.2 <| not_lt.1 fun inTime =>
    wins.not_ge ((hard.quantum A inTime).trans (hard.quantum_le small inTime.le))

theorem le_expectedQueries (small : (2 * T + 1) ^ 2 * δ ≤ 1 / 2) (pos : 0 < T) {A : Randomized p} (always : A.success μ = 1) :
    T / 2 ≤ A.expectedQueries μ := by
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 pos
  rw [Nat.cast_succ]
  exact le_ex_cost _ always fun tree _ => (hard.tree tree Q Q.lt_succ_self).trans (hard.classical_le small Q.le_succ)

/-- An algorithm that always succeeds, with at most `w` queries in each round, takes many rounds on average. -/
theorem le_expected_rounds (small : (2 * T + 1) ^ 2 * δ ≤ 1 / 2) {A : RandomizedInRounds p} (always : A.success μ = 1) {w R : ℕ}
    (narrow : ∀ x, ∀ tree ∈ A.support, ∀ round ∈ tree.asked (List.map (p.answer x)), round.length ≤ w) (inTime : R < T)
    (budget : R * w ≤ T) : (R + 1) / 2 ≤ μ.ex fun x => A.ex fun tree => (tree.asked (List.map (p.answer x))).length := by
  have total (rounds : List (List (Vertex n))) (narrow : ∀ round ∈ rounds, round.length ≤ w) :
      rounds.flatten.length ≤ rounds.length * w := by
    simpa using List.sum_le_length_nsmul _ w (List.forall_mem_map.2 narrow)
  exact le_ex_cost _ always fun tree possible => le_trans
    (μ.pr_mono fun x ⟨wins, fast⟩ =>
      ⟨wins, (total _ (narrow x tree possible)).trans (Nat.mul_le_mul_right w fast), fast.trans_lt inTime⟩)
    ((hard.treeInRounds tree (R * w)).trans (hard.classical_le small budget))

end Resists
end UniqueSink
