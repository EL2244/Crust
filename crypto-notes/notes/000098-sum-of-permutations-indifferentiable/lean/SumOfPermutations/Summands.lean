import SumOfPermutations.Statements
import SumOfPermutations.Constructions
import SumOfPermutations.Programming.Constructions
import SumOfPermutations.Programming.Transfer
import SumOfPermutations.Summands.Many
import SumOfPermutations.Summands.Program

/-!
# More summands (Corollary 13.1(a))

The simulator for two permutations meets the bound with 39 in place of 40, and the difference pays for the lazy samplers.
-/

namespace SumOfPermutations
open Real (logb)

open Family (G) in
theorem exists_program_sumOfMany (j : ℕ) : ∃ S : SimulatorProgram element element (.choice (Fin (2 + j)) ⊗ bit ⊗ element) element,
    ∀ (G : Type) [AddGroup G] [Fintype G], S.Implements G Unit (Procedure.more (Translation.sumOfTwo G).simulator j) := by
  let P (j : ℕ) (i : FiniteGroup) := Procedure.more (G := G i) (Translation.sumOfTwo (G i)).simulator j
  have parts : ∃ _ : Data fun i : FiniteGroup => WithSamplers (Sim.Memory (bipartite (G i)) Unit) (G i) j,
      (Elementary fun i (_ : Unit) => (P j i).start) ∧
        Programmable fun i (r : _ × Fin (2 + j) × Bool × G i) => (P j i).answer r.1 r.2 := by
    induction j with
    | zero => exact ⟨_, Translation.elementary_start fun i : FiniteGroup => Translation.sumOfTwo (G i),
        (Translation.isElementary_sumOfTwo FiniteGroup).answer⟩
    | succ j ih =>
      obtain ⟨_, start, answer⟩ := ih
      exact ⟨_, start.pair (Elementary.sampler (k := fun _ _ _ _ => none) (.newByElement .none) (.newByElement .none)
        (Elementary.log.add_const j)), Procedure.programmable_oneMore (by omega) answer _⟩
  obtain ⟨_, start, answer⟩ := parts
  obtain ⟨S, h⟩ := Procedure.exists_program (P j) start answer
  exact ⟨S, fun G _ _ => h ⟨G⟩⟩

/-- **Corollary 13.1(a).** -/
theorem more_summands : MoreSummands := by
  intro ℓ two
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le two
  obtain ⟨S, implements⟩ := exists_program_sumOfMany j
  refine ⟨S, S.size * (18 + j * (j + 9) / 2 + 1), fun G _ _ large => ?_⟩
  have n_ge := le_logb_card large
  have one : 1 ≤ logb 2 (Fintype.card G) := by linarith
  have pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have fast := (Translation.sumOfTwo G).isFast (Real.natLog_two_le_logb (Fintype.card G))
  refine ⟨(implements G).isFast (Procedure.IsFast.more one (by norm_num) fast j) one (by positivity) le_rfl,
    fun q μ q_pos q_le μ_ge μ_le => (implements G).simulates fun D hD => ?_⟩
  have n_le : logb 2 (Fintype.card G) ≤ Fintype.card G / 2 ^ 26 :=
    bipartite_n.ge.trans (Graph.n_le (n_ge.trans bipartite_n.ge))
  have forTwo := sumOfTwo_simulates G large q_pos q_le μ_ge μ_le
  rw [show sumOfTwo G = sumOfMany G 2 by simp [sumOfMany, sumOfTwo]] at forTwo
  refine (Procedure.Simulates.more (G := G) one (by norm_num) forTwo fast (by linarith) j D hD).trans ?_
  have slack : 1 ≤ (μ : ℝ) ^ (3 / 2 : ℝ) * √q :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast one_le_two.trans μ_ge) (by norm_num))
      (Real.one_le_sqrt.2 (by exact_mod_cast q_pos))
  exact (add_le_add le_rfl (div_le_div_of_nonneg_right slack pos.le)).trans_eq (by rw [bound, bound]; ring)

end SumOfPermutations
