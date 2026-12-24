import BlackBoxHypothesis.Answers
import BlackBoxHypothesis.Circuits
import Shared.Complexity.Circuit.CookLevin
import Shared.Complexity.Classes.Randomized
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-!
# Satisfiability has no efficient black-box algorithm

This is the observation of Barak et al. Polynomially many queries do not tell the zero function from a function that is 1
at a single random point. So the hypothesis can hold only if satisfiability is hard.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography

variable {X Y : Type} {n : ℕ}

/-- The zero function on `n` bits. -/
def zeroFunction (n : ℕ) : BoolFun := ⟨n, fun _ => 0⟩

/-- The function that is 1 at `z` only. -/
def pointFunction (z : Str n) : BoolFun := ⟨n, fun x => if x = z then 1 else 0⟩

theorem hasSize_zeroFunction (n : ℕ) : (zeroFunction n).HasSize (2 * n + 1) :=
  BoolFun.hasSize_iff.2 ⟨0, (IsProj.const (0 : F2)).hasCirc, show n + 0 + 1 ≤ _ by omega⟩

theorem hasSize_pointFunction (z : Str n) : (pointFunction z).HasSize (2 * n + 1) :=
  BoolFun.hasSize_iff.2 ⟨n, (hasCirc_eq_const z).mono (by simp [len_fun]), show n + n + 1 ≤ _ by omega⟩

theorem isSemantic_circuitSAT : IsSemantic CircuitSAT := isSemantic_circuitsWith {h | ∃ x, h.eval x = 1}

/-- An algorithm notices the point `z` only if it asks about `z` when its oracle is the zero function. -/
theorem pr_notices_point_le (S : OracleAlgorithm X (List F2) F2 Y) (x : X) (n : ℕ) :
    ((unif (Str n)).pr fun z => S.run (pointFunction z).onString x ≠ S.run (zeroFunction n).onString x) ≤
      S.rounds x / 2 ^ n := by
  let asked (k : ℕ) : Str n := fun i => (S.query x (S.answers (zeroFunction n).onString x k)).getD i 0
  have same (z : Str n) (t : ℕ) (missed : ∀ k < t, z ≠ asked k) :
      S.answers (pointFunction z).onString x t = S.answers (zeroFunction n).onString x t :=
    answers_congr S x t fun k lt => ite_eq_right (missed k lt).symm
  calc _ ≤ (unif (Str n)).pr fun z => ∃ k ∈ Finset.range (S.rounds x), z = asked k := Law.pr_mono _ fun z differs => by
        by_contra! missed
        exact differs (congrArg (S.output x) (same z _ fun k lt => missed k (Finset.mem_range.2 lt)))
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun k _ => (pr_unif_eq (asked k)).le
    _ = _ := by simp [div_eq_mul_inv]

/-- For some `n`, an efficient algorithm can ask about at most a third of the inputs of a circuit of size `2 n + 1`. -/
theorem exists_few_rounds {S : OracleAlgorithm (ℕ × ℕ × List Bool) (List F2) F2 Bool} (fast : S.IsPolyTime) (c : ℕ) :
    ∃ n, ∀ coins : Fin (poly c (2 * n + 1)) → Bool, (S.rounds (n, 2 * n + 1, List.ofFn coins) : ℝ) / 2 ^ n ≤ 1 / 3 := by
  have rounds : PTime (ext enc fun n => Fin (poly c (2 * n + 1)) → Bool) fun p =>
    S.rounds (p.1, 2 * p.1 + 1, List.ofFn p.2) := fast.rounds.call (by ptime)
  obtain ⟨b, hb, le⟩ := rounds.pbound.exists_forall_le (by ptime)
  have polynomial := polyBounded_of_pbound hb
  have small : ∀ᶠ n in Filter.atTop, (b n : ℝ) / 2 ^ n ≤ 1 / 3 := by growth
  exact small.exists.imp fun n small coins => le_trans (by gcongr; exact le ⟨n, coins⟩) small

theorem not_hasBlackBoxAlgorithm_circuitSAT : ¬HasBlackBoxAlgorithm CircuitSAT := by
  rintro ⟨S, c, fast, right⟩
  obtain ⟨n, few⟩ := exists_few_rounds fast c
  let coins := unif (Fin (poly c (2 * n + 1)) → Bool)
  let verdict (h : BoolFun) (r : Fin (poly c (2 * n + 1)) → Bool) := S.run h.onString (h.inputs, 2 * n + 1, List.ofFn r)
  let Correct (h : BoolFun) (r) := verdict h r = true ↔ ∃ x, h.eval x = 1
  let Notices (z : Str n) (r) := verdict (pointFunction z) r ≠ verdict (zeroFunction n) r
  have correct (h : BoolFun) (small : h.HasSize (2 * n + 1)) : 2 / 3 < coins.pr (Correct h) := by
    obtain ⟨C, rfl, size⟩ := BoolCircuit.exists_of_hasSize small
    have := right C
    rwa [size, coinProb_eq_pr] at this
  -- Being right on both functions, the algorithm notices each point with probability greater than a third.
  have often (z : Str n) : 1 / 3 < coins.pr (Notices z) := by
    refine lt_of_lt_of_le ?_
      ((coins.le_pr_and (Correct (pointFunction z)) (Correct (zeroFunction n))).trans (coins.pr_mono ?_))
    · linarith [correct _ (hasSize_pointFunction z), correct _ (hasSize_zeroFunction n)]
    · rintro r ⟨yes, no⟩ same
      obtain ⟨-, wrong⟩ : ∃ _ : Str n, (0 : F2) = 1 := no.1 (same ▸ yes.2 ⟨z, ite_eq_left rfl⟩)
      exact zero_ne_one wrong
  -- But whatever its coins are, it notices at most a third of the points.
  have rarely : ((unif (Str n)).ex fun z => coins.pr (Notices z)) ≤ 1 / 3 :=
    (Law.ex_comm (unif (Str n)) coins _).trans_le (coins.ex_le_const fun r => (pr_notices_point_le S _ n).trans (few r))
  obtain ⟨z, le⟩ := (unif (Str n)).exists_le_ex fun z => coins.pr (Notices z)
  exact (often z).not_ge (le.trans rarely)

/-- If satisfiability is in `BPP`, then it is itself a counterexample. -/
theorem Hypothesis.not_NP_subset_BPP (h : Hypothesis) : ¬NP ⊆ BPP := fun easy =>
  not_hasBlackBoxAlgorithm_circuitSAT (h _ isSemantic_circuitSAT (easy circuitSAT_mem_NP))

theorem Hypothesis.P_ne_NP (h : Hypothesis) : P ≠ NP := fun eq => h.not_NP_subset_BPP (eq ▸ P_subset_BPP)

end BlackBoxHypothesis
