import TriangleKeys.Reduction.Decoding
import TriangleKeys.Reduction.Simulation
import Shared.LinearAlgebra.Numerical

/-!
# The algorithm of Theorem 8.9, and why it is right

It isolates one solution, asks Eve for parities of the solution's index, decodes them into a few candidates, and tests these.
-/

noncomputable section
namespace TriangleKeys.Layout
open Decoding

variable {P : Pattern} (Λ : Layout P) (eve : Transcript (∀ f, Λ.Table f) Λ.indexBits → Law F2) (D : ℕ)

/-- Steps 1 and 2: `O(D ^ 2)` candidates for each tuple of blocks. -/
def candidates (e : Λ.Input F2) : Law ((∀ p, Λ.Block p) → Fin (buckets D) → Str Λ.indexBits) := do
  let results ← ((unif (Str Λ.indexBits)).bind fun r => (Λ.pass eve e r).map fun guesses => (r, guesses)).iid
    (Fin (passes Λ.indexBits D))
  let bucket ← (unif (Fin (buckets D))).iid (Str Λ.indexBits)
  return fun b => candidate (High D fun t => ((results t).1, (results t).2 b)) bucket

/-- Step 3: accept if some candidate is the index of an odd number of solutions. -/
def search (e : Λ.Input F2) : Law Prop := (Λ.candidates eve D e).map fun i => ∃ b j, Λ.parity e b (i b j) = 1

/-- The whole algorithm searches after each of `Õ(1)` attempts at isolation. -/
def algorithm (e : Λ.Input F2) : Law Prop :=
  (((Λ.isolate e).bind (Λ.search eve D)).iid (Fin (4 * Λ.isolationLoss))).map fun accepted => ∃ t, accepted t

/-- The hypotheses of Theorem 8.9 at one size, for `ε = 1 / D`. The first two say that the size is large. -/
structure Breaks : Prop where
  large : 4 ≤ Λ.indexBits
  slack_le : slack Λ.indexBits ≤ 1 / 2 ^ Λ.indexBits
  pos : 0 < D
  noticeable : (4 * listLength Λ.indexBits / 2 ^ Λ.indexBits : ℝ) ≤ 1 / D
  advantage : 1 / D ≤ |Λ.protocol.advantage eve|

variable {Λ eve D} {e : Λ.Input F2} {b : ∀ p, Λ.Block p} {x : ∀ p, Λ.Position p}

/-- An input without a solution is never accepted. -/
theorem search_rejects (none : ¬Λ.HasSolution e) : Λ.search eve D e = .pure False := by
  replace none (v) : ¬Λ.IsSolution e v := not_exists.1 none v
  simp [search, parity, none]

/-- By Step 1, the guesses for the blocks of the solution are correlated with its index. -/
theorem Breaks.correlated (h : Λ.Breaks eve D) (only : Λ.OnlySolution e b x) :
    1 / D ≤ |correlation (fun r => (Λ.pass eve e r).map (· b)) (Λ.index x)| := by
  obtain ⟨above, below⟩ := abs_le.1 (only.pass_guesses h.large eve)
  have negligible : slack Λ.indexBits ≤ listLength Λ.indexBits / 2 ^ Λ.indexBits :=
    h.slack_le.trans (by gcongr; exact_mod_cast NeZero.one_le)
  have noticeable := mul_div_assoc (4 : ℝ) _ _ ▸ h.noticeable
  simp only [correlation_eq, Law.pr_map]
  exact le_abs.2 ((le_abs.1 h.advantage).imp (fun _ => by linarith) fun _ => by linarith)

/-- An input with exactly one solution is accepted with probability at least 1/2. Only the instances of the solution's
blocks enter the argument, so it does not matter that all tuples of blocks share their masks. -/
theorem Breaks.search_accepts (h : Λ.Breaks eve D) (one : ∃! v, Λ.IsSolution e v) :
    1 / 2 ≤ (Λ.search eve D e).pr fun accepted => accepted := by
  obtain ⟨b, x, only⟩ : ∃ b x, Λ.OnlySolution e b x :=
    let ⟨v, solution, unique⟩ := one
    ⟨(v · |>.1), (v · |>.2), fun w => ⟨fun other => congrFun (unique w other), fun same => (funext same : w = v) ▸ solution⟩⟩
  have found := half_le_pr_candidate _ h.pos (h.correlated only)
  have samples : sample (fun r => (Λ.pass eve e r).map (· b)) =
      ((unif _).bind fun r => (Λ.pass eve e r).map fun guesses => (r, guesses)).map fun s => (s.1, s.2 b) := rfl
  rw [samples, Law.iid, Law.pi_map, Law.pr_prod, Law.ex_map] at found
  simp only [search, candidates, Law.bind_eq, Law.pure_eq, Law.bind_pure_comp, Law.pr_bind, Law.pr_map]
  refine found.trans (Law.ex_mono _ fun results => Law.pr_mono _ fun bucket ⟨j, index⟩ => ⟨b, j, ?_⟩)
  exact (only.parity_eq _).trans (ite_eq_left index.symm)

/-- The algorithm is right with probability at least 3/4. -/
theorem Breaks.algorithm_right (h : Λ.Breaks eve D) (e : Λ.Input F2) :
    3 / 4 ≤ (Λ.algorithm eve D e).pr (· = Λ.HasSolution e) := by
  classical
  by_cases solvable : Λ.HasSolution e
  · have pos : (0 : ℝ) < Λ.isolationLoss := Nat.cast_pos.2 (Finset.prod_pos fun _ _ => by omega)
    have once : 1 / Λ.isolationLoss / 2 ≤ ((Λ.isolate e).bind (Λ.search eve D)).pr fun accepted => accepted := by
      refine (div_le_div_of_nonneg_right (Λ.isolation solvable) zero_le_two).trans ?_
      rw [Law.pr_bind, Law.pr_eq, ← Law.ex_div_const]
      refine Law.ex_mono _ fun e => ?_
      split_ifs with one
      exacts [h.search_accepts one, (zero_div _).trans_le (Law.pr_nonneg ..)]
    have never : ((Λ.algorithm eve D e).pr fun accepted => ¬accepted) ≤ 1 / 4 := by
      simp only [algorithm, Law.pr_map, not_exists]
      rw [Law.pr_iid_forall _ fun accepted => ¬accepted, Law.pr_not _ fun accepted => accepted]
      calc _ ≤ _ := Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) _
        _ ≤ Real.exp (-2) := by
          rw [div_div, div_le_iff₀ (by positivity)] at once
          rw [Real.exp_le_exp, Fintype.card_fin]
          push_cast
          linarith
        _ ≤ 1 / 4 := by numerical
    rw [Law.pr_not _ fun accepted => accepted] at never
    simp only [solvable, eq_iff_iff, iff_true]
    linarith
  · have rejects (kept) : Λ.search eve D (Λ.delete e kept) = .pure False :=
      search_rejects fun ⟨v, solution⟩ => solvable ⟨v, ((Λ.isSolution_delete ..).1 solution).1⟩
    norm_num [algorithm, isolate, rejects, solvable, Law.pr_pure]

end TriangleKeys.Layout
