import SmallMemory.Definitions.Eavesdroppers
import Shared.Quantum.Algorithms.QueryChannels
import Shared.Quantum.Queries.Search

/-!
# An eavesdropper is a quantum query algorithm

Once her view and her coins are fixed, Eve is an algorithm in the usual query model, which has no bound on memory. So the hybrid
argument of Bennett, Bernstein, Brassard and Vazirani applies to her.
-/

noncomputable section
namespace SmallMemory.Eavesdropper
open Matrix Shared.Quantum
variable {X Y View Out Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  (E : Eavesdropper X Y View Out) (view : View)

/-- Every eavesdropper is an ordinary quantum query algorithm, with the same queries and the same output distribution. -/
theorem exists_queryAlgorithm (c : E.Coins) : ∃ A : QueryAlgorithm (X × Y) Out, A.queries ≤ E.queries ∧
    ∀ H out, A.prob (standardOracle H) (· = out) = expectation (proj fun r => E.output r = out) (E.state H view c E.queries) := by
  have : Nonempty ((X × Y) × E.Work) := ⟨E.start⟩
  have : Nonempty (X × Y) := ⟨E.start.1⟩
  have runs (q : ℕ) : ∃ Φ, HasQueryChannel (standardOracle : (X → Y) → _) Φ q ∧
      ∀ H, Φ H (ketbra (ket E.start) (ket E.start)) = E.state H view c q := by
    induction q with
    | zero => exact ⟨_, .const (E.isChannel view c 0), fun _ => rfl⟩
    | succ q ih =>
      obtain ⟨Φ, before, eq⟩ := ih
      have query := ((QueryImplements.oracle (standardOracle : (X → Y) → _)).kronecker_one E.Work).hasQueryChannel
      exact ⟨_, (before.trans query).trans (.const (E.isChannel view c (q + 1))), fun H => by simp only [eq, state]⟩
  obtain ⟨Φ, run, eq⟩ := runs E.queries
  obtain ⟨A, queries, prob⟩ := run.exists_algorithm (isState_ket E.start).isDensity
  exact ⟨{ A with output := E.output ∘ A.output }, queries, fun H out => eq H ▸ prob H fun r => E.output r = out⟩

theorem prob_mem_unitInterval (H : X → Y) (out : Out) : E.prob H view out ∈ Set.Icc 0 1 := by
  choose A _ prob using E.exists_queryAlgorithm view
  simp only [Eavesdropper.prob, ← prob]
  exact ⟨Law.const_le_ex _ fun c => (A c).prob_nonneg _ _,
    Law.ex_le_const _ fun c => (A c).prob_le_one (isUnitary_standardOracle H) _⟩

/-- **The hybrid argument.** Eve hardly notices that the hash has been changed on a random set that contains no input often. -/
theorem abs_ex_prob_sub_le_of_hidden (μ : Law Ω) {H : X → Y} {G : Ω → X → Y} {hidden : Ω → X → Prop} {ε : ℝ}
    (agree : ∀ ω x, ¬hidden ω x → H x = G ω x) (rare : ∀ x, μ.pr (hidden · x) ≤ ε) (out : Out) :
    |(μ.ex fun ω => E.prob (G ω) view out) - E.prob H view out| ≤ 2 * E.queries * √ε := by
  simp only [prob]
  rw [Law.ex_comm]
  refine Law.abs_ex_sub_le_const _ fun c => ?_
  obtain ⟨A, queries, prob⟩ := E.exists_queryAlgorithm view c
  have := A.abs_ex_prob_sub_le_of_hidden μ (isUnitary_standardOracle H) (fun ω => isUnitary_standardOracle (G ω))
    (fun ω => agreeOff_standardOracle (agree ω)) (fun q => rare q.1) fun _ => (· = out)
  simp only [prob, Law.ex_const] at this
  rw [abs_sub_comm]
  exact this.trans (by gcongr)

end SmallMemory.Eavesdropper
