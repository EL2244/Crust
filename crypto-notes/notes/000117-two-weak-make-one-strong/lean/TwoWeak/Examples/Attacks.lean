import TwoWeak.Definitions.Statistical
import Shared.Quantum.Algorithms.Classical

/-! # From an attack to a distinguisher

An attack is described by the distribution of its output, and is put together with the rules of `HasQueryAlgorithm`. -/

noncomputable section
namespace TwoWeak.Examples
open Matrix Shared.Quantum
variable {G X α : Type} [Finite G] [Nonempty G] [Fintype X] [DecidableEq X] {O : G → Op X} {Q : ℕ} {ε : ℝ} {μ : Law G}

theorem card_block (n : ℕ) : (Fintype.card (Block n) : ℝ) = 2 ^ n := by simp

/-- Suppose that the output of an attack always lies in `E` if the oracle is drawn from `μ`, and does so with probability at most
`ε` if the oracle is uniform. Then the advantage is at least `1 - ε`. -/
theorem distinguishable_of_attack {output : G → Law α} (attack : HasQueryAlgorithm O output Q) (E : α → Prop)
    (real : ∀ g ∈ μ.support, (output g).pr E = 1) (ideal : ((unif G).ex fun g => (output g).pr E) ≤ ε) :
    Distinguishable O Q (1 - ε) μ := by
  classical
  obtain ⟨D, few, prob⟩ := attack.map fun a => decide (E a)
  have accepts (g : G) : D.acceptance (O g) = (output g).pr E := by simp [QueryAlgorithm.acceptance, prob]
  refine ⟨D, few, le_trans ?_ (le_abs_self _)⟩
  simp only [accepts, μ.ex_congr_support real, Law.ex_const]
  linarith

end TwoWeak.Examples
