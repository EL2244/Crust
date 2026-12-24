import QuantumOracleQueries.MainTheorem.Descriptions
import QuantumOracleQueries.MainTheorem.Parameters
import QuantumOracleQueries.Simulation

/-!
# Theorem 1.1

The main theorem is Theorem 6.1(b) followed by Corollary 6.2, with both errors at most half of `ε`.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity

/-- A classical computation may prepare the input of a quantum algorithm. -/
theorem InQuantumPolyTime.comp {α β Out : Type} [Coded α] [Coded β] [Coded Out] {n m : α → ℕ}
    {B : ∀ p, ClassicalQueryAlgorithm (BitString (n p)) (BitString (m p)) Out} (h : InQuantumPolyTime B) (f : β → α)
    (hf : PTime enc f) : InQuantumPolyTime fun b => B (f b) :=
  have withView : PolyTime fun p : Σ b, List (BitString (n (f b)) × BitString (m (f b))) =>
      (⟨f p.1, p.2⟩ : Σ a, List (BitString (n a) × BitString (m a))) :=
    PTime.polyTime (PTree.ext_map (e := enc) hf fun a => List (BitString (n a) × BitString (m a)))
  ⟨(h.sizes.ptime.pull f hf).polyTime, h.next.comp withView, h.output.comp withView⟩

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := by
  refine ⟨2 ^ 33 * 11 ^ 3 * 3 ^ 6, fun G => ?_⟩
  obtain ⟨B, efficient, simulatesAll⟩ := simulation_in_quantum_time G
  -- From `⌈1 / ε⌉` and the length of her input, Eve computes the parameters `E` and `k` of the simulation.
  let prepare (p : Description × List Bool × ℕ) := (p.1, p.2.1, 2 * p.2.2, tailExponent p.2.1.length (2 * p.2.2))
  refine ⟨_, efficient.comp prepare (by unfold prepare tailExponent; ptime), fun n m S T A ε hT few hε small => ?_⟩
  intro eve
  let E := 2 * ⌈1 / ε⌉₊
  have hE : 1 ≤ E := Nat.mul_pos two_pos (Nat.ceil_pos.2 (by positivity))
  have hE' : (1 : ℝ) ≤ E := Nat.one_le_cast.2 hE
  obtain ⟨queries, simulates⟩ := simulatesAll n m S T E A (1 / E) hT few hE (by positivity) ((div_le_one (by positivity)).2 hE')
  rw [tailExponent_eq] at queries simulates
  rw [show eve = B.given A (E, tailExponent S E) from
    funext fun a => congrArg (fun S => B.given A (E, tailExponent S E) a) List.length_ofFn]
  exact ⟨fun a => (Nat.cast_le.2 (queries a)).trans (queries_bound S T hε small),
    fun game => (simulation_matches_success n m S game _ _ _ _ (by positivity) simulates).trans (two_errors_le hε)⟩

end QuantumOracleQueries
