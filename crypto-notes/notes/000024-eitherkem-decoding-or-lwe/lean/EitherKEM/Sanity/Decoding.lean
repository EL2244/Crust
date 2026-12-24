import EitherKEM.Statements.Sanity
import ShannonKEM.MainTheorems.Quantum
import ShannonKEM.Sanity
/-!
# Tests of the assumptions on decoding

ShannonKEM's tests hold for all dimensions. Here we check their conditions at our instances.
-/
noncomputable section
namespace EitherKEM.Sanity
open ShannonKEM.KEM
set_option exponentiation.threshold 600

theorem decoding_depends_on_cost : DecodingDependsOnCost := by
  have sizes : ∀ L ∈ levels, ∀ W ∈ L.assumed, ∀ p ∈ [L.decoding, W.codes.keyProblem, W.codes.slotProblem],
      0 < p.t ∧ p.t < p.n ∧ 2 * p.n ^ p.t ≤ 2 ^ p.r := by decide +kernel
  have baselines : ∀ L ∈ levels, ∀ W ∈ L.assumed, ∀ p ∈ [W.codes.keyProblem, W.codes.slotProblem],
      p.quantumBaseline ≤ 2 ^ 500 := by
    obtain ⟨a, b, c, d, e, f, g, h⟩ := quantum_baselines
    simp only [levels, level1, level3, level5, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [a.2, b.2, c.2, d.2, e.2, f.2, g.2, h.2]
  intro L listed W assumed
  have tests (p mem) := ShannonKEM.KEM.Sanity.hardness_depends_on_cost p (sizes L listed W assumed p mem).1
    (sizes L listed W assumed p mem).2.1
  refine ⟨fun D p mem M shallow few cheap => (tests p (.tail _ mem)).2.1 _ _ M shallow few ?_, fun p mem =>
    ⟨(tests p mem).1, (tests p mem).2.2
      ((Nat.mul_le_mul_left 2 (Nat.choose_le_pow ..)).trans (sizes L listed W assumed p mem).2.2)⟩⟩
  have below : (M.classicalCost : ℝ) < 1 := by linarith [baselines L listed W assumed p mem]
  exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast below) |>.le

end EitherKEM.Sanity
