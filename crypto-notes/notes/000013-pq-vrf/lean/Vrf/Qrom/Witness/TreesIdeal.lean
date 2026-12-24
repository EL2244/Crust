import Vrf.Qrom.Witness.TreePins
/-! # The ideal game with proofs at the table of three bytes -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees.Witness
open Classical Vrf.Core Function Fintype
open Common hiding right
/-- Ideal at the table of Bound. The simulator answers from `nv + 5` calls, its game on each player is the real game of the values on the reduction,
and so it is within `2^-13` of real proofs at work `2^100`. -/
def IdealAt : Prop := ∀ tree formed e (U : Type) [Fintype U] (owner : _ → U), Form (form tree formed) →
  let Γ := whole (form tree formed) e owner; let N := simulator pair Γ threeSim; let E := beside .closed (.random Γ.ν)
  let η (_ : first) := unif Byte; let ideal A := E.Pr ((N.game η).run A ())
  N.Still η (Vole.nv shape rel + 5) ∧ ∀ A, ideal A = three.real .closed ((nearby pair Γ).run A) ∧
    ∀ j q d h : ℕ, (∀ k, Counted open' onHash j q d h (A k)) → work (j * q) d h ≤ 2 ^ 100 → |(proved pair Γ).real E A - ideal A| < 1 / 2 ^ 13
theorem idealAt : IdealAt := fun tree formed e U _ owner f => by
  obtain ⟨-, fair, -, st, dl, -⟩ := bound
  obtain ⟨s, g⟩ := trees.2.1 _ U _ three _ e owner pair 1 threeSim _ 1 f fair st
  refine ⟨cast (congrArg _ (by show 3 * 1 + (Vole.nv shape rel + 2) = _; omega)) s, fun A => ?_⟩
  have u := (g .closed A (Quantum.Lifting.tabled_fixed _ _)).trans (sub_eq_zero.1 (abs_eq_zero.1 (dl _))).symm
  exact ⟨u, fun j q d h c w => (congrArg (|_ - ·|) u).trans_lt ((plain tree formed e U owner j q d h f).1 A c w)⟩
end Vrf.Qrom.Normal.Trees.Witness
