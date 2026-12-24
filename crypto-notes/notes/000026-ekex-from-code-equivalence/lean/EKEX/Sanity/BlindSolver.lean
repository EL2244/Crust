import EKEX.Statements
import EKEX.Geometry.Typical
import EKEX.Sessions.Existence
import EKEX.Cost.Sizes
import Shared.Quantum.Circuits.Oracles
import Shared.Quantum.Circuits.Phases

/-! # The assumption is not false for a silly reason

An instance almost always has just one solution, so a solver that does not look at it fails. -/

noncomputable section
namespace EKEX
open Complexity Function Shared.Quantum

/-- A fixed state seldom gives the outcome that a uniform `π` asks for, if no outcome suits two of them. -/
theorem ex_outcomeProb_le {Z Ω : Type} {_ : Fintype Z} [Fintype Ω] [Nonempty Ω] {ψ : Ket Z} (state : IsState ψ) (E : Ω → Z → Prop)
    (one : ∀ z π π', E π z → E π' z → π = π') : ((unif Ω).ex fun π => outcomeProb ψ (E π)) ≤ 1 / Fintype.card Ω := by
  classical
  rw [ex_unif]
  refine div_le_div_of_nonneg_right (le_trans ?_ state.normSq_eq.le) (Nat.cast_nonneg _)
  simp only [outcomeProb_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases suits : ∃ π, E π z
  · obtain ⟨π, h⟩ := suits
    rw [Fintype.sum_eq_single π fun π' ne => ite_eq_right fun h' => ne (one z _ _ h' h), ite_eq_left h]
  · rw [Finset.sum_eq_zero fun π _ => ite_eq_right fun h => suits ⟨π, h⟩]
    positivity

open Classical in
/-- The solver's output does not depend on its input. -/
def Solver.Blind {G : EKEX.GateSet} {p N : ℕ} [Modulus p] (A : Solver G p N) : Prop :=
  letI := Fintype.ofFinite (Idx (Code p (Fin N) × Code p (Fin N)))
  ∀ (H : (LongInput → Bool) → Block) x y E, A.prob (fun _ => xorOracle H) x E = A.prob (fun _ => xorOracle H) y E

theorem Solver.Blind.success_lt {G : EKEX.GateSet} {p N k : ℕ} [Modulus p] {A : Solver G p N} (blind : A.Blind)
    (size : 2 * k ≤ N ∧ 1000 ≤ N ∧ N ≤ 2 ^ 14 ∧ 305 ≤ k) : A.success k < 1 / 2 := by
  classical
  rw [← Fintype.card_fin N] at size
  have rigid := Geometry.pr_automorphism (p := p) size.1 size.2.1 size.2.2.1 size.2.2.2
  have many : (1000 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Fintype.card_perm]
    exact_mod_cast size.2.1.trans (Nat.self_le_factorial _)
  refine lt_of_le_of_lt (b := 1 / 1000 + Geometry.negligible) (Law.ex_le_const _ fun H => ?_) (by norm_num [Geometry.negligible])
  have state := (QOracleCircuit.isUnitary_op (O := fun _ => xorOracle H) (fun _ h => (G.small h).2) (fun _ => isUnitary_xorOracle H)
    A.circuit).isState_mulVec ((isState_ket fun _ => false).sideBySide isState_zeros)
  simp only [fun x => blind H (wiresOf x) fun _ => false]
  refine (Law.ex_le_add_pr _ (by norm_num) (fun _ => Law.ex_le_const _ fun _ => state.outcomeProb_le_one _)
    fun X none => ?_).trans (add_le_add le_rfl rigid)
  refine (ex_outcomeProb_le state _ ?_).trans (one_div_le_one_div_of_le (by norm_num) many)
  rintro z π π' ⟨σ, wrote, solves⟩ ⟨σ', wrote', solves'⟩
  have same : X.restrict π = X.restrict π' := by rw [← solves, ← solves', wiresOf_injective (wrote.symm.trans wrote')]
  refine mul_inv_eq_one.1 (by_contra fun ne => none ⟨_, ne, ?_⟩)
  refine Eq.trans ?_ (Geometry.restrict_restrict_symm π' X)
  rw [← same]
  exact Submodule.map_comp (LinearMap.funLeft (ZMod p) (ZMod p) π) (LinearMap.funLeft (ZMod p) (ZMod p) π'.symm) X

theorem blind_solver_fails {G : EKEX.GateSet} {N k P : ℕ} (listed : (N, k, P) ∈ triples) (A : Solver G 37 N) (blind : A.Blind) :
    A.success k < 1 / 2 :=
  blind.success_lt ((by decide +kernel : ∀ t ∈ triples, 2 * t.2.1 ≤ t.1 ∧ 1000 ≤ t.1 ∧ t.1 ≤ 2 ^ 14 ∧ 305 ≤ t.2.1) _ listed)

end EKEX
