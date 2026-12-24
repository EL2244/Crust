import MatchingSDP.Grigoriev
import Shared.Algebra.Graphs.Multigraph
import Shared.ProofSystems.Tseitin

/-!
# A pseudo-expectation for the Tseitin contradiction

Section 5.3. There is a variable on each edge, and an equation at each node prescribes the parity `τ u` of the variables
there. The sum of the equations at a set of nodes keeps just the variables on the edges that leave the set. So on an
expander the system has the expansion that Grigoriev's lemma needs.
-/

noncomputable section

namespace MatchingSDP

open Finset ProofSystems

variable {V E : Type} [Fintype E]

/-- The Tseitin system of `G` with the charges `τ`. -/
def tseitinSystem (G : Multigraph V E) (τ : V → ZMod 2) : ParitySystem V E := ⟨fun u => G.cut {u}, τ⟩

theorem boundary_tseitinSystem [DecidableEq E] (G : Multigraph V E) (τ : V → ZMod 2) (T : Finset V) :
    (tseitinSystem G τ).boundary T = G.cut T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert u T hu ih =>
    have add : insert u T = symmDiff {u} T := ((disjoint_singleton_left.2 hu).symmDiff_eq_sup).symm
    conv_lhs => rw [add, ParitySystem.boundary_symmDiff, ih, ParitySystem.boundary_singleton]
    ext e
    simp only [tseitinSystem, symmDiff_def, sup_eq_union, mem_union, mem_sdiff, Multigraph.mem_cut]
    grind

variable [Fintype V]

/-- Sums of fewer than half of the equations have the expansion that is needed for the degree `h v / 16`. -/
theorem expands_tseitinSystem [DecidableEq E] {G : Multigraph V E} {h : ℝ} (hh : 0 < h) (hG : G.IsEdgeExpander h)
    (τ : V → ZMod 2) {k : ℕ} (hk : k ≤ h * Fintype.card V / 16) :
    (tseitinSystem G τ).Expands ((Fintype.card V - 1) / 2) k where
  independent T small closed := by
    classical
    rw [boundary_tseitinSystem] at closed
    -- Some edge leaves the smaller of `T` and its complement, unless that set is empty.
    have empty (U : Finset V) (closed : G.cut U = ∅) (half : 2 * #U ≤ Fintype.card V) : #U ≤ 0 := by
      have := hG U half
      rw [closed, card_empty, Nat.cast_zero] at this
      exact_mod_cast nonpos_of_mul_nonpos_right this hh
    have := empty T closed
    have := empty Tᶜ (by rwa [G.cut_compl])
    have := card_compl T
    exact card_eq_zero.1 (by omega)
  short_of_narrow T small narrow := by
    rw [boundary_tseitinSystem] at narrow
    have narrow : (#(G.cut T) : ℝ) ≤ 2 * k := by exact_mod_cast narrow
    have : h * (8 * #T) ≤ h * Fintype.card V := by linarith [hG T (by omega)]
    have : 8 * #T ≤ Fintype.card V := by exact_mod_cast le_of_mul_le_mul_left this hh
    omega

open Classical in
/-- The number of equations of the Tseitin system that `z` violates. -/
def viol (G : Multigraph V E) (τ : V → ZMod 2) (z : E → Bool) : ℝ := #{u | ¬Tseitin.HoldsAt G τ u z}

theorem viol_eq_sum (G : Multigraph V E) (τ : V → ZMod 2) :
    viol G τ = ∑ u, (1 - fun z => if (tseitinSystem G τ).Holds u z then 1 else 0) := by
  classical
  funext z
  rw [viol, ← sum_boole, Finset.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  have same : (tseitinSystem G τ).Holds u z ↔ Tseitin.HoldsAt G τ u z := Iff.rfl
  by_cases holds : Tseitin.HoldsAt G τ u z <;> simp [same, holds]

/-- **Lemma 5.6**, with the estimate of Remark 5.12. The bound on characters gives the paper's bound on subcubes. -/
theorem exists_tseitin_pseudoExpectation {G : Multigraph V E} {h : ℝ} (hh : 0 < h) (hG : G.IsEdgeExpander h)
    (hv : 3 ≤ Fintype.card V) (τ : V → ZMod 2) {k : ℕ} (hk : k ≤ h * Fintype.card V / 16) :
    ∃ pE, IsPseudoExpectation pE k ∧ pE (viol G τ) = 0 ∧ (∀ S, |pE (Cube.chi S)| ≤ 1) ∧
      ∀ f b, (∀ z, |f z| ≤ b) → |pE f| ≤ 2 ^ (Fintype.card V / 2 : ℝ) * b := by
  classical
  have expands := expands_tseitinSystem hh hG τ hk
  refine ⟨_, expands.isPseudoExpectation, ?_, expands.abs_functional_chi_le, fun _ _ => expands.abs_functional_le⟩
  rw [viol_eq_sum, map_sum]
  exact sum_eq_zero fun u _ => by rw [map_sub, expands.functional_one, expands.functional_holds (by omega), sub_self]

end MatchingSDP
