import OptimalRounds.Sparse.Trails.OneRound

/-!
# Differential and linear trails

Differences and masks follow Markov chains (`Trails/MarkovCipher`), and for the sparse cipher these chains have wide
trails (`Trails/OneRound`). Under (Local-sparsity) the transition probabilities of such a chain fall quickly
(`Trails/Chain`). This file draws the two conclusions that the rest of the proof uses, for the cipher and for its
inverse. We count active columns where the paper counts active S-boxes, which changes only the constants.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset

variable {m a b Γ : ℕ}

/-- The differences and the masks of the round `R` have wide trails, in a column graph with (Local-sparsity). -/
def HasWideTrails (Γ : ℕ) (R : Perm (State (Fin m × Fin a) b)) : Prop :=
  ∃ H : ColumnGraph (Fin m × Fin a) m a, H.LocalSparsity Γ ∧
    WideTrail H (fun δ => {i | δ i ≠ 0}) (passBound a b) (differenceMatrix R) ∧
    WideTrail H (fun α => {i | α i ≠ 0}) (passBound a b) (potentialMatrix R)

theorem HasWideTrails.inv {R : Perm (State (Fin m × Fin a) b)} : HasWideTrails Γ R → HasWideTrails Γ R⁻¹
  | ⟨H, sparse, differences, masks⟩ =>
    ⟨H.reverse, sparse.reverse, differenceMatrix_inv R ▸ differences.transpose, potentialMatrix_inv R ▸ masks.transpose⟩

theorem Design.hasWideTrails (σ : Design m a b) (ha : a ≠ 0) (hb : 2 ≤ b) (sparse : σ.graph.LocalSparsity Γ) :
    BothWays σ.round (HasWideTrails Γ) :=
  have forward : HasWideTrails Γ σ.round := ⟨_, sparse, σ.wideTrail_difference ha hb, σ.wideTrail_potential ha hb⟩
  ⟨forward, forward.inv⟩

/-- The chain on masks, run backwards from the output mask. -/
theorem elp_iterated_eq_inv {Pos : Type} [Fintype Pos] [DecidableEq Pos] (R : Perm (State Pos b)) (r : ℕ)
    (α β : State Pos b) : elp (iterated R r) α β = (potentialMatrix ⇑R⁻¹ ^ r) β α := by
  rw [elp_iterated, potentialMatrix_inv, ← Matrix.transpose_pow]
  rfl

theorem active_nonempty {Pos : Type} [Fintype Pos] {x : State Pos b} (nonzero : x ≠ 0) :
    ({i | x i ≠ 0} : Finset Pos).Nonempty :=
  card_ne_zero.1 (hammingNorm_ne_zero_iff.2 nonzero)

/-- **Lemma 12.4.** After `O(log m)` rounds, MEDP and MELP are exponentially small. -/
theorem medp_and_melp (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) :
    ∃ (z : ℝ) (C : ℕ), 0 < z ∧ z < 1 ∧ ∀ᶠ m in Filter.atTop, ∀ σ : Design m a b, σ.graph.LocalSparsity Γ →
      ∀ r ≥ C * Nat.log 2 m,
        BothWays σ.round fun R => MEDPAtMost (iterated R r) (z ^ m) ∧ MELPAtMost (iterated R r) (z ^ m) := by
  have pos : 0 < passBound a b := passBound_pos (by omega) (by omega)
  obtain ⟨z, z_pos, z_lt, root⟩ : ∃ z : ℝ, 0 < z ∧ z < 1 ∧ z ^ (2 * Γ) = passBound a b :=
    ⟨passBound a b ^ ((2 * Γ : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_lt_one pos.le passBound_lt_one (by positivity),
      Real.rpow_inv_natCast_pow pos.le (by omega)⟩
  refine ⟨z, 16, z_pos, z_lt, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm σ sparse r hr
  have rounds : 4 * Nat.log 2 m + 12 ≤ r := by have := Nat.log_pos one_lt_two hm; omega
  have small : passBound a b ^ (m / (2 * Γ) + 1) ≤ z ^ m := by
    rw [← root, ← pow_mul]
    exact pow_le_pow_of_le_one z_pos.le z_lt.le (Nat.lt_mul_div_succ m (by omega)).le
  refine (σ.hasWideTrails (by omega) (by omega) sparse).mono fun R wide =>
    ⟨fun x x' Δ differ => ?_, fun α β nonzero => ?_⟩
  · obtain ⟨H, sparse, differences, -⟩ := wide
    rw [pr_difference_iterated]
    exact (differences.pow_apply_le_of_log sparse ha (active_nonempty (state_add_eq_zero.not.2 differ)) Δ rounds).trans
      small
  · obtain ⟨H, sparse, -, masks⟩ := wide.inv
    rw [elp_iterated_eq_inv]
    exact (masks.pow_apply_le_of_log sparse ha (active_nonempty nonzero) α rounds).trans small

/-- **Lemma 13.5.** The potentials of masks with few active words fall doubly exponentially. -/
theorem light_masks_decay (ha : 4 ≤ a) (hb : 3 ≤ b) (hΓ : 0 < Γ) :
    ∃ p c : ℝ, 0 < p ∧ p < 1 ∧ 0 < c ∧ ∀ m, ∀ σ : Design m a b, σ.graph.LocalSparsity Γ →
      BothWays σ.round fun R => LightMasksDecay R m p c := by
  refine ⟨passBound a b, 200 * Γ, passBound_pos (by omega) (by omega), passBound_lt_one, by positivity, ?_⟩
  refine fun m σ sparse => (σ.hasWideTrails (by omega) (by omega) sparse).mono ?_
  intro R wide h G rounds small α β nonzero light
  obtain ⟨H, sparse, -, masks⟩ := wide.inv
  rw [elp_iterated_eq_inv]
  refine masks.pow_apply_le_of_low_weight sparse ha (active_nonempty nonzero) α light ?_ (le_trans ?_ rounds)
  · exact le_trans (by gcongr; norm_num) (by exact_mod_cast small : 200 * Γ * G ≤ m)
  · exact_mod_cast Nat.mul_le_mul_right G (by omega : 200 ≤ 200 * Γ)

end OptimalRounds.Sparse
