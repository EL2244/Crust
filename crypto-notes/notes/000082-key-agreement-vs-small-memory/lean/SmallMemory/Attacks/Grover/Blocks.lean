import SmallMemory.Attacks.Grover.Subroutines
import Shared.Quantum.Algorithms.Amplification

/-!
# Grover's algorithm in many blocks at once

There are blocks `j : J`, each with the places `P`. All the blocks take their steps together, so one step calls the subroutine that
opens a place of every block just twice.
-/

noncomputable section
namespace SmallMemory.Attacks.Grover
open Matrix Finset Real Shared.Quantum
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

/-! ## One block -/

/-- Grover's reflection about the uniform superposition. -/
def reflection (P : Type) [Fintype P] [DecidableEq P] : Op P := -flipSign (ketbra (uniformKet P) (uniformKet P))

theorem isUnitary_reflection : IsUnitary (reflection P) :=
  (isUnitary_flipSign <| .of_isHermitian (conjTranspose_ketbra _ _) <| by
    rw [mul_ketbra, ketbra_mulVec, isState_uniformKet.braket_self, one_smul]).neg

/-- The state of a block after some steps of Grover's algorithm. -/
def blockState (marked : P → Prop) (steps : ℕ) : Ket P := (reflection P * flipSign (proj marked)) ^ steps *ᵥ uniformKet P

/-- The place that a measurement of that state would give. -/
def blockLaw (marked : P → Prop) (steps : ℕ) : Law P :=
  .ofMass (fun x => ‖blockState marked steps x‖ ^ 2) (fun _ => sq_nonneg _)
    (((isUnitary_reflection.mul (isUnitary_flipSign (isProjection_proj marked))).pow steps).isState_mulVec isState_uniformKet)

theorem mass_blockLaw (marked : P → Prop) (steps : ℕ) (x : P) : (blockLaw marked steps).mass x = ‖blockState marked steps x‖ ^ 2 :=
  Law.mass_ofMass (fun x => ‖blockState marked steps x‖ ^ 2) _ _ x

/-- Rotating by `2 θ` at a time, one cannot jump over the angles between `π / 4` and `3 π / 4`. -/
theorem exists_good_angle {θ : ℝ} (pos : 0 < θ) (le : θ ≤ π / 2) : ∃ r : ℕ, r * θ ≤ 1 ∧ 1 / 2 ≤ sin ((2 * r + 1) * θ) ^ 2 := by
  let r := ⌊(π / 8 + θ / 2) / θ⌋₊
  have below : r * θ ≤ π / 8 + θ / 2 := (le_div_iff₀ pos).1 (Nat.floor_le (by positivity))
  have above : π / 8 + θ / 2 < (r + 1) * θ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)
  have : r * θ ≤ 1 ∧ (2 * r + 1) * θ ≤ 3 * π / 4 := by
    rcases r.eq_zero_or_pos with zero | moved
    · rw [zero, Nat.cast_zero]
      constructor <;> linarith
    · have : θ ≤ r * θ := le_mul_of_one_le_left pos.le (by exact_mod_cast moved)
      constructor <;> linarith [pi_le_four]
  refine ⟨r, this.1, ?_⟩
  rw [sin_sq_eq_half_sub]
  linarith [cos_nonpos_of_pi_div_two_le_of_le (x := 2 * ((2 * r + 1) * θ)) (by linarith) (by linarith)]

/-- If just one of `B` places is marked, then at most `√B` steps find it with probability at least `1 / 2`. -/
theorem exists_steps (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] :
    ∃ steps ≤ (Fintype.card P).sqrt, ∀ x : P, 1 / 2 ≤ (blockLaw (· = x) steps).mass x := by
  have one : 1 ≤ √(Fintype.card P) := one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  have pos : 0 < (√(Fintype.card P))⁻¹ := inv_pos.2 (by linarith)
  have sine := sin_arcsin (x := (√(Fintype.card P))⁻¹) (by linarith) (inv_le_one_of_one_le₀ one)
  obtain ⟨r, few, good⟩ := exists_good_angle (arcsin_pos.2 pos) (arcsin_le_pi_div_two _)
  refine ⟨r, Nat.le_sqrt'.2 ?_, fun x => good.trans_eq ?_⟩
  · have : r * (√(Fintype.card P))⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sine.ge.trans (sin_le (arcsin_pos.2 pos).le)) r.cast_nonneg).trans few
    rw [← div_eq_mul_inv, div_le_one (by linarith), le_sqrt r.cast_nonneg (Nat.cast_nonneg _)] at this
    exact_mod_cast this
  · rw [← normSq_amplified (isProjection_proj (· = x)) isState_uniformKet, ← outcomeProb_eq_normSq, outcomeProb_single]
    · exact (mass_blockLaw _ r x).symm
    · rw [← outcomeProb_eq_normSq, outcomeProb_single, norm_uniformKet_sq, sine, inv_pow, sq_sqrt (Nat.cast_nonneg _)]

/-! ## All the blocks together -/

variable {W X Y J C : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [Fintype J] [DecidableEq J]
  [Fintype C] [Inhabited X] {H : W → X → Y} {δ : NNReal} {m q a : ℕ}

/-- In one step Eve opens a place of each block, flips the sign once for each marked one, undoes the opening, and reflects in each
block. The blocks stay in a product state, so each of them runs Grover's algorithm as if it were alone. -/
theorem samples_blocks {content : W → J → P → C} (keep : Fits (J → P) a)
    (opens : ∀ x : J → P, Computes H δ m q fun w j => content w j (x j)) (marked : J → P → C → Prop) (steps : ℕ) :
    Samples H δ (a + m) (2 * q * steps) fun w => Law.pi fun j => blockLaw (fun x => marked j x (content w j x)) steps := by
  classical
  let ψ (r : ℕ) (w : W) (j : J) : Ket P := blockState (fun x => marked j x (content w j x)) r
  refine ⟨fun w x => ∏ j, ψ steps w j (x j), ?_, fun w x => by simp [Law.mass_pi, mass_blockLaw, prod_pow, ψ]⟩
  have flip := Computes.phase keep opens (fun x c => ∏ j, if marked j (x j) (c j) then -1 else 1) fun x c => by
    simp [apply_ite norm]
  have reflect : Applies H δ (a + m) 0 fun _ => tensorPi fun _ : J => reflection P :=
    .const (opNorm_le_one_of_isometry (isIsometry_tensorPi fun _ => isUnitary_reflection))
  induction steps with
  | zero =>
    simp only [ψ, blockState, pow_zero, one_mulVec]
    exact .const (IsState.norm₂_eq ((normSq_prod _).trans (prod_eq_one fun _ _ => isState_uniformKet))).le
  | succ r ih =>
    refine Applies.congr ((ih.apply flip).apply reflect) fun w => congrArg column ?_
    have step (j : J) : ψ (r + 1) w j = reflection P *ᵥ fun x => (if marked j x (content w j x) then -1 else 1) * ψ r w j x := by
      simp only [ψ, blockState, pow_succ', ← mulVec_mulVec]
      exact congrArg _ (funext fun x => by rw [flipSign_proj, mulVec_diagonal])
    simp only [step]
    rw [← tensorPi_mulVec_prod]
    exact congrArg _ (funext fun x => by rw [mulVec_diagonal, prod_mul_distrib])

end SmallMemory.Attacks.Grover
