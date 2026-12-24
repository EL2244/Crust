import AddingPhases.Circuits.Samples
import Shared.Probability.Fourier.Cube

/-!
# Hadamard gates, and uniform random choices
-/

noncomputable section
namespace AddingPhases
open Complexity Matrix Finset Shared.Quantum

variable {N X W : Type} [Register X] [Register W] {kind : N → OracleKind} (J : Type) [Fintype J] [DecidableEq J]

/-- A Hadamard gate on each of the qubits `J`. -/
def hadamards : Op (J → F2) := of fun y x => ((√2)⁻¹ ^ Fintype.card J : ℝ) * bitSign (x ⬝ᵥ y)

theorem hadamards_scale_sq : ((√2)⁻¹ ^ Fintype.card J : ℝ) ^ 2 = (Fintype.card (J → F2) : ℝ)⁻¹ := by
  rw [pow_right_comm]; simp

theorem encodes_hadamards : Encodes kind (fun _ => hadamards J) (Fintype.card J) 1 := by
  have unitary : IsUnitary (of fun y x : F2 => (((√2)⁻¹ : ℝ) : ℂ) * bitSign (x * y)) := by
    ext a b
    rw [Matrix.mul_apply, F2.sum_univ]
    simp only [conjTranspose_apply, of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      mul_mul_mul_comm _ (bitSign _ : ℂ), invSqrtTwo_mul_self]
    rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> norm_num
  refine ((Encodes.pi fun _ : J => .gate (by simp) unitary).congr fun _ => ?_).mono (mul_one _).le le_rfl
  ext y x
  simp [hadamards, tensorPi_apply, dotProduct, bitSign_sum, prod_mul_distrib]

variable (W) in
/-- Adds a uniformly random element of `W` to the input, in superposition. -/
theorem Samples.uniform : Samples kind (fun _ (x : X) => (unif W).map (x, ·)) (2 * len W) 2 := by
  have superposition : Encodes kind (fun _ => of fun (_ : W) (_ : Unit) => (((√2)⁻¹ ^ len W : ℝ) : ℂ)) (2 * len W) 1 := by
    have zeros := (Encodes.fresh (kind := kind) (X := Unit) (Idx W → F2)).rewire (wiring (fun b => ((), b)) Prod.snd) .id
    refine ((((encodes_hadamards _).mul zeros).rewire (g := fun (w : W) i => bit i w) ⟨by selects, Register.bijective⟩ .id).congr
      fun _ => ?_).mono (by simp [card_idx, two_mul]) le_rfl
    ext w _
    simp [Matrix.mul_apply, basisMap_apply, hadamards, card_idx]
  have square : ‖(((√2)⁻¹ ^ len W : ℝ) : ℂ)‖ ^ 2 = (Fintype.card W : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← card_idx, hadamards_scale_sq, Fintype.card_congr (bits W)]
  generalize (((√2)⁻¹ ^ len W : ℝ) : ℂ) = a at superposition square
  obtain ⟨μ, samples, mass⟩ := superposition.measure fun _ => isIsometry_of_normSq fun ψ => by
    simp [normSq, mulVec, dotProduct, mul_pow, square]
  have uniform (o) : μ o () = unif W := Law.ext_mass fun w => by simp [mass, square, mass_unif]
  refine (((Samples.prod Computes.id samples).comp (.wire (fun x : X => (x, ())) Prod.fst)).congr fun o x => ?_).mono
    (by simp) le_rfl
  rw [uniform]; rfl

end AddingPhases
