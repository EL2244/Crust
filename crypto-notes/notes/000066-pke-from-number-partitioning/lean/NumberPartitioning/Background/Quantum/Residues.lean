import NumberPartitioning.Background.Quantum.States
import NumberPartitioning.Background.Arithmetic
import Shared.Probability.Fourier.CharacterSums
import Shared.Probability.Fourier.ComplexMean
import Shared.LinearAlgebra.Estimates

/-!
# Phases and uniform superpositions modulo `q`

Both are exact, and take `poly(log q)` gates.
-/

noncomputable section
namespace NumberPartitioning
open Shared.Quantum Complexity Cryptography
open ZMod (stdAddChar)

variable {X : Type} [Bits X] [Fintype X] [DecidableEq X] {m q s : ℕ} [NeZero q]

/-! ## Phases -/

/-- The power `ω ^ n` is a product with one factor for each digit of `n`. -/
theorem hasAmplitude_pow {ω : ℂ} (h : ‖ω‖ = 1) (t : ℕ) : HasAmplitude (fun x : Str t => ω ^ num x) (360 * t ^ 2) := by
  have digit (i : Fin t) := (HasAmplitude.of_table (φ := fun b : F2 => ω ^ (b.val * 2 ^ i.val)) (by simp [h])).comp
    ((IsProj.apply (δ := fun _ : Fin t => F2) i).hasCirc (s := 0))
  refine ((HasAmplitude.prod Finset.univ digit).mono ?_).congr fun x => Finset.prod_pow_eq_pow_sum ..
  have := Nat.le_mul_self t
  simp only [len_fun, len_F2, Finset.card_univ, Fintype.card_fin]
  linarith

theorem hasAmplitude_stdAddChar (hq : q ≤ 2 ^ m) : HasAmplitude (fun a : ZMod q => stdAddChar a) (360 * m ^ 2 + 38 * m) := by
  have short := len_zmod_le hq
  refine (((hasAmplitude_pow (AddChar.norm_apply stdAddChar (1 : ZMod q)) m).comp
    (hasCirc_wiring (isProj_bin_val (q := q) m IsProj.id))).mono ?_).congr fun a => ?_
  · simp only [len_fun, len_F2, Fintype.card_fin]
    omega
  · rw [num_bin (a.val_lt.trans_le hq), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-! ## Uniform superpositions -/

theorem uniformKet_str {t : ℕ} (x : Str t) : uniformKet (Str t) x = (((√2)⁻¹ : ℝ) : ℂ) ^ t := by
  simp [uniformKet, Real.sqrt_pow]

theorem prepares_uniform_bits (t : ℕ) : Prepares (fun _ : X => uniformKet (Str t)) (len X + t * 2 ^ 26) :=
  ((Prepares.product (isState_uniformKet (ι := F2)) (Fin t)).mono (by simp)).congr fun _ x => by
    rw [uniformKet_str]
    simp [uniformKet]

variable [Faithful X]

/-- A bound on the size of a circuit for the uniform superposition modulo `q ≤ 2 ^ m`, beside an input of `n` bits. -/
abbrev uniformCost (n m : ℕ) : ℕ := 2 ^ 33 * (n + m + opCost m + 1)

/-- Keep the part of a uniform bit string that is below `q`, scale it to length `1/2`, and amplify. -/
theorem prepares_uniform (hq : q ≤ 2 ^ m) : Prepares (fun _ : X => uniformKet (ZMod q)) (uniformCost (len X) m) := by
  have short := len_zmod_le hq
  obtain ⟨t, tm, fits, tight⟩ : ∃ t ≤ m, q ≤ 2 ^ t ∧ 2 ^ t ≤ 2 ^ 2 * q := by
    refine ⟨min m (Nat.log 2 q + 1), min_le_left _ _, ?_, (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans ?_⟩
    · rcases min_choice m (Nat.log 2 q + 1) with eq | eq <;> rw [eq]
      exacts [hq, (Nat.lt_pow_succ_log_self one_lt_two q).le]
    · have := Nat.pow_log_le_self 2 (NeZero.ne q)
      omega
  have reduce := (hasCirc_num_cast hq tm).comp_proj (IsProj.id (α := X × Str t)).snd
  have digits : HasCirc (fun v : X × ZMod q => bin t v.2.val) 0 := hasCirc_wiring (isProj_bin_val t IsProj.id.snd)
  have below := (prepares_uniform_bits (X := X) t).erase (.ket reduce) (digits.hasQCirc enoughGates)
  have pos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have small : ‖((√(2 ^ t) / (2 * √q) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity),
      Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt pos.le]
    exact_mod_cast tight
  have scale := (HasAmplitude.of_table (X := Unit) fun _ => small).comp (hasCirc_wiring (IsProj.const (α := X × ZMod q) ()))
  refine (Prepares.amplify ((below.mul scale).congr fun x a => ?_) fun _ => isState_uniformKet).mono ?_
  · have cancel : √(2 ^ t) / (2 * √q) * (√(2 ^ t))⁻¹ = (√q)⁻¹ / 2 := by field_simp
    rw [Finset.sum_eq_single (bin t a.val) (fun b _ ne => by simp [Law.mass_pure, ne.symm]) (by simp)]
    simpa [Law.mass_pure, num_bin (a.val_lt.trans_le fits), uniformKet] using congrArg Complex.ofReal cancel
  · simp only [len_prod, len_fun, len_F2, len_unit, Fintype.card_fin, uniformCost]
    omega

/-- The mean of an amplitude over a uniform residue. -/
theorem HasAmplitude.mean {φ : X × ZMod q → ℂ} (h : HasAmplitude φ s) (hq : q ≤ 2 ^ m) :
    HasAmplitude (fun x => (unif (ZMod q)).cex fun a => φ (x, a)) (s + 2 * uniformCost (len X) m) := by
  refine (((prepares_uniform hq).braket ((prepares_uniform hq).mul h)).mono (by omega)).congr fun x => ?_
  rw [Law.cex_eq_sum_mass, braket_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mass_unif, one_div, ← norm_uniformKet_sq a, Complex.ofReal_pow, ← Complex.conj_mul', mul_comm (φ _), ← mul_assoc]
  rfl

end NumberPartitioning
