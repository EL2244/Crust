import EKEX.Quantum.Coins
import Shared.Probability.Fourier.CharacterSums

/-! # Fourier sampling

Run the observer on the uniform superposition of all vectors, change the sign as she answers, run her backwards, and apply the Fourier
transform. Each vector then has the Fourier coefficient of her bias as its amplitude. -/

noncomputable section
namespace EKEX
open Matrix Complexity Shared.Quantum
open ZMod (stdAddChar)
set_option exponentiation.threshold 3000
variable {G : GateSet} {α I : Type} [Bits α] [Coordinates I] {T : ℝ} {p : ℕ} [Modulus p]

theorem sum_character (t : ZMod p) : ∑ c : ZMod p, stdAddChar (c * t) = if t = 0 then (p : ℂ) else 0 := by
  simp [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p)]

variable (p) in
/-- The Fourier transform of one field element. -/
def fourierOp : Op (ZMod p) := of fun e v => (((√p)⁻¹ : ℝ) : ℂ) * stdAddChar (e * v)

theorem inv_sqrt_mul_inv_sqrt (n : ℕ) : (((√n)⁻¹ : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg]; simp

theorem isUnitary_fourierOp : IsUnitary (fourierOp p) := Matrix.ext fun v v' => by
  have term (e : ZMod p) : (fourierOp p)ᴴ v e * fourierOp p e v' = (p : ℂ)⁻¹ * stdAddChar (e * (v' - v)) := by
    have unit : starRingEnd ℂ (stdAddChar (e * v)) * stdAddChar (e * v) = 1 := by rw [Complex.conj_mul', AddChar.norm_apply]; simp
    rw [conjTranspose_apply, fourierOp, of_apply, of_apply, show e * v' = e * v + e * (v' - v) by ring, AddChar.map_add_eq_mul,
      Complex.star_def, map_mul, Complex.conj_ofReal, ← inv_sqrt_mul_inv_sqrt]
    linear_combination (((√p)⁻¹ : ℝ) : ℂ) ^ 2 * stdAddChar (e * (v' - v)) * unit
  have nonzero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Modulus.prime.ne_zero
  simp only [Matrix.mul_apply, term, ← Finset.mul_sum, sum_character, sub_eq_zero, Matrix.one_apply, eq_comm (a := v')]
  split_ifs <;> simp [nonzero]

/-- For a function that does not change under scaling, a character may be replaced by its mean over the nonzero multiples. -/
theorem coefficient_of_scale {φ : (I → ZMod p) → ℝ} (scale : ∀ v (c : ZMod p), c ≠ 0 → φ (c • v) = φ v) (e : I → ZMod p) :
    ∑ v, φ v * stdAddChar (v ⬝ᵥ e) = (∑ v, φ v * if v ⬝ᵥ e = 0 then 1 else -1 / (p - 1 : ℝ) : ℝ) := by
  have multiple (c : ZMod p) (hc : c ∈ Finset.univ.erase 0) : ∑ v, φ v * stdAddChar (c * v ⬝ᵥ e) = ∑ v, φ v * stdAddChar (v ⬝ᵥ e) :=
    have hc := Finset.ne_of_mem_erase hc
    Fintype.sum_equiv (.smulRight hc) _ _ fun v => by simp [scale v c hc, smul_dotProduct]
  have all := Finset.add_sum_erase _ (fun c : ZMod p => ∑ v, φ v * stdAddChar (c * v ⬝ᵥ e)) (Finset.mem_univ 0)
  rw [Finset.sum_congr rfl multiple, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_sub Modulus.prime.one_le, Nat.cast_one, Finset.sum_comm] at all
  have nonzero : (p - 1 : ℂ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Modulus.prime (p := p)).ne_one)
  refine mul_left_cancel₀ nonzero ((eq_sub_of_add_eq' all).trans ?_)
  rw [← Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, sum_character, zero_mul, AddChar.map_zero_eq_one]
  split_ifs <;> push_cast
  · ring
  · linear_combination (φ v : ℂ) * mul_inv_cancel₀ nonzero

/-- **Fourier sampling.** If the bias does not change when the vector `v` is scaled, its Fourier coefficient at `e` compares the
vectors orthogonal to `e` with the others. One block encoding outputs each `e` with the square of that coefficient. -/
theorem exists_fourier {φ : α × (I → ZMod p) → ℝ} (h : (observers G).Bias φ T) (large : 2 ^ 80 ≤ T)
    (short : Fintype.card I ≤ 2 ^ 14) (scale : ∀ x v (c : ZMod p), c ≠ 0 → φ (x, c • v) = φ (x, v)) :
    ∃ K : LongHash → α → Law (I → ZMod p), Quantum G K (2.001 * T) ∧ Mostly fun H => ∀ x e,
      |(unif (I → ZMod p)).ex fun v => φ (x, v) * if v ⬝ᵥ e = 0 then 1 else -1 / (p - 1 : ℝ)| - T / 2 ^ 430 ≤
        √((K H x).mass e) := by
  letI := longModel G
  letI : Register (ZMod p) := {}
  obtain ⟨R, g, q, h, size, near⟩ := exists_gives h
  have q0 := h.nonneg.2
  obtain ⟨R', ⟨W, _, w, N, h, narrow, law⟩, same⟩ := gives_controlled (C := I → ZMod p) h (IsProj.id.hasCirc (s := 0))
  have field := Size.len_field (p := p)
  have transform := Runs.pi fun _ : I => runs_small (n := 128) (isUnitary_fourierOp (p := p))
    (by have := Modulus.small (p := p); change Fintype.card (ZMod p) + Fintype.card (ZMod p) ≤ _; rw [ZMod.card]; omega)
    (field.trans (by omega)) (field.trans (by omega))
  obtain ⟨K, gives, mass⟩ := interference transform (h.reflection (IsProj.id.snd.hasCirc (s := 0))) transform 0 w
  refine ⟨_, ⟨_, _, (gives.forget .refl).draws, ?_⟩, near.mono fun H near x e => ?_⟩
  · have length : (len (I → ZMod p) : ℝ) ≤ 2 ^ 14 * 6 := by exact_mod_cast Complexity.len_fun.trans_le (Nat.mul_le_mul short field)
    have short : (Fintype.card I : ℝ) ≤ 2 ^ 14 := by exact_mod_cast short
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; linarith
  have term (v : I → ZMod p) : tensorPi (fun _ : I => fourierOp p) e v * tensorPi (fun _ : I => fourierOp p) v 0 =
      (Fintype.card (I → ZMod p) : ℂ)⁻¹ * stdAddChar (v ⬝ᵥ e) := by
    rw [tensorPi_apply, tensorPi_apply, dotProduct, AddChar.map_sum_eq_prod, Fintype.card_fun, ZMod.card, Nat.cast_pow, ← inv_pow,
      ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← inv_sqrt_mul_inv_sqrt]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [fourierOp, of_apply, Pi.zero_apply, mul_comm (v i) (e i)]
    rw [mul_zero, AddChar.map_zero_eq_one]; ring
  let bias (v : I → ZMod p) : ℝ := (R H (bits (x, v))).ex fun b => weight (some b)
  have amplitude : (K H (bits x)).mass (e, w) = (‖∑ v, bias v * stdAddChar (v ⬝ᵥ e)‖ / Fintype.card (I → ZMod p)) ^ 2 := by
    rw [mass H, ← Complex.norm_natCast (Fintype.card _), ← norm_div, Finset.sum_div]
    refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun v _ => ?_)
    simp only [term, bias, ex_sign, Finset.sum_filter, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, add_zero, Matrix.sub_apply,
      Matrix.smul_apply, one_apply_eq, law H, same H, smul_eq_mul]
    push_cast; ring
  refine le_trans ?_ (Real.le_sqrt_of_sq_le (amplitude.ge.trans (Law.mass_le_pr _ (E := fun y : (I → ZMod p) × W => y.1 = e) rfl)))
  have pos : (0 : ℝ) < Fintype.card (I → ZMod p) := by exact_mod_cast Fintype.card_pos
  rw [ex_unif, abs_div, abs_of_pos pos, ← Real.norm_eq_abs, ← Complex.norm_real, ← coefficient_of_scale (scale x), sub_le_comm, ← sub_div,
    div_le_iff₀' pos]
  refine (norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← sub_mul, norm_mul, AddChar.norm_apply, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact near (x, v)

end EKEX
