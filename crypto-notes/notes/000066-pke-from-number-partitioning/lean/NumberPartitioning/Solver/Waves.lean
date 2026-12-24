import NumberPartitioning.Scheme.Noise
import NumberPartitioning.Background.Coefficients
import Shared.Quantum.Operators

/-!
# The states `ψ_s`

The `i`th coordinate of `ψ_s` is a wave of frequency `s aᵢ / q`, seen through the tapered window `[-k, k]`. The scheme's
noise was defined so that measuring `ψ_s` in the Fourier basis gives exactly the blurred positions of a key with the secret
`s`.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Shared.Quantum ComplexConjugate
open ZMod (stdAddChar)
open scoped FourierTransform

theorem sum_coeff {R : Type} [AddCommMonoid R] (K : ℕ) (g : ℤ → R) :
    ∑ x : Coeff K, g x.val = ∑ z ∈ Finset.Icc (-K : ℤ) K, g z :=
  Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_Icc.2 x.bounded) (fun _ _ _ _ => Coeff.ext)
    (fun z hz => ⟨⟨z, Finset.mem_Icc.1 hz⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl

/-- The characters modulo `q` are orthogonal. -/
theorem sum_conj_char_mul_char {q : ℕ} [NeZero q] (x y : ZMod q) :
    ∑ t, conj (stdAddChar (-(x * t))) * stdAddChar (-(y * t)) = if x = y then (q : ℂ) else 0 := by
  have := AddChar.sum_mulShift (x - y) (ZMod.isPrimitive_stdAddChar q)
  simp only [sub_eq_zero, ZMod.card, Nat.cast_ite, Nat.cast_zero] at this
  refine (Finset.sum_congr rfl fun t _ => ?_).trans this
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  exact congrArg _ (by ring)

theorem conj_uniformKet_mul {q : ℕ} [NeZero q] (x y : ZMod q) : conj (uniformKet _ x) * uniformKet _ y = (q : ℂ)⁻¹ := by
  rw [show uniformKet _ y = uniformKet _ x from rfl, Complex.conj_mul', ← Complex.ofReal_pow, norm_uniformKet_sq]
  simp

namespace Parameters
variable (P : Parameters) {q : ℕ} [NeZero q]

/-- The amplitude `f` is a state. -/
theorem isState_f : IsState fun x : Coeff P.k => (P.f x.val : ℂ) := by
  simpa [IsState, normSq] using (sum_coeff P.k fun x => P.f x ^ 2).trans P.sum_f_sq

/-- The state `ψ_s`, for the list `a`. -/
def wave (a : P.Index → ZMod q) (s : ZMod q) : Ket (P.Index → Coeff P.k) :=
  fun x => stdAddChar (s * combination x a) * ∏ i, (P.f (x i).val : ℂ)

theorem isState_wave (a : P.Index → ZMod q) (s : ZMod q) : IsState (P.wave a s) := by
  have product := (normSq_prod fun (_ : P.Index) (x : Coeff P.k) => (P.f x.val : ℂ)).trans
    (Finset.prod_eq_one fun _ _ => P.isState_f)
  simpa only [IsState, normSq, wave, norm_mul, AddChar.norm_apply, one_mul] using product

/-- The Fourier transform modulo `p`, on one coefficient. -/
def transform : Matrix (ZMod P.p) (Coeff P.k) ℂ := of fun b x => stdAddChar (-((x.val : ZMod P.p) * b)) * uniformKet _ b

/-- The coefficients are distinct modulo `p`, so the transform keeps lengths. -/
theorem isIsometry_transform : IsIsometry P.transform := by
  ext x y
  have distinct : (x.val : ZMod P.p) = y.val ↔ x = y := by
    refine ⟨fun eq => Coeff.ext ?_, fun eq => by rw [eq]⟩
    have small : |y.val - x.val| < P.p := by have := x.bounded; have := y.bounded; have := P.k_pos; rw [abs_lt, p]; omega
    exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 eq) small)).symm
  calc (P.transformᴴ * P.transform) x y
      = (∑ b, conj (stdAddChar (-((x.val : ZMod P.p) * b))) * stdAddChar (-((y.val : ZMod P.p) * b))) * (P.p : ℂ)⁻¹ := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [← conj_uniformKet_mul b b, mul_mul_mul_comm, ← map_mul]; rfl
    _ = (1 : Op (Coeff P.k)) x y := by simp [sum_conj_char_mul_char, distinct, Matrix.one_apply, NeZero.ne P.p]

/-- The Fourier transform modulo `p`, on every coefficient. -/
abbrev transformAll : Matrix (P.Index → ZMod P.p) (P.Index → Coeff P.k) ℂ := tensorPi fun _ => P.transform

/-- **Measuring `ψ_s` in the Fourier basis gives the `b` of an honestly generated key.** -/
theorem norm_sq_transform_wave (a : P.Index → ZMod q) (s : ZMod q) (b : P.Index → ZMod P.p) :
    ‖(P.transformAll *ᵥ P.wave a s) b‖ ^ 2 = (Law.pi fun i => P.noise (position (s * a i))).mass b := by
  have product : P.wave a s = fun x => ∏ i, P.f (x i).val * (𝐞 ((x i).val * position (s * a i)) : ℂ) := by
    ext x
    rw [wave, combination, Finset.mul_sum, AddChar.map_sum_eq_prod, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [fourierChar_mul_position, mul_left_comm s]
  have one (t : ℝ) (b : ZMod P.p) : ‖(P.transform *ᵥ fun x => P.f x.val * (𝐞 (x.val * t) : ℂ)) b‖ ^ 2 = P.blur t b := by
    have amplitude : (P.transform *ᵥ fun x => P.f x.val * (𝐞 (x.val * t) : ℂ)) b =
        (∑ x ∈ P.window, P.f x * (𝐞 (x * (t - position b)) : ℂ)) * uniformKet _ b := by
      rw [← sum_coeff, Finset.sum_mul]
      simp only [mulVec, dotProduct, transform, of_apply, fourierChar_mul_sub_position]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [amplitude, norm_mul, mul_pow, norm_uniformKet_sq, ZMod.card, blur, div_eq_mul_inv]
  rw [product, tensorPi_mulVec_prod _ fun i (x : Coeff P.k) => P.f x.val * (𝐞 (x.val * position (s * a i)) : ℂ)]
  simp only [norm_prod, ← Finset.prod_pow, one, Law.mass_pi, mass_noise]

/-! ## What is left of `ψ_s` when its label is erased -/

/-- The vector `M_s ψ_s`. In the Fourier basis, each key is weighted by the probability that `A` finds `s` from it. -/
def erased (A : P.Key q → Law (ZMod q)) (a : P.Index → ZMod q) (s : ZMod q) : Ket (P.Index → Coeff P.k) :=
  P.transformAllᴴ *ᵥ fun b => (A fun i => (a i, b i)).mass s * (P.transformAll *ᵥ P.wave a s) b

/-- The mean of `⟨ψ_s| M_s |ψ_s⟩` is the probability that `A` finds the secret. -/
theorem ex_braket_erased (A : P.Key q → Law (ZMod q)) :
    ((unif (P.Index → ZMod q)).ex fun a => (unif (ZMod q)).ex fun s => (braket (P.wave a s) (P.erased A a s)).re) =
      P.recoveryRate A := by
  have overlap (a : P.Index → ZMod q) (s : ZMod q) : (braket (P.wave a s) (P.erased A a s)).re =
      (Law.pi fun i => P.noise (position (s * a i))).ex fun b => (A fun i => (a i, b i)).mass s := by
    rw [erased, ← braket_mulVec_left, braket_def, Complex.re_sum, Law.ex_eq_sum_mass]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_sq_transform_wave,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [Law.ex_comm, unif_fun]
  simp only [overlap, recoveryRate, keyGen_eq, entry_eq, Law.iid, Law.pi_bind, Law.pi_map, Law.ex_bind, Law.ex_map]

end Parameters
end NumberPartitioning
