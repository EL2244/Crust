import LatticeGap.Gaussian.Poisson
import Shared.Probability.Fourier.CharacterSums
/-!
# A Gaussian dual vector modulo `q`

By Poisson summation, its Fourier coefficient at the frequency `y` is at most the mass of the class `y + qL`.
-/
noncomputable section
namespace LatticeGap
open Matrix Real
open ZMod (stdAddChar)

variable {n q : ℕ} {p : (Fin n → ℤ) → ℝ} {S S' : Matrix (Fin n) (Fin n) ℝ}

/-- The total weight of a class modulo `q`. -/
def fold (p : (Fin n → ℤ) → ℝ) (c : Fin n → ZMod q) : ℝ := ∑' u, if ofInt u = c then p u else 0

private theorem summable_weight_ofInt (hS : S.PosDef) : Summable fun y : Fin n → ℤ => weight S (ofInt y) := by
  simpa using summable_weight hS 0

/-- Multiplication by `m` maps the class of `c` into the class of `m c`. -/
theorem classMass_le_classMass_smul (hS : S.PosDef) (hS' : S'.PosDef) {m : ℕ} (hm : m ≠ 0)
    (le : ∀ v, m ^ 2 * quad S' v ≤ quad S v) (c : Fin n → ZMod q) :
    classMass S c ≤ classMass S' ((m : ZMod q) • c) := by
  have injective : Function.Injective fun (y : Fin n → ℤ) i => m * y i := fun _ _ h =>
    funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 hm) (congrFun h i)
  have cast {R : Type} [Ring R] (y : Fin n → ℤ) : (ofInt fun i => m * y i) = (m : R) • (ofInt y : Fin n → R) :=
    funext fun i => by simp
  have summable := (summable_weight_ofInt hS').ite (ofInt · = (m : ZMod q) • c)
  have nonneg (y) : 0 ≤ if ofInt y = (m : ZMod q) • c then weight S' (ofInt y) else 0 := by
    split_ifs
    exacts [(weight_pos _ _).le, le_rfl]
  refine Summable.tsum_le_tsum_of_inj _ injective (fun y _ => nonneg y) (fun y => ?_)
    ((summable_weight_ofInt hS).ite _) summable
  by_cases h : ofInt y = c
  · rw [ite_eq_left h, ite_eq_left (by rw [cast, h]), cast]
    exact weight_le_weight ((quad_smul_right _ _ _).trans_le (le _))
  · rw [ite_eq_right h]
    exact nonneg _

theorem classMass_le_classMass (hS : S.PosDef) (hS' : S'.PosDef) (le : ∀ v, quad S' v ≤ quad S v)
    (c : Fin n → ZMod q) : classMass S c ≤ classMass S' c := by
  simpa using classMass_le_classMass_smul hS hS' one_ne_zero (by simpa using le) c

variable [NeZero q]

theorem hasSum_fold (hp : Summable p) (g : (Fin n → ZMod q) → ℝ) :
    HasSum (fun u => p u * g (ofInt u)) (∑ c, fold p c * g c) :=
  (hasSum_sum fun c _ => (hp.ite (ofInt · = c)).hasSum.mul_right (g c)).congr_fun fun u => by simp

theorem sum_fold (hp : Summable p) : ∑ c : Fin n → ZMod q, fold p c = ∑' u, p u := by
  simpa using (hasSum_fold (q := q) hp fun _ => 1).tsum_eq.symm

theorem sum_classMass_eq_theta (hS : S.PosDef) : ∑ c : Fin n → ZMod q, classMass S c = theta S :=
  sum_fold (summable_weight_ofInt hS)

/-- The real wave with the frequency `y / q` and the phase `φ`. -/
def cosWave (y : Fin n → ZMod q) (φ : ℝ) (u : Fin n → ℤ) : ℝ :=
  cos (2 * π * ((fun i => ((y i).val / q : ℝ)) ⬝ᵥ ofInt u) + φ)

/-- A Fourier coefficient is bounded by testing against real waves of every phase. -/
theorem norm_sum_fold_le (hp : Summable p) {y : Fin n → ZMod q} {B : ℝ} (h : ∀ φ, ∑' u, p u * cosWave y φ u ≤ B) :
    ‖∑ c, (fold p c : ℂ) * stdAddChar (y ⬝ᵥ c)‖ ≤ B := by
  have rotate (z : ℂ) : ∃ φ : ℝ, ‖z‖ = (z * Complex.exp (φ * Complex.I)).re := by
    refine ⟨-z.arg, ?_⟩
    have polar := congrArg (· * Complex.exp ((-z.arg : ℝ) * Complex.I)) (Complex.norm_mul_exp_arg_mul_I z)
    simp only [mul_assoc, ← Complex.exp_add] at polar
    rw [← polar]
    simp
  obtain ⟨φ, eq⟩ := rotate (∑ c, (fold p c : ℂ) * stdAddChar (y ⬝ᵥ c))
  have real (u : Fin n → ℤ) : (stdAddChar (y ⬝ᵥ ofInt u) * Complex.exp (φ * Complex.I)).re = cosWave y φ u := by
    rw [show y ⬝ᵥ ofInt u = ((∑ i, (y i).val * u i : ℤ) : ZMod q) by simp [dotProduct], ZMod.stdAddChar_coe,
      ← Complex.exp_add, cosWave, ← Complex.exp_ofReal_mul_I_re]
    simp only [dotProduct, ofInt_apply, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 2
    push_cast
    ring
  have sum := hasSum_fold hp fun c => (stdAddChar (y ⬝ᵥ c) * Complex.exp (φ * Complex.I)).re
  simp only [real] at sum
  simp only [eq, Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul]
  exact sum.tsum_eq.symm.trans_le (h φ)

theorem summable_density_shift (hS : S.PosDef) (c : Fin n → ℝ) :
    Summable fun u : Fin n → ℤ => density S (ofInt u + c) :=
  (summable_weight hS.inv c).div_const _

/-- The Fourier coefficients of a shifted Gaussian. -/
theorem abs_tsum_density_mul_cosWave_le (hS : S.PosDef) (c : Fin n → ℝ) (y : Fin n → ZMod q) (φ : ℝ) :
    |∑' u, density S (ofInt u + c) * cosWave y φ u| ≤ classMass (((q : ℝ) ^ 2)⁻¹ • S) y := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  let t (i : Fin n) : ℝ := (y i).val / q
  have phase (u) : cos (2 * π * (t ⬝ᵥ (ofInt u + c)) + (φ - 2 * π * (t ⬝ᵥ c))) = cosWave y φ u := by
    rw [dotProduct_add, mul_add, add_add_sub_cancel, cosWave]
  have dual := poisson hS c t (φ - 2 * π * (t ⬝ᵥ c))
  simp only [phase] at dual
  have injective : Function.Injective fun (z : Fin n → ℤ) i => q * z i + (y i).val := fun _ _ h =>
    funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne q)) (add_right_cancel (congrFun h i))
  have part := tsum_comp_le_tsum_of_inj
    ((summable_weight_ofInt (hS.smul (show 0 < ((q : ℝ) ^ 2)⁻¹ by positivity))).ite (ofInt · = y))
    (fun _ => by split_ifs; exacts [(weight_pos _ _).le, le_rfl]) injective
  rw [dual.tsum_eq]
  refine ((summable_weight hS t).abs_tsum_le fun z => ?_).trans (le_of_eq_of_le (tsum_congr fun z => ?_) part)
  · rw [abs_mul, abs_of_pos (weight_pos _ _)]
    exact mul_le_of_le_one_right (weight_pos _ _).le (abs_cos_le_one _)
  · have scale : (ofInt fun i => q * z i + (y i).val) = (q : ℝ) • (ofInt z + t) := funext fun i => by
      simp only [ofInt_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, t]
      push_cast
      field_simp
    rw [Function.comp_apply, ite_eq_left (funext fun i => by simp), scale, weight, weight, quad_smul_left, quad_smul_right,
      inv_mul_cancel_left₀ (by positivity)]

end LatticeGap
