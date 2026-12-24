import LatticeGap.Gaussian.Projection
import LatticeGap.Gaussian.PoissonLine
/-!
# Poisson summation for a Gaussian on a lattice

The proof is by induction on the rank. Summing along the first basis vector, by the formula in one dimension, leaves a
Gaussian times a wave on the projected lattice.
-/
noncomputable section
namespace LatticeGap
open Matrix Real

namespace Projection
open Line
variable {n : ℕ}

theorem weight_cons {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) (a : ℝ) (x : Fin n → ℝ) :
    weight S (vecCons a x) = bell (S 0 0) (a + along S ⬝ᵥ x) * weight (rest S) x := by
  rw [weight, quad_cons hS, mul_add, exp_add, bell, weight]

theorem weight_inv_cons {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosDef) (b : ℝ) (y : Fin n → ℝ) :
    weight S⁻¹ (vecCons b y) = bell (S 0 0)⁻¹ b * weight (rest S)⁻¹ (y - b • along S) := by
  rw [weight, quad_inv_cons hS, mul_add, exp_add, bell, weight]

theorem ofInt_cons (k : ℤ) (u : Fin n → ℤ) : (ofInt (vecCons k u) : Fin (n + 1) → ℝ) = vecCons (k : ℝ) (ofInt u) :=
  funext (Fin.cases (by simp) (by simp))

theorem hasSum_cons {f : (Fin (n + 1) → ℤ) → ℝ} (hf : Summable f) :
    HasSum (fun k => ∑' u, f (vecCons k u)) (∑' u, f u) :=
  ((Fin.consEquiv fun _ => ℤ).summable_iff.2 hf).hasSum_rows.congr_value (Equiv.tsum_eq _ f)

private theorem tsum_cons_inside {f : (Fin (n + 1) → ℤ) → ℝ} (hf : Summable f) :
    ∑' u, f u = ∑' (u : Fin n → ℤ) (k : ℤ), f (vecCons k u) :=
  have pairs : Summable fun p : ℤ × (Fin n → ℤ) => f (vecCons p.1 p.2) := (Fin.consEquiv fun _ => ℤ).summable_iff.2 hf
  (hasSum_cons hf).tsum_eq.symm.trans (Summable.tsum_comm (f := fun k u => f (vecCons k u)) pairs).symm

private theorem summable_weight : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}, S.PosDef → ∀ c : Fin n → ℝ,
    Summable fun y : Fin n → ℤ => weight S (ofInt y + c)
  | 0, _, _, _ => .of_finite
  | n + 1, S, hS, c => by
    have pos : 0 < S 0 0 := hS.diag_pos
    rw [← cons_head_tail c, ← ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)).summable_iff]
    let shift (u : Fin n → ℤ) := vecHead c + along S ⬝ᵥ (ofInt u + vecTail c)
    have bounded (x : ℝ) : |∑' k : ℤ, bell (S 0 0) (k + x)| ≤ (∑' m : ℤ, bell (S 0 0)⁻¹ (m + 0)) / √(S 0 0) := by
      have h := Line.poisson pos x 0 0
      simp only [zero_mul, mul_zero, zero_add, cos_zero, mul_one] at h
      rw [h, abs_div, abs_of_nonneg (sqrt_nonneg _)]
      refine div_le_div_of_nonneg_right ((summable_bell (inv_pos.2 pos) 0).abs_tsum_le fun m => ?_) (sqrt_nonneg _)
      rw [abs_mul, abs_of_pos (bell_pos ..)]
      exact mul_le_of_le_one_right (bell_pos ..).le (abs_cos_le_one _)
    refine summable_prod_of_rows (fun _ => (weight_pos ..).le) (fun u => ?_)
      ((summable_weight (posDef_rest hS) (vecTail c)).mul_of_abs_le fun u => bounded (shift u))
    refine ((summable_bell pos (shift u)).hasSum.mul_left _).congr_fun fun k => ?_
    change weight S (ofInt (vecCons k u) + _) = _
    rw [ofInt_cons, cons_add_cons, weight_cons hS, add_assoc, mul_comm]

private theorem poisson : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}, S.PosDef → ∀ (c t : Fin n → ℝ) (φ : ℝ),
    ∑' u : Fin n → ℤ, weight S (ofInt u + c) * cos (2 * π * (t ⬝ᵥ (ofInt u + c)) + φ) =
      (∑' y : Fin n → ℤ, weight S⁻¹ (ofInt y + t) * cos (φ - 2 * π * (ofInt y ⬝ᵥ c))) / √S.det
  | 0, S, _, c, t, φ => by simp [weight, quad, dotProduct]
  | n + 1, S, hS, c, t, φ => by
    have pos : 0 < S 0 0 := hS.diag_pos
    have primal := (summable_weight hS c).mul_of_abs_le
      (g := fun u => cos (2 * π * (t ⬝ᵥ (ofInt u + c)) + φ)) fun _ => abs_cos_le_one _
    have dual := (summable_weight hS.inv t).mul_of_abs_le
      (g := fun y => cos (φ - 2 * π * (ofInt y ⬝ᵥ c))) fun _ => abs_cos_le_one _
    rw [tsum_cons_inside primal, ← (hasSum_cons dual).tsum_eq]
    clear primal dual
    obtain ⟨c₀, c, rfl⟩ : ∃ c₀ c', c = vecCons c₀ c' := ⟨_, _, (cons_head_tail c).symm⟩
    obtain ⟨t₀, t, rfl⟩ : ∃ t₀ t', t = vecCons t₀ t' := ⟨_, _, (cons_head_tail t).symm⟩
    simp only [ofInt_cons, cons_add_cons, weight_cons hS, weight_inv_cons hS, cons_dotProduct_cons]
    let half (m : ℤ) (u : Fin n → ℤ) := bell (S 0 0)⁻¹ (m + t₀) * weight (rest S) (ofInt u + c) *
      cos (2 * π * ((t - (m + t₀) • along S) ⬝ᵥ (ofInt u + c)) + (φ - 2 * π * (m * c₀)))
    have summable : Summable fun p : ℤ × (Fin n → ℤ) => half p.1 p.2 :=
      ((summable_bell (inv_pos.2 pos) t₀).hasSum.mul_real
        (summable_weight (posDef_rest hS) c).hasSum).summable.mul_of_abs_le fun _ => abs_cos_le_one _
    refine Eq.trans (b := (∑' u, ∑' m, half m u) / √(S 0 0)) ?_ ?_
    · rw [← tsum_div_const]
      refine tsum_congr fun u => ?_
      have line := congrArg (weight (rest S) (ofInt u + c) * ·) (Line.poisson pos (c₀ + along S ⬝ᵥ (ofInt u + c)) t₀
        (2 * π * ((t - t₀ • along S) ⬝ᵥ (ofInt u + c)) + φ))
      simp only [← mul_div_assoc, ← tsum_mul_left] at line
      refine (tsum_congr fun k => ?_).trans (line.trans (congrArg (· / _) (tsum_congr fun m => ?_))) <;>
        simp only [half, sub_dotProduct, smul_dotProduct, smul_eq_mul] <;> ring_nf
    · rw [Summable.tsum_comm (f := half) summable, det_eq hS, sqrt_mul pos.le, mul_comm √(S 0 0), ← div_div,
        ← tsum_div_const (a := √(rest S).det)]
      refine congrArg (· / _) (tsum_congr fun m => ?_)
      simp only [half, mul_assoc (bell _ _)]
      rw [tsum_mul_left, tsum_mul_left, poisson (posDef_rest hS), mul_div_assoc]
      simp only [add_sub_assoc, mul_add (2 * π), sub_sub]

end Projection

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
private theorem shift_reindex {n : ℕ} (e : Fin n ≃ ι) (y : ι → ℤ) (c : ι → ℝ) :
    (ofInt (y ∘ e) : Fin n → ℝ) + c ∘ e = ((ofInt y : ι → ℝ) + c) ∘ e := funext fun _ => by simp

omit [DecidableEq ι] in
private theorem weight_reindex {n : ℕ} (e : Fin n ≃ ι) (S : Matrix ι ι ℝ) (y : ι → ℤ) (c : ι → ℝ) :
    weight (S.submatrix e e) (ofInt (y ∘ e) + c ∘ e) = weight S (ofInt y + c) := by
  rw [shift_reindex, weight, weight, quad, quad, submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv]
  simp only [Function.comp_def, Equiv.apply_symm_apply]

theorem summable_weight (hS : S.PosDef) (c : ι → ℝ) : Summable fun y : ι → ℤ => weight S (ofInt y + c) :=
  let e := (Fintype.equivFin ι).symm
  ((e.symm.arrowCongr (.refl ℤ)).summable_iff.2 (Projection.summable_weight (hS.submatrix e.injective) (c ∘ e))).congr
    fun y => weight_reindex e S y c

/-- **Poisson summation,** for a shifted Gaussian times a wave. -/
theorem poisson (hS : S.PosDef) (c t : ι → ℝ) (φ : ℝ) :
    HasSum (fun u : ι → ℤ => density S (ofInt u + c) * cos (2 * π * (t ⬝ᵥ (ofInt u + c)) + φ))
      (∑' y : ι → ℤ, weight S (ofInt y + t) * cos (φ - 2 * π * (ofInt y ⬝ᵥ c))) := by
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ ι) := ⟨_, ⟨(Fintype.equivFin ι).symm⟩⟩
  have reindex (f : (Fin n → ℤ) → ℝ) : ∑' u, f u = ∑' u : ι → ℤ, f (u ∘ e) :=
    ((e.symm.arrowCongr (.refl ℤ)).tsum_eq f).symm
  have inverse : (S⁻¹.submatrix e e)⁻¹ = S.submatrix e e := by
    rw [inv_submatrix_equiv, nonsing_inv_nonsing_inv _ hS.isUnit_det]
  have dot₁ (u : ι → ℤ) : t ∘ e ⬝ᵥ (ofInt (u ∘ e) + c ∘ e) = t ⬝ᵥ (ofInt u + c) := by
    rw [shift_reindex, comp_equiv_dotProduct_comp_equiv]
  have dot₂ (y : ι → ℤ) : ofInt (y ∘ e) ⬝ᵥ c ∘ e = ofInt y ⬝ᵥ c := comp_equiv_dotProduct_comp_equiv (ofInt y) c e
  have h := Projection.poisson (hS.inv.submatrix e.injective) (c ∘ e) (t ∘ e) φ
  rw [reindex, reindex, inverse, det_submatrix_equiv_self, det_nonsing_inv, Ring.inverse_eq_inv, sqrt_inv,
    div_inv_eq_mul] at h
  simp only [weight_reindex, dot₁, dot₂] at h
  have sum := ((summable_weight hS.inv c).mul_of_abs_le
    (g := fun u => cos (2 * π * (t ⬝ᵥ (ofInt u + c)) + φ)) fun _ => abs_cos_le_one _).hasSum.div_const √S.det
  rw [h, mul_div_cancel_right₀ _ (sqrt_pos.2 hS.det_pos).ne'] at sum
  exact sum.congr_fun fun u => div_mul_eq_mul_div ..

end LatticeGap
