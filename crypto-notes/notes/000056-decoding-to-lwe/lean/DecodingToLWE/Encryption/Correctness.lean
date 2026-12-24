import DecodingToLWE.Definitions.Problems
import DecodingToLWE.Gaussians.Tails

/-! # Decryption is correct (Theorem 12.4)

The terms with the matrix A cancel in decryption, and what is left of the noise is a sum of only 2 w Gaussian errors, because
both secrets have weight w. A bit is read correctly unless this sum reaches a quarter of the modulus. -/

noncomputable section
namespace DecodingToLWE.Scheme
open Complexity Cryptography Matrix Real
variable {q n w l : ℕ} [NeZero q] {σ : ℝ}

/-- An error below q / 4 does not change the bit that is read. -/
theorem reads_bit (even : 2 ∣ q) (μ : F2) {E : ℤ} (small : 4 * |E| < q) {r : ℕ}
    (value : r = ((E : ZMod q) + (q / 2 * μ.val : ℕ)).val) : (if 4 * r < q ∨ 3 * q < 4 * r then 0 else 1) = μ := by
  have upper := le_abs_self E
  have lower := neg_abs_le E
  have least (z : ℤ) (same : (E : ZMod q) + (q / 2 * μ.val : ℕ) = z) (nonneg : 0 ≤ z) (lt : z < q) : (r : ℤ) = z := by
    rw [value, same, ZMod.val_intCast, Int.emod_eq_of_lt nonneg lt]
  rcases (by decide : ∀ μ : F2, μ = 0 ∧ μ.val = 0 ∨ μ = 1 ∧ μ.val = 1) μ with ⟨bit, val⟩ | ⟨bit, val⟩
  · refine (ite_eq_left ?_).trans bit.symm
    rcases le_or_gt 0 E with sign | sign
    · have := least E (by simp [val]) sign (by omega); omega
    · have := least (E + q) (by simp [val]) (by omega) (by omega); omega
  · have := least (E + (q / 2 : ℕ)) (by rw [val, mul_one, Int.cast_add, Int.cast_natCast]) (by omega) (by omega)
    exact (ite_eq_right (by omega)).trans bit.symm

/-- What the receiver computes is the encoded bit `b` plus the noise e·x' - e'·x. -/
theorem matrix_cancels {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (x x' e e' : Fin n → R) (b : R) :
    (A *ᵥ x + e) ⬝ᵥ x' + b - x ⬝ᵥ (Aᵀ *ᵥ x' + e') = e ⬝ᵥ x' - e' ⬝ᵥ x + b := by
  rw [add_dotProduct, dotProduct_add, dotProduct_mulVec x, vecMul_transpose, dotProduct_comm x e']; ring

/-- For secrets of weight `w`, that noise rarely reaches q / 4. -/
theorem noise_small (pos : 0 < w) (hσ : 0 < σ) {T T' : Finset (Fin n)} (size : T.card = w) (size' : T'.card = w) :
    let χ := (discreteGaussianMod q σ).iid (Fin n)
    (χ.ex fun e => χ.pr fun e' => ∀ z : ℤ, (z : ZMod q) = ∑ j ∈ T', e j - ∑ j ∈ T, e' j → (q : ℝ) / 4 ≤ |(z : ℝ)|)
      ≤ 2 * exp (-((q : ℝ) ^ 2 / (64 * w * σ ^ 2))) := by
  have gaussian := subGaussian_discreteGaussianMod (q := q) hσ
  have both := (gaussian.sum T').sub (gaussian.sum T)
  rw [size, size'] at both
  refine (both.tail (y := q / 4) (by positivity) (by positivity)).trans_eq (congrArg (2 * exp ·) ?_)
  rw [neg_div, neg_inj, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **Correctness,** for secrets that are indicators of `w` positions and messages that may depend on the keys. -/
theorem correct (even : 2 ∣ q) (pos : 0 < w) (hσ : 0 < σ)
    (sparse : ∀ x ∈ (regular (ZMod q) n w).support, ∃ T : Finset (Fin n), T.card = w ∧ x = fun j => if j ∈ T then 1 else 0)
    (message : _ → Str l) : ((scheme q n w l σ).gen.ex fun keys => (scheme q n w l σ).error keys (message keys)) ≤
      l * (2 * exp (-((q : ℝ) ^ 2 / (64 * w * σ ^ 2)))) := by
  let χ := (discreteGaussianMod q σ).iid (Fin n)
  -- Fix the matrix and the secrets of both parties, so that only the errors are random.
  refine (unif _).ex_le_const fun A => ((regular (ZMod q) n w).iid (Fin l)).ex_le_const_support fun x hx => ?_
  let μ (e : Fin l → Fin n → ZMod q) := message ((A, fun i => A *ᵥ x i + e i), x)
  let wrong (x' : Fin n → ZMod q) (e : (Fin l → Fin n → ZMod q) × (Fin n → ZMod q)) : Prop :=
    (scheme q n w l σ).dec x (Aᵀ *ᵥ x' + e.2, fun i => (A *ᵥ x i + e.1 i) ⬝ᵥ x' + (q / 2 * (μ e.1 i).val : ℕ)) ≠ some (μ e.1)
  refine ((χ.iid (Fin l)).ex_comm (regular _ n w) fun e x' => χ.pr fun e' => wrong x' (e, e')).trans_le
    (Law.ex_le_const_support _ fun x' hx' => ?_)
  choose T size indicator using fun i => sparse _ (Law.mem_support_pi.1 hx i)
  obtain ⟨T', size', indicator'⟩ := sparse x' hx'
  -- If the message is misread, then the noise is large in one of its `l` bits.
  let large (i : Fin l) (e e' : Fin n → ZMod q) : Prop :=
    ∀ z : ℤ, (z : ZMod q) = ∑ j ∈ T', e j - ∑ j ∈ T i, e' j → (q : ℝ) / 4 ≤ |(z : ℝ)|
  have blame (e) (h : wrong x' e) : ∃ i, large i (e.1 i) e.2 := by
    obtain ⟨i, misread⟩ := Function.ne_iff.1 (mt (congrArg some) h)
    refine ⟨i, fun z same => le_of_not_gt fun small => misread (reads_bit (E := z) even (μ e.1 i) ?_ ?_)⟩
    · have : 4 * |(z : ℝ)| < q := by linarith
      exact_mod_cast this
    · refine congrArg ZMod.val ((matrix_cancels A (x i) x' (e.1 i) e.2 _).trans ?_)
      rw [same, indicator i, indicator']
      simp [dotProduct]
  calc ((χ.iid (Fin l)).prod χ).pr (wrong x')
      ≤ ((χ.iid (Fin l)).prod χ).pr fun e => ∃ i, large i (e.1 i) e.2 := Law.pr_mono _ blame
    _ ≤ _ := Law.pr_exists_le_card_mul_const _ fun i =>
      (Law.ex_pi_apply (fun _ => χ) i fun e => χ.pr (large i e)).trans_le (noise_small pos hσ (size i) size')
    _ = _ := by rw [Fintype.card_fin]

end DecodingToLWE.Scheme
