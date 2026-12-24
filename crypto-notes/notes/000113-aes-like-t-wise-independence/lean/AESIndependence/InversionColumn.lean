import AESIndependence.InversionColumn.Estimates
import AESIndependence.InversionColumn.Forms
import AESIndependence.InversionColumn.Remainder
import AESIndependence.InversionColumn.TwoWords

/-!
# A column with the S-box of AES

This is Section 12. By `TorusBound.mixes` (Lemma 12.1), three keys mix a column as soon as the scalings after the matrix
make an angle with the slow part of one inversion before it. To bound that angle, split the slow part in two.

* The part that the quadratic additions fix is nearly orthogonal to everything that the torus fixes (Lemma 12.3).
* On the remainder, the count of zeros shows that random additions have a large effect (Lemma 12.5). The matrix turns
  scalings into such additions (Lemma 12.6), so the torus shrinks the remainder.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv
open scoped RealInnerProductSpace

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {a t : ℕ} {p r s ω μ : ℝ}

local notation "q" => (Fintype.card F : ℝ)

/-! ## The bound on `μ₂` -/

/-- The two parts are orthogonal, so their bounds do better than add up. -/
private theorem add_parts_le {y z L : ℝ} (hω : 0 < ω) (hs : 0 ≤ s) (lengths : y ^ 2 + z ^ 2 ≤ L ^ 2)
    (hr : r ^ 2 ≤ ω ^ 2 * (y * L)) : (√s * z + r) * L ≤ (ω + s / ω) * L ^ 2 := by
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ, 0 ≤ σ ∧ σ ^ 2 = s := ⟨√s, Real.sqrt_nonneg s, Real.sq_sqrt hs⟩
  rw [Real.sqrt_sq hσ, add_div' _ _ _ hω.ne', div_mul_eq_mul_div, le_div_iff₀ hω]
  linarith [sq_nonneg (r - ω * L), sq_nonneg (ω * (y - L)), sq_nonneg (2 * σ * L - ω * z),
    mul_le_mul_of_nonneg_left lengths (sq_nonneg ω)]

private theorem norm_slowPart_le_of_parts {M : (Fin a → F) ≃+ (Fin a → F)} {o : Fin a} {ℓ : F ≃+ F}
    {g : TupleSpace (Fin a → F) t} (hq : 16 ≤ Fintype.card F) (hp : zeroChance q t ≤ p) (pos : 0 ≤ p) (hω : 0 < ω)
    (hs : 0 ≤ s) (hμ : ω + s / ω ≤ μ) (keys : (tuples _ t).Fixed (translations _) g)
    (fixed : (tuples _ t).Fixed (torus M) g)
    (quadratic : ‖(tuples _ t).avg (quadraticAdditions F o) g‖ ^ 2 ≤ s * ‖g‖ ^ 2)
    (remainder : ∀ L f, IsRemainder (tuples _ t) o ℓ p L f → ‖(tuples _ t).avg (torus M) f‖ ^ 2 ≤ ω ^ 2 * (‖f‖ * L)) :
    ‖slowPart ((tuples _ t).comp (onWord o ℓ)) g‖ ≤ μ * ‖g‖ := by
  have second := remainder _ _
    (isRemainder hq hp pos (OtherKeysFix.slowPart (ℓ := ℓ) fun v _ => keys _ (addKey_mem v)) rfl)
  generalize tuples (Fin a → F) t = ρ at fixed quadratic second ⊢
  have adjoint := inner_slowPart (ρ.comp (onWord o ℓ)) (slowPart (ρ.comp (onWord o ℓ)) g) g
  generalize slowPart (ρ.comp (onWord o ℓ)) g = f at adjoint second ⊢
  have short := pow_le_pow_left₀ (norm_nonneg _) (norm_slowPart_le (ρ.comp (onWord o ℓ)) f) 2
  generalize slowPart (ρ.comp (onWord o ℓ)) f = w at adjoint second short
  generalize quadraticAdditions F o = Z at quadratic second
  have first : ‖ρ.avg Z g‖ ≤ √s * ‖g‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rwa [mul_pow, Real.sq_sqrt hs])
  have split : ‖f‖ ^ 2 ≤ (√s * ‖ρ.avg Z w‖ + ‖ρ.avg (torus M) (w - ρ.avg Z w)‖) * ‖g‖ := calc
    _ = ⟪ρ.avg Z w, ρ.avg Z g⟫ + ⟪ρ.avg (torus M) (w - ρ.avg Z w), g⟫ := by
        rw [fixed.inner_avg, ← (ρ.isProjection Z).isSymmetric, ρ.avg_idem, inner_sub_left, add_sub_cancel, adjoint,
          real_inner_self_eq_norm_sq]
    _ ≤ _ := (add_le_add (real_inner_le_norm _ _) (real_inner_le_norm _ _)).trans
        (by linarith [mul_le_mul_of_nonneg_left first (norm_nonneg (ρ.avg Z w))])
  have parts := add_parts_le (z := ‖ρ.avg Z w‖) hω hs (by linarith [(ρ.isProjection Z).sq_norm_sub w]) second
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hμ (norm_nonneg g))
  obtain zero | nonzero := (norm_nonneg f).eq_or_lt
  · rw [← zero]; positivity
  · refine le_of_mul_le_mul_right ?_ (pow_pos nonzero 2)
    linarith [mul_le_mul_of_nonneg_right split nonzero.le, mul_le_mul_of_nonneg_right parts (norm_nonneg g)]

/-- **Lemma 12.7** for three or more words. The numbers `p` and `s` bound the paper's `p₁` and `s₂`. -/
theorem torusBound (ha : 3 ≤ a) (hq : 16 ≤ Fintype.card F) (p r ω s : ℝ) (pos : 0 ≤ p ∧ 0 ≤ r ∧ 0 < ω ∧ 0 ≤ s)
    (hp : zeroChance q t ≤ p) (hr : p + 6 / (q - 2) ≤ r ^ 2) (hω : gaussError q a + r ≤ ω ^ 2)
    (hs : a + 1 ≤ q → (q / (q - 1)) ^ a * formBound q ≤ s) (hμ : ω + s / ω ≤ μ) : TorusBound F a t μ := by
  intro M linear mds o ℓ g ρ keys fixed bias
  have large : 16 ≤ q := mod_cast hq
  refine norm_slowPart_le_of_parts hq hp pos.1 pos.2.2.1 pos.2.2.2 hμ keys fixed ?quadratic fun L f hf => ?remainder
  case quadratic => calc
    _ ≤ _ := sq_norm_avg_quadratic_le_ex ρ linear mds o fixed
    _ ≤ (q / (q - 1)) ^ a * (formBound q * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left
        (ex_sq_norm_avg_quadratic_le ha (by omega) o ρ bias) (pow_nonneg (div_nonneg (by linarith) (by linarith)) a)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hs (mod_cast lt_card_of_mds mds linear (by omega))) (sq_nonneg _)
  case remainder =>
    exact (hf.sq_norm_avg_le linear mds ha (by linarith) pos.1 pos.2.1 hr).trans
      (mul_le_mul_of_nonneg_right hω (mul_nonneg (norm_nonneg f) ((norm_nonneg f).trans hf.short)))

/-! ## The rows of the table in Section 12.5 -/

/-- Two large words. -/
theorem torusBound_two_words (hq : 2 ^ 28 ≤ Fintype.card F) (t : ℕ) : TorusBound F 2 t 0.9575 := by
  intro M linear mds o ℓ g ρ keys fixed bias
  have large : 2 ^ 28 ≤ q := mod_cast hq
  have small₁ : 1 / (2 * q) ≤ 0.001 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have small₂ : 2 / (q - 1) ≤ 0.001 := (div_le_iff₀ (by linarith)).2 (by linarith)
  refine norm_slowPart_le_of_parts (p := 0.501) (ω := 0.925) (s := 0.03) (by omega) (min_le_of_right_le (by linarith))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) keys fixed
    (sq_norm_avg_quadratic_le_of_two hq linear mds o fixed bias) fun L f hf => ?_
  exact (hf.sq_norm_avg_le_of_two linear mds rfl (r := 0.71) (by norm_num) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (norm_nonneg f) ((norm_nonneg f).trans hf.short)))

/-- Three or more words of at least ten bits. -/
theorem torusBound_large_words (ha : 3 ≤ a) (hq : 1024 ≤ Fintype.card F) (t : ℕ) : TorusBound F a t 0.8756 := by
  have large : 1024 ≤ q := mod_cast hq
  have small₁ : 1 / (2 * q) ≤ 0.0005 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have small₂ : 6 / (q - 2) ≤ 0.005871 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have gauss : gaussError q a ≤ 1.004 * (1 / 32) := gaussError_le (by linarith) (by norm_num) (by linarith)
  exact torusBound ha (by omega) 0.5005 0.7116 0.862 0.01172 (by norm_num) (min_le_of_right_le (by linarith))
    (by linarith) (by linarith)
    (fun h => (formBound_le (by linarith) h).trans ((div_le_iff₀ (by linarith)).2 (by linarith))) (by norm_num)

private theorem torusBound_four_bytes (hq : Fintype.card F = 256) (p r ω : ℝ) (hp : zeroChance 256 t ≤ p)
    (numbers : 0 ≤ p ∧ 0 ≤ r ∧ 0 < ω ∧ p + 6 / (256 - 2) ≤ r ^ 2 ∧ 0.003953 + r ≤ ω ^ 2 ∧ ω + 0.0168 / ω ≤ μ) :
    TorusBound F 4 t μ := by
  obtain ⟨p₀, r₀, ω₀, hr, hω, hμ⟩ := numbers
  have bound := torusBound (F := F) (a := 4) (t := t) (μ := μ) (by norm_num) (by omega) p r ω 0.0168
  rw [hq, Nat.cast_ofNat] at bound
  exact bound ⟨p₀, r₀, ω₀, by norm_num⟩ hp hr (by linarith [gaussError_byte]) (fun _ => formBound_byte) hμ

/-- Four bytes, and any number of inputs. -/
theorem torusBound_bytes (hq : Fintype.card F = 256) (t : ℕ) : TorusBound F 4 t 0.874 :=
  torusBound_four_bytes hq _ 0.725 0.8538 (min_le_right _ _) (by norm_num)

/-- Four bytes, and at most sixteen inputs. -/
theorem torusBound_bytes_sixteen (hq : Fintype.card F = 256) (ht : t ≤ 16) : TorusBound F 4 t 0.644 :=
  have ht : (t : ℝ) ≤ 16 := mod_cast ht
  torusBound_four_bytes hq (30 / 256) 0.37525 0.6158 (min_le_of_left_le (by linarith)) (by norm_num)

/-- Four bytes, and at most four inputs. -/
theorem torusBound_bytes_four (hq : Fintype.card F = 256) (ht : t ≤ 4) : TorusBound F 4 t 0.506 :=
  have ht : (t : ℝ) ≤ 4 := mod_cast ht
  torusBound_four_bytes hq (6 / 256) 0.21694 0.47 (min_le_of_left_le (by linarith)) (by norm_num)

/-- With few inputs, `μ₂` is of the order of the fourth root of `t / q`. This is for Theorem 7.6(b). -/
theorem torusBound_few_inputs (ha : 3 ≤ a) (ht : 2 ≤ t) {τ : ℝ} (pos : 0 < τ) (small : τ ≤ 1 / 4)
    (few : t ≤ τ ^ 4 * Fintype.card F) : TorusBound F a t (2 * τ) := by
  have ht : (2 : ℝ) ≤ t := mod_cast ht
  have tiny := pow_le_pow_left₀ pos.le small
  have large : 512 ≤ q := by linarith [mul_le_mul_of_nonneg_right (tiny 4) (Nat.cast_nonneg (Fintype.card F))]
  have q₀ : 0 < q := by linarith
  have gauss : gaussError q a ≤ 1.004 * (0.71 * τ ^ 2) := gaussError_le large (by positivity) (by linarith)
  have rare : 6 / (q - 2) ≤ 6.03 / q := (div_le_div_iff₀ (by linarith) q₀).2 (by linarith)
  refine torusBound ha (mod_cast (by linarith : 16 ≤ q)) ((2 * t - 2) / q) (2.01 * τ ^ 2) (1.66 * τ) (6.5 * τ ^ 4)
    ⟨div_nonneg (by linarith) q₀.le, by positivity, by positivity, by positivity⟩ (min_le_left _ _) ?_
    (by linarith [sq_nonneg τ]) (fun h => (formBound_le large h).trans ((div_le_iff₀ q₀).2 (by linarith))) ?_
  · refine (add_le_add le_rfl rare).trans ?_
    rw [← add_div, div_le_iff₀ q₀]
    linarith
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (tiny 2) (sq_nonneg τ), sq_nonneg τ]

end AESIndependence.InversionColumn
