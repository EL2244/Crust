import RingLPN.Exact.Gap
import RingLPN.Ring.Dual

/-!
# On a random instance the gap is negligible

The gap has mean zero, and it does not change when a codeword or `Φ` is added. So its Fourier coefficients lie on the
nonzero words of the dual code. If each of these has a balanced component, the added monomials damp them all.
-/

noncomputable section
namespace RingLPN.Exact
open Complexity Finset Cube

section Cube
variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : (ι → F2) → ℝ}

/-- The frequencies of a function are orthogonal to its periods. -/
theorem dotProduct_eq_zero_of_period {ξ p : ι → F2} (h : coeffAt g ξ ≠ 0) (period : ∀ x, g (x + p) = g x) : ξ ⬝ᵥ p = 0 :=
  (F2.eq_zero_or_one _).resolve_right fun one => h <| by
    have shifted := coeffAt_comp_add g p ξ
    rw [funext period, one, bitSign_one] at shifted
    linarith

/-- Noise that damps every frequency of a function damps the function. -/
theorem ex_smooth_sq_le (ν : Law (ι → F2)) {θ : ℝ} (damps : ∀ ξ, coeffAt g ξ ≠ 0 → ν.bias ξ ^ 2 ≤ θ) :
    ((unif (ι → F2)).ex fun x => (ν.ex fun y => g (x + y)) ^ 2) ≤ θ * (unif (ι → F2)).ex fun x => g x ^ 2 := by
  rw [← parseval_coeffAt, ← parseval_coeffAt, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  simp only [coeffAt_ex, coeffAt_comp_add, Law.ex_mul_const, mul_pow]
  by_cases h : coeffAt g ξ = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_right (damps ξ h) (sq_nonneg _)

end Cube

variable {n ℓ : ℕ} [NeZero n] {ζ : ℝ}

/-- A string of `ℓ n` bits, cut into `ℓ` ring elements. -/
def blocks : (Fin ℓ × ZMod n → F2) ≃+ (Fin ℓ → R n) :=
  .mk' ((Equiv.curry ..).trans (.piCongrRight fun _ => R.ofTable)) fun _ _ => funext fun _ => R.ext fun _ => rfl

theorem dotProduct_blocks (ξ : Fin ℓ × ZMod n → F2) (x : Fin ℓ → R n) :
    ξ ⬝ᵥ blocks.symm x = ∑ i, (blocks ξ i).coeff ⬝ᵥ (x i).coeff := Fintype.sum_prod_type _

/-- Random monomials damp every character that has a balanced component. -/
theorem bias_monomialErrors_sq_le {t : Fin ℓ → ℕ} {ξ : Fin ℓ × ZMod n → F2} {i : Fin ℓ} (h : (blocks ξ i).Balanced ζ) :
    ((monomialErrors n t).map blocks.symm).bias ξ ^ 2 ≤ Real.exp (-(4 * ζ * t i)) := by
  have hn := cast_pos (n := n)
  have product : ((monomialErrors n t).map blocks.symm).bias ξ = ∏ i, bias (monomials n (t i)) (blocks ξ i).coeff := by
    simp only [Law.bias_map, dotProduct_blocks]
    exact piling_up _ univ fun i (x : R n) => (blocks ξ i).coeff ⬝ᵥ x.coeff
  have step : |1 - 2 * (blocks ξ i).weight / (n : ℝ)| ≤ Real.exp (-(2 * ζ)) := by
    have low := (le_div_iff₀ hn).2 h.1
    have high := (div_le_iff₀ hn).2 h.2
    rw [abs_le, mul_div_assoc]
    constructor <;> linarith [Real.add_one_le_exp (-(2 * ζ))]
  rw [product, ← prod_pow, ← mul_prod_erase _ _ (mem_univ i)]
  calc _ ≤ bias (monomials n (t i)) (blocks ξ i).coeff ^ 2 := mul_le_of_le_one_right (sq_nonneg _) <|
        prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ =>
          (sq_le_one_iff_abs_le_one _).2 (Law.abs_ex_le_const _ fun _ => (abs_bitSign _).le)
    _ ≤ (Real.exp (-(2 * ζ)) ^ t i) ^ 2 := by
        rw [bias_monomials, ← sq_abs, abs_pow]
        gcongr
        exact step
    _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; exact congrArg _ (by push_cast; ring)

/-- For multipliers that satisfy the conclusion of Lemma 8.3, adding `q` or more monomials to each sample wipes out the
gap at uniform right-hand sides. -/
theorem ex_smoothGap_sq_le (D : Distinguisher n ℓ) {a : Fin ℓ → R n} {t : Fin ℓ → ℕ} {q : ℕ} (hζ : 0 ≤ ζ)
    (many : ∀ i, q ≤ t i) (good : ∀ ξ, ξ ≠ 0 → InDual a ξ → ∃ i, (ξ i).Balanced ζ) :
    ((unif (Fin ℓ → R n)).ex fun b => smoothGap D t a b ^ 2) ≤ Real.exp (-(4 * ζ * q)) := by
  have uniform := law_bijective (blocks (n := n) (ℓ := ℓ)).bijective
  have smooth (x : Fin ℓ × ZMod n → F2) :
      smoothGap D t a (blocks x) = ((monomialErrors n t).map blocks.symm).ex fun y => gap D a (blocks (x + y)) := by
    simp only [smoothGap, Law.ex_map, map_add, AddEquiv.apply_symm_apply]
  rw [← ex_unif_comp uniform]
  simp only [smooth]
  refine (ex_smooth_sq_le (g := fun x => gap D a (blocks x)) ((monomialErrors n t).map blocks.symm) fun ξ hξ => ?_).trans
    (mul_le_of_le_one_right (Real.exp_pos _).le (Law.ex_le_const _ fun _ => (sq_le_one_iff_abs_le_one _).2 (abs_gap_le ..)))
  have orthogonal (p : Fin ℓ → R n) (period : ∀ b, gap D a (b + p) = gap D a b) :
      ∑ i, (blocks ξ i).coeff ⬝ᵥ (p i).coeff = 0 :=
    dotProduct_blocks ξ p ▸ dotProduct_eq_zero_of_period hξ fun x => by simpa using period (blocks x)
  have nonzero : blocks ξ ≠ 0 := fun zero => hξ <| by
    rw [blocks.map_eq_zero_iff.1 zero, coeffAt_zero, ex_unif_comp uniform, ex_gap]
  have even (i : Fin ℓ) : (blocks ξ i).parity = 0 := by
    have sum := orthogonal _ fun b => gap_add_Φ D a b fun i' => if i' = i then 1 else 0
    simp only [dotProduct, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, R.coeff_Φ, ← sum_mul] at sum
    simpa [R.parity] using sum
  obtain ⟨i, balanced⟩ := good _ nonzero ⟨even, fun s => orthogonal _ fun b => gap_add_codeword D a b s⟩
  exact (bias_monomialErrors_sq_le balanced).trans (by gcongr; exact many i)

/-- The second half of Proposition 8.4. -/
theorem meanSquare_random_le (D : Distinguisher n ℓ) (w : ℕ) (hζ : 0 ≤ ζ) :
    ((unif (Fin ℓ → R n)).ex fun a => (unif (Fin ℓ → R n)).ex (meanSquare D w a)) ≤ Real.exp (-(4 * ζ * (w / 4 : ℕ))) +
      (unif (Fin ℓ → R n)).pr fun a => ∃ ξ, ξ ≠ 0 ∧ InDual a ξ ∧ ∀ i, ¬ (ξ i).Balanced ζ := by
  refine Law.ex_le_add_pr _ (Real.exp_pos _).le (fun a => ?_) fun a good => ?_
  · exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
      (sq_le_one_iff_abs_le_one _).2 (Law.abs_ex_le_const _ fun _ => abs_gap_le ..)
  · simp only [not_exists, not_and, not_forall, not_not] at good
    exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun u => ex_smoothGap_sq_le D hζ (fun _ => Nat.le_add_right ..) good)

end RingLPN.Exact
