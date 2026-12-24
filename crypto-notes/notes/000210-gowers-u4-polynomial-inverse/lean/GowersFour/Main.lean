import GowersFour.Statements
import GowersFour.InverseU4
import GowersFour.CubicTest
/-!
# The theorems as the paper states them

The proofs work with bounds of the form `p ^ (-r)`, with probabilities, with linear maps and with polynomial functions.
Here we return to powers of `δ`, to counts, to matrices and to polynomials.
-/

noncomputable section

open Law

namespace GowersFour

theorem rankLinearityTest : RankLinearityTest := fun _ _ _ _ _ => linearity_test

theorem worstCaseLinearityTest : WorstCaseLinearityTest := fun _ _ _ _ _ _ φ => linearity_test_worst_case φ

theorem rankFreimanRuzsa : RankFreimanRuzsa := by
  refine fun p _ => ⟨rankConstant p, fun n l m r A φ hr many => ?_⟩
  have same (M : Matrix (Fin l) (Fin m) (ZMod p)) : M.rank = rank M.toLin' := rfl
  obtain ⟨L, M, fit⟩ := rank_freiman_ruzsa (A := A) (φ := fun a => (φ a).toLin') hr <| by
    refine (large_pr_iff _ _).2 (le_of_eq_of_le (congrArg _ ?_) (many.trans (Nat.cast_le.2 <|
      Set.ncard_le_ncard_of_injOn (fun (a₁, a₂, _, a₄) => (a₄, a₁ - a₄, a₂ - a₄)) ?_ ?_ (Set.toFinite _))))
    · simp only [Module.finrank_prod, Module.finrank_fin_fun, Nat.cast_add]
      ring
    · rintro ⟨a₁, a₂, a₃, a₄⟩ ⟨mem, sum, small⟩
      simp only [same, map_add, map_sub] at small
      simpa only [Set.mem_ofPred_eq, add_sub_cancel, ← add_sub_assoc a₁, sum, add_sub_cancel_right] using ⟨mem, small⟩
    · rintro ⟨a₁, a₂, a₃, a₄⟩ ⟨-, sum, -⟩ ⟨b₁, b₂, b₃, b₄⟩ ⟨-, sum', -⟩ e
      obtain rfl : a₄ = b₄ := congrArg (·.1) e
      obtain ⟨rfl, rfl⟩ : a₁ = b₁ ∧ a₂ = b₂ := by simpa using e
      rw [add_right_cancel (sum.symm.trans sum')]
  refine ⟨Matrix.toLin'.symm.toLinearMap ∘ₗ L, Matrix.toLin'.symm M, ?_⟩
  simpa only [large_pr_iff, Module.finrank_fin_fun, same, map_add, map_sub, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using fit

theorem inverseTheoremOdd : InverseTheoremOdd := by
  intro p _ odd
  obtain ⟨C, inverse⟩ := inverse_U4_odd p odd
  obtain ⟨k, scale⟩ := exists_exponent p C
  refine ⟨k, fun n δ f pos small hf h => ?_⟩
  obtain ⟨r, hr, large, back⟩ := scale pos small
  obtain ⟨_, ⟨P, cubic, values⟩, correlates⟩ := inverse hf hr (large.trans h)
  exact ⟨P, cubic, by simpa only [values] using back correlates⟩

theorem inverseTheoremTwo : InverseTheoremTwo := by
  obtain ⟨C, inverse⟩ := inverse_U4_two
  obtain ⟨k, scale⟩ := exists_exponent 2 C
  refine ⟨k, fun n δ f pos small hf h => ?_⟩
  obtain ⟨r, hr, large, back⟩ := scale pos small
  obtain ⟨P, cubic, correlates⟩ := inverse hf hr (large.trans h)
  exact ⟨fun x => ZMod.toAddCircle (P x), fun a b c d x => by simp only [fwdDiff_comp, cubic, map_zero], back correlates⟩

theorem cubicTest : CubicTest := by
  intro p _ odd
  have p0 := prime_pos (p := p)
  obtain ⟨C, inverse⟩ := inverseTheoremOdd p odd
  -- Since `ε ≤ 1 - 1/p`, a further power of `ε` pays for the constant factors.
  obtain ⟨k, pays⟩ :=
    exists_pow_lt_of_lt_one (x := (1 / (2 ^ C * p) : ℝ)) (by positivity) (sub_lt_self 1 (one_div_pos.2 p0))
  refine ⟨C + k, fun n ε F pos passes => ?_⟩
  simp only [dens_eq_pr] at passes ⊢
  have le_one : 1 / p + ε ≤ 1 := by
    grw [passes, pr_le_one]
    simp only [Fintype.expect_const, le_refl]
  obtain ⟨t, ne, large⟩ := exists_large_norm_of_test pos passes
  obtain ⟨P, cubic, correlates⟩ := inverse n (ε / 2) _ (half_pos pos) (by linarith [one_div_pos.2 p0]) (oneBounded_phase _)
    ((half_le_self pos.le).trans large)
  obtain ⟨c, agrees⟩ := exists_agreement (fun x => t * F x) (P.eval ·)
  refine ⟨t⁻¹ • (P + .C c), by grw [MvPolynomial.totalDegree_smul_le, MvPolynomial.totalDegree_add]; simpa, ?_⟩
  simp only [MvPolynomial.smul_eval, map_add, MvPolynomial.eval_C, eq_inv_mul_iff_mul_eq₀ ne]
  refine le_trans (add_le_add le_rfl ?_) agrees
  calc ε ^ (C + k) ≤ ε ^ C * (1 / (2 ^ C * p)) := (pow_add _ _ _).trans_le <| mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ pos.le (by linarith) k).trans pays.le) (pow_nonneg pos.le C)
    _ = (ε / 2) ^ C / p := by rw [div_pow, div_div, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right correlates p0.le

open BigOperators Finset in
/-- The test for `p = 2`: an advantage `ε` forces correlation `ε ^ C` with a non-classical cubic. -/
theorem cubicTest_two : ∃ C : ℕ, ∀ (n : ℕ) (ε : ℝ) (F : (Fin n → ZMod 2) → ZMod 2),
    0 < ε → 1 / 2 + ε ≤ 𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, (dens {x | ∂ d (∂ c (∂ b (∂ a F))) x = 0} : ℝ) →
      ∃ P : (Fin n → ZMod 2) → UnitAddCircle, IsNonclassicalCubic P ∧
        ε ^ C ≤ correlation (fun x => ω (F x)) fun x => (P x).toCircle := by
  obtain ⟨C, inverse⟩ := inverseTheoremTwo
  refine ⟨C, fun n ε F pos passes => ?_⟩
  simp only [dens_eq_pr] at passes
  have le_one : 1 / 2 + ε ≤ 1 := by
    grw [passes, pr_le_one]
    simp only [Fintype.expect_const, le_refl]
  obtain ⟨t, ne, large⟩ := exists_large_norm_of_test (p := 2) pos (by exact_mod_cast passes)
  obtain rfl : t = 1 := by clear large; revert t; decide
  exact inverse n ε _ pos (by linarith) (oneBounded_phase _) (by simpa only [one_mul] using large)

/-- **Theorem 5.3** as the paper states it. -/
theorem inverseTheoremU3 (p : ℕ) [Fact p.Prime] : ∃ C : ℕ, ∀ (n : ℕ) (δ : ℝ) (f : (Fin n → ZMod p) → ℂ),
    0 < δ → δ ≤ 1 / 2 → OneBounded f → δ ≤ gowersNorm 3 f →
      ∃ Q : MvPolynomial (Fin n) (ZMod p), Q.totalDegree ≤ 2 ∧ δ ^ C ≤ correlation f fun x => ω (Q.eval x) := by
  obtain ⟨C, -, inverse⟩ := inverse_U3 p
  obtain ⟨k, scale⟩ := exists_exponent p C
  refine ⟨k, fun n δ f pos small hf h => ?_⟩
  obtain ⟨r, hr, large, back⟩ := scale pos small
  obtain ⟨_, ⟨Q, quadratic, values⟩, correlates⟩ := inverse hf hr (large.trans h)
  exact ⟨Q, quadratic, by simpa only [values] using back correlates⟩

end GowersFour
