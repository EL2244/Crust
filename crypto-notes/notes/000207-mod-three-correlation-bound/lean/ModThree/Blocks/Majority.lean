import ModThree.Blocks.Sums
import ModThree.Background.Middle

/-! # Majority and parity have `r(f)` close to `1 / 2`, and an XOR of majorities is hard -/

noncomputable section

namespace ModThree

open Finset Module Real

variable {ι K : Type} [Fintype ι] [Field K] {ℓ : ℕ}

/-- On `B = 2ℓ + 1` bits, if every function is `u + fv` with `u` and `v` of degree at most `ℓ`, then
`r(f) ≥ 1/2 - 0.8 D / √B`. -/
theorem le_gain {f : (ι → Bool) → Bool} (odd : Fintype.card ι = 2 * ℓ + 1) (spans : G K 0 f ℓ = ⊤) (D : ℕ) :
    1 / 2 - 0.8 * D / √(Fintype.card ι) ≤ gain K D f := by
  classical
  have all : finrank K ((ι → Bool) → K) = 2 ^ Fintype.card ι := by simp
  refine le_ciSup_of_le ⟨1, Set.forall_mem_range.2 fun t => div_le_one_of_le₀ ((sub_le_self _ (Nat.cast_nonneg _)).trans
    (by exact_mod_cast (Submodule.finrank_le _).trans all.le)) (by positivity)⟩ ((ℓ + D : ℕ) : ℤ) ?_
  have top : G K D f (ℓ + D : ℕ) = ⊤ :=
    eq_top_iff.2 (spans.ge.trans (sup_le_sup (V_mono (by omega)) (Submodule.map_mono (V_mono (by omega)))))
  have thin : D * middle ℓ ≤ 0.8 * D / √(Fintype.card ι) := mul_middle_le (by rw [odd]; positivity) <| by
    rw [odd, div_pow, sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg (D : ℝ), mul_nonneg (sq_nonneg (D : ℝ)) ℓ.cast_nonneg]
  rw [top, finrank_top, all, V_natCast, finrank_lowDegreeIn_cubePoint]
  refine (sub_le_sub_left thin _).trans ((le_div_iff₀ (by positivity)).2 ?_)
  rw [odd, Nat.cast_pow, Nat.cast_ofNat]
  linarith [sum_choose_le ℓ D]

/-- On a Hamming ball of radius `ℓ`, every function agrees with one of degree at most `ℓ`: drop its other monomials. -/
theorem exists_agree_on_ball (g : (ι → Bool) → K) (ℓ : ℕ) :
    ∃ u : (ι → Bool) → K, HasCubeDegreeLE u ℓ ∧ ∀ x, weight x ≤ ℓ → g x = u x := by
  classical
  refine ⟨_, hasCubeDegreeLE_iff_exists_sum.2 ⟨(monomialBasis ι K).repr g, fun _ => rfl⟩, fun x light => ?_⟩
  rw [← congrFun ((monomialBasis ι K).sum_repr g) x, Finset.sum_apply, sum_filter_of_ne fun S _ ne => ?_]
  · simp only [monomialBasis_apply]; rfl
  · refine le_trans (card_le_card fun i hi => ?_) (weight_eq_card x ▸ light)
    simpa [cubePoint] using prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi

/-- Majority has `r(f) ≥ 1/2 - 0.8 D / √B`, since it cuts the cube into two Hamming balls of radius `ℓ`. -/
theorem le_gain_majority (odd : Odd (Fintype.card ι)) (D : ℕ) :
    1 / 2 - 0.8 * D / √(Fintype.card ι) ≤ gain K D (majority (ι := ι)) := by
  obtain ⟨ℓ, odd⟩ := odd
  refine le_gain odd (eq_top_iff.2 fun g _ => mem_G.2 ?_) D
  obtain ⟨u, hu, light⟩ := exists_agree_on_ball g ℓ
  obtain ⟨v, hv, heavy⟩ := exists_agree_on_ball (fun x => g fun i => !x i) ℓ
  replace hv : HasCubeDegreeLE (fun x : ι → Bool => v fun i => !x i) ℓ :=
    hv.comp_affine fun i => hasCubeDegreeLE_comp_apply (fun b => bit !b) i
  simp only [Nat.cast_zero, sub_zero, V_natCast]
  refine ⟨u, hu, _, hv.sub hu, fun x => ?_⟩
  have total : weight x + weight (fun i => !x i) = 2 * ℓ + 1 := by
    simpa [weight_eq_card, odd] using card_filter_add_card_filter_not (s := univ) fun i => x i = true
  by_cases h : 2 * ℓ + 1 < 2 * weight x
  · simpa [majority, odd, h] using heavy (fun i => !x i) (by omega)
  · simpa [majority, odd, h] using light x (by omega)

/-- So does parity if `2 ≠ 0`, since a monomial `y^S` of high degree is `(1 - 2f) y^S̄`. -/
theorem le_gain_parity (two : (2 : K) ≠ 0) (odd : Odd (Fintype.card ι)) (D : ℕ) :
    1 / 2 - 0.8 * D / √(Fintype.card ι) ≤ gain K D (parity (ι := ι)) := by
  classical
  obtain ⟨ℓ, odd⟩ := odd
  refine le_gain odd (eq_top_of_signMonomial_mem two fun S => mem_G.2 ?_) D
  simp only [Nat.cast_zero, sub_zero, V_natCast]
  by_cases small : #S ≤ ℓ
  · exact ⟨_, (degree_signMonomial S).mono small, 0, zero_mem _, by simp⟩
  · have low := (degree_signMonomial (K := K) Sᶜ).mono (e := ℓ) (by rw [card_compl]; omega)
    exact ⟨_, low, _, low.const_mul (-2), fun x => by rw [signMonomial_eq_compl, sign_eq]; ring⟩

/-- An XOR of majorities is hard, by the case `p = 2` of Theorem 5.1 and the bound on `r(f)` for majority. -/
theorem xor_of_majorities : XorOfMajorities := fun d k B P odd hP => by
  have bound := norm_character_blocks_le (p := 2) (β := fun _ : Fin k => Fin B) (fun _ => majority) (fun _ => one_ne_zero)
    (fun _ => le_gain_majority (by simpa using odd) (d + 1)) (degree_rename hP fun s => ⟨s.1, s.2⟩)
  simp only [stdAddChar_two, ← Complex.ofReal_expect, Complex.norm_real, norm_eq_abs, one_mul] at bound
  simp only [neg_one_pow_val]
  rw [← Fintype.expect_equiv ((Equiv.sigmaEquivProd (Fin k) (Fin B)).arrowCongr (.refl Bool)) _ _ fun _ => rfl]
  refine bound.trans_eq ?_
  norm_num [decay]
  ring_nf

end ModThree
