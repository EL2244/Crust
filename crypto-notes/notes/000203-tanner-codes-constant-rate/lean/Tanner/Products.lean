import Tanner.Line
import Tanner.LowDensity

/-!
# Good low-density codes with good products

Degrees add when codewords are multiplied. So products of `r` words of the code with local rate `ρ` lie in the code with
local rate `r ρ`, and inherit its distance. We take `ρ = 3 / h` with `h` large.
-/

noncomputable section

namespace Tanner
open Fintype Hypergraph LinearCode
open scoped MatrixGroups

/-- **Codewords can be multiplied.** -/
theorem codewords_multiply : CodewordsMultiply := by
  intro F Ω _ s r H d
  rw [prod_eq_span, Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  show (fun ω => ∏ p, f p ω) ∈ H.code (∑ p, d p)
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact mem_code.2 fun _ _ => mem_reedSolomon_succ.2 ⟨1, by simp, by simp⟩
  | insert p S hp ih =>
    simp only [Finset.prod_insert hp, Finset.sum_insert hp]
    exact mul_mem_code (hf p) ih

/-- **The parity checks are short.** -/
theorem short_parity_checks : ShortParityChecks := fun F _ _ s =>
  ⟨max (card F) (card (Fin s) * card F ^ 2), fun _ _ _ _ _ u _ =>
    isLowDensity_tannerCode _ _ fun i t => MulAction.injective (MulOpposite.op (u i t))⟩

/-- On the projective line too, the degrees of the factors add. -/
theorem projectiveLineCode_pow_le {F K : Type} [Field F] [Field K] [Algebra F K] {z : K} (hz : z ≠ 0) (h : ℕ)
    {d j k : ℕ} (hk : j * d < k) : projectiveLineCode F z h (d + 1) ^ j ≤ projectiveLineCode F z h k := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne_bot
  rw [projectiveLineCode_eq hz, projectiveLineCode_eq hz, ← Fin.prod_const]
  refine (codewords_multiply F _ 2 j _ _).trans (code_mono fun i => ?_)
  rw [Finset.sum_apply, Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul]
  omega

/-- **Products stay in the family.** -/
theorem products_on_projective_line : ProductsOnProjectiveLine := by
  intro F K _ _ _ _ _ h z hq hz generates ρ k r above hk one below
  have ρ_pos : 0 < ρ := lt_of_le_of_lt (by positivity) above
  have pos : (0 : ℝ) < k := hk ▸ mul_pos ρ_pos (Nat.cast_pos.2 card_pos)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.cast_pos.1 pos).ne'
  have inside := projectiveLineCode_pow_le (F := F) hz h (Nat.mul_lt_mul_of_pos_left d.lt_succ_self one)
  refine ⟨inside, (code_on_projective_line F K h z hq hz generates (r * ρ) (r * (d + 1))
    (above.trans_le (le_mul_of_one_le_left ρ_pos.le (Nat.one_le_cast.2 one))) below ?_).2.of_le inside le_rfl⟩
  rw [mul_assoc, hk, Nat.cast_mul]

/-- **Good low-density codes with good products.** -/
theorem good_products : GoodProducts := by
  classical
  intro r ε hε
  obtain ⟨h₀, large⟩ := exists_nat_gt (max (3 * (r + 1) : ℝ) ((6 * r + 8) / ε))
  refine ⟨h₀, fun h hh F _ _ hq => ?_⟩
  obtain ⟨room, close⟩ := max_lt_iff.1 (large.trans_le (Nat.cast_le.2 hh))
  have pos : (0 : ℝ) < h := lt_trans (by positivity) room
  have one_le : 1 ≤ h := Nat.cast_pos.1 pos
  obtain ⟨w, low⟩ := short_parity_checks F 2
  refine ⟨3 * h - 1 + 1, (1 / h) ^ 2, w, by positivity, fun K _ _ _ z hz generates => ?_⟩
  -- The bounds of Theorem 1.1 at the local rates `3 (k + 1) / h`.
  have bounds (k : ℕ) (hk : k ≤ r) := code_on_projective_line F K h z hq hz generates
    (3 * (k + 1) / h) (k * (3 * h) + (3 * h - 1 + 1))
    (div_lt_div_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) pos)
    ((div_le_one pos).2 (by linarith [(Nat.cast_le (α := ℝ)).2 hk]))
    (by rw [hq, Nat.sub_add_cancel (by omega)]; push_cast; field_simp)
  refine ⟨?_, by rw [projectiveLineCode_eq hz]; exact low _ _ _ _, fun j hj => ?_⟩
  · have rate := (bounds 0 r.zero_le).1
    rw [Nat.zero_mul, Nat.zero_add] at rate
    exact le_of_eq_of_le (by push_cast; ring) rate
  · refine (bounds r le_rfl).2.of_le (projectiveLineCode_pow_le hz h ?_) ?_
    · have := Nat.mul_le_mul hj (Nat.sub_le (3 * h) 1)
      omega
    · have loss : 2 * (3 * (r + 1) / h) + 2 / h < ε := by
        rw [← mul_div_assoc, ← add_div, div_lt_iff₀ pos]
        linarith [(div_lt_iff₀ hε).1 close]
      have : (0 : ℝ) ≤ 3 * (r + 1) / h * (3 * (r + 1) / h + 2 / h) := by positivity
      generalize (3 * (r + 1) / h : ℝ) = ρ, (2 / h : ℝ) = η at loss this
      linarith

end Tanner
