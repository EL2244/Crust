import Shared.Probability.Basic
import Shared.Probability.RandomLinear

/-!
# The sign of a symbol

Over `𝔽₂` the bias of a codeword is the mean of `(-1) ^ symbol`. Over a larger field the paper uses additive characters
and averages the rows over nonzero scalars. Here we average the character instead. The result is one real function,
which is `1` at zero and `-1 / (q - 1)` elsewhere, and which does everything that we need from a character.
-/

noncomputable section

namespace RandomShortening.Bias

open Classical Finset

variable {F α ι : Type} [Field F] [Finite F] {d : ℕ}

variable (F) in
theorem two_le_card : (2 : ℝ) ≤ Nat.card F := by exact_mod_cast Finite.one_lt_card (α := F)

variable (F) in
theorem inv_card_pow_le {m n : ℕ} (h : m ≤ n) : (Nat.card F : ℝ)⁻¹ ^ n ≤ 2⁻¹ ^ m :=
  (pow_le_pow_left₀ (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_anti₀ two_pos (two_le_card F)) n).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

/-- The mean of a nontrivial additive character over the nonzero multiples of `t`. -/
def sign (t : F) : ℝ := (Nat.card F * (if t = 0 then 1 else 0) - 1) / (Nat.card F - 1)

theorem sign_zero : sign (0 : F) = 1 := by
  rw [sign, ite_eq_left rfl, mul_one, div_self (by linarith [two_le_card F])]

omit [Finite F] in
theorem sign_mul_left {a : F} (ha : a ≠ 0) (t : F) : sign (a * t) = sign t := by simp [sign, ha]

theorem abs_sign_le_one (t : F) : |sign t| ≤ 1 := by
  have hq := two_le_card F
  have pos : (0 : ℝ) < Nat.card F - 1 := by linarith
  rw [sign, abs_div, abs_of_pos pos, div_le_one pos, abs_le]
  split_ifs <;> constructor <;> linarith

omit [Finite F] in
theorem ex_sign (μ : Law α) (X : α → F) :
    (μ.ex fun a => sign (X a)) = (Nat.card F * μ.pr (X · = 0) - 1) / (Nat.card F - 1) := by
  simp only [sign, Law.ex_div_const, Law.ex_sub, Law.ex_const_mul, Law.ex_const, μ.pr_eq]

theorem ex_unif_sign : (unif F).ex sign = 0 := by
  rw [ex_sign (unif F) fun t => t, ← Law.mass_def, mass_unif', mul_one_div, div_self (by linarith [two_le_card F]),
    sub_self, zero_div]

/-- Averaging over all linear forms detects the zero vector. -/
theorem ex_sign_dotProduct (x : Fin d → F) :
    ((unif (Fin d → F)).ex fun c => sign (c ⬝ᵥ x)) = if x = 0 then 1 else 0 := by
  have := Fintype.ofFinite F
  split_ifs with h
  · simp [h, sign_zero]
  · exact (ex_unif_comp (law_dotProduct_left h) sign).trans ex_unif_sign

/-! ## Signs multiply, on average over nonzero scalars -/

omit [Finite F] in
theorem nonzero_nonempty [Fintype F] : (univ.erase (0 : F)).Nonempty := ⟨1, by simp⟩

variable (F) in
/-- A uniform nonzero scalar. -/
def scalar : Law F :=
  letI := Fintype.ofFinite F
  unifOn (univ.erase 0) nonzero_nonempty

theorem ne_zero_of_mem_scalar {t : F} (h : t ∈ (scalar F).support) : t ≠ 0 := by simpa [scalar, support_unifOn] using h

theorem ex_sign_add_mul (x y : F) : ((scalar F).ex fun t => sign (x + t * y)) = sign x * sign y := by
  by_cases hy : y = 0
  · simp [hy, sign_zero]
  let _ := Fintype.ofFinite F
  have bij : Function.Bijective fun t => x + t * y :=
    Finite.injective_iff_bijective.1 fun s t h => mul_right_cancel₀ hy (add_left_cancel h)
  have total : ∑ t, sign (x + t * y) = 0 := by
    rw [sum_eq_card_mul_ex_unif, ex_unif_comp (law_bijective bij) sign, ex_unif_sign, mul_zero]
  have card : (#(univ.erase (0 : F)) : ℝ) = Nat.card F - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.card_eq_fintype_card]
    simp
  rw [scalar, ex_unifOn, sum_erase_eq_sub (mem_univ _), total, card, zero_mul, add_zero, sign.eq_1 y, ite_eq_right hy]
  ring

theorem ex_sign_sum [Finite ι] (S : Finset ι) (y : ι → F) :
    (((scalar F).iid ι).ex fun t => sign (∑ i ∈ S, t i * y i)) = ∏ i ∈ S, sign (y i) := by
  induction S using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert j S hj ih =>
    rw [Law.ex_pi_update _ j, prod_insert hj, ← ih, mul_comm, ← Law.ex_mul_const]
    refine Law.ex_congr _ fun t => (Law.ex_congr _ fun a => ?_).trans (ex_sign_add_mul _ _)
    rw [sum_insert hj, Function.update_self, add_comm,
      sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]]

end RandomShortening.Bias
