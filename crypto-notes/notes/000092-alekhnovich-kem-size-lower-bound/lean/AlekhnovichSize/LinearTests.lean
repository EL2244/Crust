import AlekhnovichSize.Statements
import Shared.Probability.Fourier.Bias
import Shared.Probability.Concentration.Jensen
import Shared.LinearAlgebra.Subspaces
import Shared.Complexity.Math.F2

/-!
# Linear tests force the square for every code (Appendix C)

A sum of several secret keys still decrypts weakly, although its public key is nearly uniform.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cube Finset Matrix Real

namespace LinearTests
variable {n r : ℕ}

/-- The sum of `m` independent samples. -/
def sumOf (P : Law (Str n)) (m : ℕ) : Law (Str n) := (P.iid (Fin m)).map fun e => ∑ i, e i

theorem bias_sumOf (P : Law (Str n)) (m : ℕ) (a : Str n) : (sumOf P m).bias a = P.bias a ^ m := by
  rw [sumOf, Law.bias_sum]
  simp

/-- The mean square bias of the noise, seen from the sender's side. -/
theorem ex_bias_sq (P Q : Law (Str n)) : (P.ex fun e => Q.bias e ^ 2) = (Q.prod Q).ex fun f => P.bias (f.1 + f.2) := by
  simp only [Law.bias, sq, ← Law.ex_prod_mul, Law.ex_comm P (Q.prod Q), add_dotProduct, bitSign_add]
  simp only [dotProduct_comm]

/-- A sum of `2j` secret keys still decrypts weakly. -/
theorem sum_decrypts (P Q : Law (Str n)) (j : ℕ) :
    (P.ex fun e => Q.bias e ^ 2) ^ (2 * j) ≤ (sumOf P (2 * j)).ex fun x => Q.bias x ^ 2 := by
  simp only [ex_bias_sq, bias_sumOf]
  exact Law.jensen_even_pow _ _ (even_two_mul j)

/-- If the parity checks of `C` have bias at most `β` under `X`, then the coset is nearly uniform: the mean of a function of the
coset is not much larger than it is for a uniform one. -/
theorem coset_nearly_uniform {C : Submodule F2 (Str n)} (checks : Module.finrank F2 C + r = n) {X : Law (Str n)} {β : ℝ}
    (small : ∀ a ∈ C.perp, a ≠ 0 → |X.bias a| ≤ β) {M : Str n → ℝ} (coset : ∀ u, ∀ x ∈ C, M (u + x) = M u) :
    X.ex M ≤ (unif _).ex M + ((unif _).ex (M · ^ 2) + 2 ^ r * β ^ 2) / 2 := by
  classical
  have count : #{a : Str n | a ∈ C.perp} = 2 ^ r := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F2) (V := C.perp), Submodule.finrank_perp, Fintype.card_fin,
      ZMod.card, show n - Module.finrank F2 C = r by omega]
  have term (a : Str n) : coeffAt M a * X.bias a ≤
      (if a = 0 then (unif _).ex M else 0) + (coeffAt M a ^ 2 + if a ∈ C.perp then β ^ 2 else 0) / 2 := by
    split_ifs with zero perp perp
    · rw [zero, Law.bias_zero, mul_one, ← coeffAt_zero]
      exact le_add_of_nonneg_right (by positivity)
    · exact absurd (zero ▸ C.perp.zero_mem) perp
    · have := pow_le_pow_left₀ (abs_nonneg _) (small a perp zero) 2
      rw [sq_abs] at this
      linarith [sq_nonneg (coeffAt M a - X.bias a)]
    · obtain ⟨x, hx, one⟩ : ∃ x ∈ C, a ⬝ᵥ x ≠ 0 := by simpa [Submodule.mem_perp'] using perp
      have := coeffAt_comp_add M x a
      simp only [coset _ x hx, F2.eq_one_of_ne_zero one, bitSign_one] at this
      simp [show coeffAt M a = 0 by linarith]
  refine (X.ex_eq_sum_coeffAt_mul_bias M).trans_le ((sum_le_sum fun a _ => term a).trans_eq ?_)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, parseval_coeffAt, ← sum_filter (· ∈ C.perp), sum_const, count]
  simp

/-- The square of the largest bias of a linear test on the ciphertext, for the public key `u + C`. -/
def bestTest (C : Submodule F2 (Str n)) (Q : Law (Str n)) (u : Str n) : ℝ := ⨆ x : C, Q.bias (u + x) ^ 2

variable (C : Submodule F2 (Str n)) (Q : Law (Str n))

theorem le_bestTest (u : Str n) : Q.bias u ^ 2 ≤ bestTest C Q u :=
  le_trans (by simp) (le_ciSup (Finite.bddAbove_range _) (0 : C))

theorem bestTest_sq_le (u : Str n) : bestTest C Q u ^ 2 ≤ bestTest C Q u :=
  pow_le_of_le_one ((sq_nonneg _).trans (le_bestTest C Q u))
    (ciSup_le fun _ => (sq_le_one_iff_abs_le_one _).2 (Q.abs_bias_le_one _)) two_ne_zero

theorem bestTest_add (u x : Str n) (hx : x ∈ C) : bestTest C Q (u + x) = bestTest C Q u :=
  (Equiv.addLeft (⟨x, hx⟩ : C)).iSup_congr fun y => by simp [add_assoc]

end LinearTests
open LinearTests

theorem linear_tests : LinearTests := by
  intro n r C P Q σ τ checks _ hσ hτ decrypts keyTests ciphertextTests
  obtain ⟨j, enough, few⟩ : ∃ j : ℕ, 2 * τ + r ≤ j * (4 * τ) ∧ (j - 1) * (4 * τ) < 2 * τ + r :=
    ⟨⌈(2 * τ + r) / (4 * τ)⌉₊, (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _),
      (lt_div_iff₀ (by positivity)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity)))⟩
  have power (x : ℝ) (m : ℕ) : ((2 : ℝ) ^ x) ^ m = 2 ^ (x * m) := (rpow_mul_natCast two_pos.le x m).symm
  have uniform := coset_nearly_uniform checks (X := sumOf P (2 * j)) (β := (2 ^ (-τ)) ^ (2 * j))
    (fun a ha h0 => by rw [bias_sumOf, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (keyTests a ha h0) _) (bestTest_add C Q)
  have error : (2 : ℝ) ^ r * ((2 ^ (-τ)) ^ (2 * j)) ^ 2 ≤ 2 ^ (-2 * τ) := by
    rw [power, power, ← rpow_natCast, ← rpow_add two_pos]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  have tests : (unif _).ex (bestTest C Q) ≤ 2 ^ (-2 * τ) := ciphertextTests
  have exponents := (rpow_le_rpow_left_iff one_lt_two).1 <| calc
    (2 : ℝ) ^ (-2 * σ * (2 * j : ℕ)) ≤ (P.ex fun e => Q.bias e ^ 2) ^ (2 * j) :=
      power _ _ ▸ pow_le_pow_left₀ (by positivity) decrypts _
    _ ≤ (sumOf P (2 * j)).ex (bestTest C Q) := (sum_decrypts P Q j).trans (Law.ex_mono _ (le_bestTest C Q))
    _ ≤ 2 ^ (-2 * τ + 1) := by
      rw [rpow_add two_pos, rpow_one]
      linarith [(unif _).ex_mono (bestTest_sq_le C Q)]
  push_cast at exponents
  linarith [mul_le_mul_of_nonneg_left exponents hτ.le, mul_le_mul_of_nonneg_left few.le hσ]

end AlekhnovichSize
