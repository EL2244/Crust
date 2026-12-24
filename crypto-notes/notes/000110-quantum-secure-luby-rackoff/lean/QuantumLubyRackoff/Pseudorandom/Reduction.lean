import QuantumLubyRackoff.Pseudorandom.Rounds
import Shared.Cryptography.Levels

/-! # From a bound for random round functions to a reduction -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Function Shared.Quantum
open Complexity (Bits len Faithful LinearBits)
variable {gates : Set QGate}

/-- If `F` is uniform, the round functions are independent and uniform. -/
theorem keyedNetwork_unif (n r : ℕ) : keyedNetwork (unif (Fin r × Word n → Word n)) = network fun _ : Fin r => random := by
  rw [network, ← unif_pi fun _ : Fin r => Word n → Word n]
  exact law_equiv (Equiv.curry (Fin r) (Word n) (Word n)) feistel

theorem stepSize_le (I : Type) [Bits I] {n : ℕ} (h : 1 ≤ n) : stepSize (Word n) I ≤ (4 * len I + 21) * n := by
  rw [stepSize, show len (Word n) = n by simp]
  nlinarith [Nat.mul_le_mul_left (len I) h]

/-- Suppose that `T F` is hard to tell from an ideal oracle when `F` is uniform. An attacker that succeeds for some other `F`
then tells that `F` from a uniform function. -/
theorem Answers.reduction {X Y X' Y' : Type} [Bits X] [Fintype X] [DecidableEq X] [Nonempty X] [Faithful X]
    [Bits Y] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [LinearBits Y] [Bits X'] [Finite X'] [Bits Y'] [Finite Y']
    [Nonempty Y'] {T : (X' → Y') → X → Y} {calls size : ℕ} (h : Answers gates T calls size) (hG : IsGateSet gates)
    (onto : Surjective (toBools : X → _)) {ideal : Law (X → Y)} {bound : ℕ → ℝ}
    (secure : ∀ A : Attacker X Y, advantage A ((unif _).map T) ideal ≤ bound A.queries) (D : CircuitAttacker gates X Y) :
    ∃ D' : CircuitAttacker gates X' Y',
      D'.circuit.queries ≤ calls * D.circuit.queries ∧ AtMostMore D' D (size * D.circuit.queries) ∧
      ∀ F, circuitAdvantage D (F.map T) ideal - bound D.circuit.queries ≤ prfAdvantage F D' := by
  obtain ⟨D', few, small, same⟩ := h.simulate onto D
  obtain ⟨A, queries, agree⟩ := exists_attacker hG onto D
  have random := secure A
  rw [queries, ← agree] at random
  refine ⟨D', few, small, fun F => ?_⟩
  simp only [prfAdvantage, circuitAdvantage, same] at random ⊢
  exact sub_le_iff_le_add.2 ((abs_sub_le _ _ _).trans (add_le_add le_rfl random))

/-! ## Attackers of polynomial size -/

theorem sqrt_pow_le {k : ℕ} (q : ℕ) (pos : k ≠ 0) (h : k ≤ 6) : √((q : ℝ) ^ k) ≤ q ^ 3 := by
  rw [Real.sqrt_le_left (by positivity), ← pow_mul]
  rcases q.eq_zero_or_pos with rfl | one
  · simp [pos]
  · exact pow_le_pow_right₀ (mod_cast one) h

theorem fiveRoundBound_le (n q : ℕ) : fiveRoundBound n q ≤ 26 * q ^ 3 / √(2 ^ n) := by
  have : (q : ℝ) ≤ q ^ 3 := mod_cast Nat.le_self_pow (by decide) q
  exact div_le_div_of_nonneg_right (by linarith [sqrt_pow_le (k := 3) q (by decide) (by decide), q.cast_nonneg (α := ℝ)])
    (Real.sqrt_nonneg _)

theorem fourRoundBound_le (n q : ℕ) : fourRoundBound n q ≤ 26 * q ^ 3 / √(2 ^ n) := by
  have := sqrt_pow_le (k := 3) q (by decide) (by decide)
  have := sqrt_pow_le (k := 5) q (by decide) (by decide)
  exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg ((q : ℝ) ^ 3)]) (Real.sqrt_nonneg _)

/-- A reduction that adds O(q n) gates and loses O(q³ / 2^(n/2)) of the advantage carries security over. -/
theorem secure_of_reduction {X Y X' Y' : ℕ → Type} [∀ n, Bits (X n)] [∀ n, Bits (Y n)] [∀ n, Bits (X' n)] [∀ n, Bits (Y' n)]
    {game : ∀ n, CircuitAttacker gates (X n) (Y n) → ℝ} {game' : ∀ n, CircuitAttacker gates (X' n) (Y' n) → ℝ}
    (secure : QuantumSecure gates game') (c : ℕ)
    (reduction : ∀ n ≥ 1, ∀ D, ∃ D' : CircuitAttacker gates (X' n) (Y' n),
      game n D ≤ game' n D' + 26 * D.circuit.queries ^ 3 / √(2 ^ n) ∧ D'.size ≤ D.size + c * D.circuit.queries * n) :
    QuantumSecure gates game := by
  refine Cryptography.Level.reduce (L := Cryptography.Polynomially) secure
    (fun _ _ _ _ _ h hS hε D size => (h D (size.trans hS)).trans hε)
    (fun _ _ _ _ _ h hS hε D size => (h D (size.trans hS)).trans hε) 10 ?_
  filter_upwards [Filter.eventually_ge_atTop (c + 27)] with n large S hS far secure D size
  obtain ⟨D', loss, size'⟩ := reduction n (by omega) D
  have queries := (queries_le_size D).trans size
  have small : D'.size ≤ S ^ 10 := calc
    D'.size ≤ S * S + c * S * S := size'.trans (by gcongr; exact size.trans (Nat.le_mul_self S))
    _ = (c + 1) * S ^ 2 := by ring
    _ ≤ S ^ 8 * S ^ 2 := Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by decide) S))
    _ = _ := by ring
  have big : (27 : ℝ) ≤ S := mod_cast (by omega : 27 ≤ S)
  have pos : (0 : ℝ) < S := by linarith
  have root : (S : ℝ) ^ 5 ≤ √(2 ^ n) := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast far)
  have power : (S : ℝ) ^ 2 ≤ S ^ 10 := pow_le_pow_right₀ (by linarith) (by decide)
  calc game n D ≤ 1 / S ^ 10 + 26 * D.circuit.queries ^ 3 / √(2 ^ n) := loss.trans (add_le_add (secure D' small) le_rfl)
    _ ≤ 1 / S ^ 2 + 26 * S ^ 3 / S ^ 5 := by gcongr
    _ = 27 / S ^ 2 := by field_simp; norm_num
    _ ≤ S / S ^ 2 := by gcongr
    _ = 1 / S := by field_simp

end QuantumLubyRackoff.Reduction
