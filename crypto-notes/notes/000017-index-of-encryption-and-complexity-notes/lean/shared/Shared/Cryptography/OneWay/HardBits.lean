import Shared.Cryptography.OneWay.Losses
import Shared.Cryptography.OneWay.ManyBits
import Shared.Cryptography.OneWay.XorLemma

/-! # Goldreich–Levin and the XOR lemma, for polynomial and subexponential security -/

noncomputable section
namespace Cryptography
open Complexity Filter Shared

variable {Y ι : ℕ → Type} [∀ n, Bits (Y n)] [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

theorem glError_le {n S : ℕ} {ε : ℝ} (hS : 0 < S) (small : (4 * S * (n * (2 * S) ^ 2 + 1) : ℕ) * ε ≤ 1) :
    glError n (2 * S) ε ≤ 1 / S :=
  calc _ = (1 + (4 * S * (n * (2 * S) ^ 2 + 1) : ℕ) * ε) / 2 * (1 / S) := by unfold glError; push_cast; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)

/-- **Goldreich–Levin** has a polynomial loss. -/
theorem reduces_innerProduct (μ : ∀ n, Law (Y n × (ι n → F2))) (short : PolyBounded fun n => Fintype.card (ι n)) :
    Reduces (fun n => Unpredictable (μ n))
      fun n => PseudorandomGiven ((μ n).bind fun p => law fun r : ι n → F2 => ((p.1, r), r ⬝ᵥ p.2)) := by
  refine .of_size_and_loss (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
    (fun n S => glSize (Fintype.card (ι n)) S (2 * S)) (fun n S => 4 * S * (Fintype.card (ι n) * (2 * S) ^ 2 + 1))
    (.of_forall fun n S hS ε _ small h => Indist.mono (h.innerProduct (by omega)) le_rfl (glError_le hS small))
    fun n S hn hS => ?_
  have := short.comp hn
  unfold glSize
  repeat' with_reducible first
    | assumption | exact .const _ | apply PolyBounded.add | apply PolyBounded.mul | apply PolyBounded.pow

/-- The same for logarithmically many bits. -/
theorem reduces_mulVec (μ : ∀ n, Law (Y n × (ι n → F2))) (short : PolyBounded fun n => Fintype.card (ι n)) {k : ℕ → ℕ}
    (few : PolyBounded fun n => 2 ^ k n) :
    Reduces (fun n => Unpredictable (μ n)) fun n =>
      PseudorandomGiven ((μ n).bind fun p => law fun R : Matrix (Fin (k n)) (ι n) F2 => ((p.1, R), R.mulVec p.2)) := by
  refine .of_size_and_loss (fun _ _ _ _ _ h hS hε A hA => (h A (hA.mono hS)).trans hε)
    (fun n S => glSize (Fintype.card (ι n)) S (2 * (2 ^ k n * S)))
    (fun n S => 4 * (2 ^ k n * S) * (Fintype.card (ι n) * (2 * (2 ^ k n * S)) ^ 2 + 1) * 2 ^ k n)
    (.of_forall fun n S hS ε _ small h => Indist.mono (h.mulVec (by positivity) (k n)) le_rfl ?_) fun n S hn hS => ?_
  · rw [Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_ofNat] at small
    calc _ ≤ (k n : ℝ) * (1 / (2 ^ k n * S : ℕ)) :=
          mul_le_mul_of_nonneg_left (glError_le (by positivity) small) (Nat.cast_nonneg _)
      _ ≤ 2 ^ k n * (1 / (2 ^ k n * S : ℕ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)
      _ = _ := by push_cast; field_simp
  · have := short.comp hn
    have := few.comp hn
    unfold glSize
    repeat' with_reducible first
      | assumption | exact .const _ | apply PolyBounded.add | apply PolyBounded.mul | apply PolyBounded.pow

/-- **Yao's XOR lemma.** If every attacker errs with probability at least `1 / q n`, then the XOR of `n · q n` or any larger polynomial
number of independent bits is pseudorandom. -/
theorem pseudorandomGiven_xorOfCopies {L : Level} [L.IsStandard] {μ : ∀ n, Law (Y n × F2)} {q N : ℕ → ℕ} (hN : PolyBounded N)
    (enough : ∀ᶠ n in atTop, 2 ≤ q n ∧ n * q n ≤ N n) (hard : L fun n S _ => Unpredictable (μ n) S (1 - 1 / q n)) :
    L fun n => PseudorandomGiven (xorOfCopies (μ n) (N n)) := by
  have weak : Monotonic fun n S _ => Unpredictable (μ n) S (1 - 1 / q n) := fun _ _ _ _ _ h hS _ A hA => h A (hA.mono hS)
  have tiny : L fun n _ ε => 1 / 2 ^ n ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  refine Level.of_reduces (Level.and hard tiny weak (monotonic_le _)) (.of_size_and_loss (weak.and (monotonic_le _))
    (fun n S => (N n * S + 1) ^ 2 * (S + 1) + ((N n * S + 1) ^ 2 + 2) ^ 3) (fun _ S => S) ?_)
  filter_upwards [enough] with n ⟨two, many⟩ S hS ε _ small h
  refine Indist.mono (h.1.xor (Nat.succ_pos _) (by positivity) (N n)).pseudorandomGiven le_rfl ?_
  have q0 : (0 : ℝ) < q n := Nat.cast_pos.2 (by omega)
  have half : (1 / q n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast two)
  have decay : (1 - 2 * (1 / q n) : ℝ) ^ N n ≤ 1 / 2 ^ n :=
    calc _ ≤ Real.exp (-(1 / q n)) ^ N n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / q n)), one_div_pos.2 q0]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, mul_neg, mul_one_div]
        exact exp_neg_le_one_div_two_pow ((le_div_iff₀ q0).2 (by exact_mod_cast many))
  have first : ε ≤ 1 / S := (le_div_iff₀' (by positivity)).2 small
  have second : (N n / (N n * S + 1 : ℕ) : ℝ) ≤ 1 / S := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  linarith [h.2]

end Cryptography
