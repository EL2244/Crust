import SearchToDecision.WeakSolver
import SearchToDecision.Solvers.Amplification
import SearchToDecision.Solvers.Repetition
import SearchToDecision.Solvers.BlackBox

/-!
# The long reduction

Steps 1 to 3 give a weak solver, and Step 4 runs it on the subcodes of a longer code. We let the numbers of added rows and
columns vary separately. Theorem 1.2 takes them in the ratio 1 : 2, and Corollary 1.3 takes them so as to return to the rate
`R`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix
open Fintype (card)

/-- **Step 4.** Guess `u + v` columns, run the weak solver on a random subcode, verify the result, and repeat. -/
theorem Machine.Finds.strong {F : Type} [Field F] [Fintype F] [Bits F] {M : Machine F} {k N u v r L k' n' : ℕ} {Z : ℝ}
    (finds : M.Finds (Fin k) (Fin N) Z (1 / Z) (1 / 8)) (one_le : 1 ≤ Z) (redundant : k < N) (r_lt_u : r < u) (r_lt_v : r < v)
    (few : u + r ≤ k) (rows : k' = k + v) (columns : n' = N + u + v) (short : n' ≤ L) (room : L ^ 2 ≤ M.width) :
    ∃ A : Input F n' k' → MonomialMap F (Fin n'),
      M.Computes A (1600 * Z ^ 2 * (card F * L) ^ (u + v + 1)) ∧ 1 - 200 / (card F : ℝ) ^ r ≤ success A := by
  subst rows columns
  have two_le : (2 : ℝ) ≤ card F := mod_cast Fintype.one_lt_card (α := F)
  have q_ge : (1 : ℝ) ≤ card F := one_le_two.trans two_le
  have N_pos : 0 < N := by omega
  have length_le : (u + v + N : ℝ) ≤ L := by norm_cast; omega
  have choices : (1 : ℝ) ≤ card F * L := one_le_mul_of_one_le_of_one_le q_ge (by norm_cast; omega)
  have onSubcodes := (finds.amplify N_pos (by positivity) u v (le_trans (by nlinarith) room)).mono (s' := 10 * Z)
    (p' := 1 / Z / 16 / (card F * L) ^ (u + v)) (by linarith) (by gcongr) le_rfl
  obtain ⟨A, computes, chance⟩ := onSubcodes.solver (J := card F * L) (by omega) (by grw [short, room]) (by linarith)
    (by positivity) (by grw [← choices, ← one_le]; norm_num)
  refine ⟨A, computes.mono (le_of_eq ?_), le_trans ?_ chance⟩
  · generalize (card F * L : ℝ) = J at choices
    field
  -- Each way to fail has probability `O(q^(-r))`.
  have degenerate : (card F : ℝ) ^ u / (card F : ℝ) ^ k ≤ 1 / (card F : ℝ) ^ r := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    gcongr
  have deviation {w : ℕ} (lt : r < w) : 1 / (card F : ℝ) ^ w ≤ 1 / (card F : ℝ) ^ r / 2 :=
    calc 1 / (card F : ℝ) ^ w ≤ 1 / (card F : ℝ) ^ (r + 1) := by gcongr; omega
      _ ≤ 1 / (card F : ℝ) ^ r / 2 := by rw [pow_succ, div_div]; gcongr
  have unlucky : Real.exp (-(card F * L)) ≤ 1 / (card F : ℝ) ^ r := by
    have grows : (card F : ℝ) ≤ Real.exp (card F) := by linarith [Real.add_one_le_exp (card F)]
    grw [Real.exp_neg, ← one_div, mul_comm, Real.exp_nat_mul, ← grows]
    gcongr
    omega
  rw [← mul_one_div]
  linarith [deviation r_lt_u, deviation r_lt_v, (Real.exp_pos _).trans_le unlucky]

/-- **The long reduction**, at rates between `1/A` and `1 - 1/A`. Beyond a constant, it adds `v` rows and `u + v` columns. -/
theorem long_reduction (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (hq : 4 ≤ card F) (A : ℕ) :
    ∃ c y₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k, n ≤ A * k → A * k + n ≤ A * n →
      ∀ (ε : ℝ) (u v r : ℕ), 0 < ε → r ≤ u → r ≤ v → 4 * (u + v) ≤ k →
        BlackBoxReduction F n k ε (n + 2 * y₀ + u + v) (k + y₀ + v) ((n / ε) ^ c * (card F * (2 * n)) ^ (u + v))
          (1 - 200 / (card F : ℝ) ^ r) := by
  obtain ⟨c, weak⟩ := weaklySolves_of_distinguisher F A hq
  refine ⟨1 + c * 2 + 2 * (2 * c + 4) + 4 * 40, c + 2, ?_⟩
  filter_upwards [weak, eventually_ge_atTop (1600 + 2 * card F + len F), eventually_gt_atTop (A * (4 * (c + 2)))]
    with n weak long longer k rate_ge rate_le ε u v r pos r_le_u r_le_v few D gap
  have small : ε ≤ 1 := gap.trans (advantage_le_one D)
  have k_gt := Nat.lt_of_mul_lt_mul_left (longer.trans_le rate_ge)
  have k_lt : k < n := Nat.lt_of_mul_lt_mul_left (a := A) (by omega)
  have ratio {m : ℕ} (le : m ≤ n) : (m : ℝ) ≤ n / ε := (Nat.cast_le.2 le).trans (le_div_self (by positivity) pos small)
  have one_le : (1 : ℝ) ≤ n / ε := by simpa using ratio (m := 1) (by omega)
  have reduction : BlackBoxReduction F n k ε (n + 2 * (c + 2) + u + v) (k + (c + 2) + v)
      (1600 * ((n / ε) ^ c) ^ 2 * (card F * (2 * n : ℕ)) ^ (2 * c + 4 + (u + v)) * ((n ^ 3 : ℕ) + card F + len F) ^ 40)
      (1 - 200 / (card F : ℝ) ^ r) := .of_machine (n ^ 3) fun M D width calls gap => by
    -- Steps 1 to 3.
    obtain ⟨y, short, finds⟩ := weak k rate_ge rate_le M D ε width calls pos gap
    -- Step 4, which also makes up the difference between `y` and the constant `y₀`.
    have room : (2 * n) ^ 2 ≤ M.width := by rw [width, mul_pow, pow_succ' n 2]; gcongr; omega
    obtain ⟨A, computes, chance⟩ := finds.strong (u := c + 1 - y + u) (v := c + 2 - y + v) (r := r)
      (k' := k + (c + 2) + v) (n' := n + 2 * (c + 2) + u + v) (one_le_pow₀ one_le)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) room
    refine ⟨A, computes.mono ?_, chance⟩
    have : (1 : ℝ) ≤ card F * (2 * n : ℕ) := mod_cast Nat.mul_pos Fintype.card_pos (by omega)
    gcongr _ * _ ^ ?_
    omega
  -- Every factor of the size, except that for guessing `u + v` columns, is a power of `n/ε`.
  refine reduction.mono ?_ le_rfl D gap
  have constant : (1600 : ℝ) ≤ n / ε := by simpa using ratio (m := 1600) (by omega)
  have column : (card F * (2 * n : ℕ) : ℝ) ≤ (n / ε) ^ 2 := by
    grw [← ratio le_rfl]
    norm_cast
    nlinarith only [show 2 * card F ≤ n by omega]
  have operation : ((n ^ 3 : ℕ) + card F + len F : ℝ) ≤ (n / ε) ^ 4 := by
    grw [← ratio le_rfl]
    norm_cast
    linarith [Nat.mul_le_mul_right (n ^ 3) (by omega : 2 ≤ n), Nat.le_self_pow three_ne_zero n]
  generalize n / ε = Z at one_le constant column operation
  calc _ ≤ Z * (Z ^ c) ^ 2 * ((Z ^ 2) ^ (2 * c + 4) * (card F * (2 * n : ℕ)) ^ (u + v)) * (Z ^ 4) ^ 40 := by
        rw [pow_add _ _ (u + v)]
        gcongr
    _ = _ := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        generalize (card F * (2 * n) : ℝ) ^ (u + v) = guesses
        ring

end SearchToDecision
