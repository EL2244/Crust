import SmallMemory.Attacks.Rereading
import Shared.Complexity.Bits.Basic
import Shared.LinearAlgebra.GrowthTactic

/-!
# With room to sort, Eve wins

The attack by rereading, with a single batch, breaks the protocol of Theorem 1.1 in the very model in which that theorem is proved.
So the theorem is not vacuous, and `N ^ (1 - ε)` cannot be replaced in it by `N polylog N`.
-/

noncomputable section
namespace SmallMemory.Attacks
variable {n h B : ℕ}

/-- She finds the key and compares it with the challenge. -/
theorem exists_distinguisher (hn : 40 ≤ n) (hB : 0 < B) (hBN : B ≤ 2 ^ n) :
    ∃ E : Eavesdropper (Input n) (Output n) (Transcript n h × Output n) Bool,
      E.queries ≤ 2 * n * 2 ^ n * (4 * B) ^ h ∧ E.memory ≤ 30 * (h * n ^ 2 * N n / B + n ^ 3) ∧
      1 - 1 / (Fintype.card (Output n) : ℝ) ≤ E.advantage (construction n h) := by
  obtain ⟨C, queries, memory, compares⟩ := exists_rereader hn hB hBN
    ((Fits.of_card_le (α := Bool) (a := 1) le_rfl).mono (Nat.le_add_left _ _)) Prod.fst
    fun (view : Transcript n h × Output n) key => decide (view.2 = key)
  obtain ⟨E, sameQueries, sameMemory, prob⟩ := exists_quantum C
  have accepts (H) (o) (ho : o ∈ (construction n h H).support) (u) :
      E.prob H (o.transcript, u) true = if u = o.aliceKey then 1 else 0 := by
    rw [prob, compares H _ o ho rfl, Law.mass_pure]
    simp only [decide_eq_true_eq]
  have real (H) : ((construction n h H).ex fun o => E.prob H (o.transcript, o.aliceKey) true) = 1 :=
    (Law.ex_congr_support _ fun o ho => (accepts H o ho _).trans (ite_eq_left rfl)).trans (Law.ex_const _ _)
  have random (H) : ((construction n h H).ex fun o => (unif (Output n)).ex fun u => E.prob H (o.transcript, u) true) =
      1 / Fintype.card (Output n) :=
    (Law.ex_congr_support _ fun o ho => by simp only [accepts H o ho, ← Law.pr_eq, pr_unif_eq]).trans (Law.ex_const _ _)
  refine ⟨E, sameQueries ▸ queries, sameMemory ▸ memory, ?_⟩
  simp only [Eavesdropper.advantage, real, random, Law.ex_const]
  exact le_abs_self _

end Attacks

open Attacks Complexity Filter in
theorem sorting : Sorting := by
  have low : ∀ᶠ n : ℕ in atTop, 60 * (Nat.clog 2 n : ℝ) ≤ n := by growth
  filter_upwards [low, eventually_ge_atTop 40] with n low hn
  have four : 4 ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ 2 := pow_right_comm 2 2 _
  have lower : n ^ 2 ≤ 4 ^ Nat.clog 2 n := four ▸ Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 2
  have upper : 4 ^ Nat.clog 2 n ≤ (2 * n) ^ 2 := four ▸ Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two (by omega)).le 2
  have few {q : ℕ} (hq : q ≤ 2 * n * 2 ^ n * 4 ^ Nat.clog 2 n) : (q : ℝ) ≤ N n * n ^ 4 := by
    have : q ≤ 2 ^ n * n ^ 4 := by
      linarith [Nat.mul_le_mul_left (2 * n * 2 ^ n) upper, Nat.mul_le_mul_left (2 ^ n * n ^ 3) (show 8 ≤ n by omega)]
    rw [N]
    exact_mod_cast this
  have small : 30 * (Nat.clog 2 n * n ^ 2 * N n + n ^ 3) ≤ N n * n ^ 3 := by
    have large : 60 ≤ N n := le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hn)
    linarith [mul_le_mul_of_nonneg_right low (mul_nonneg (sq_nonneg (n : ℝ)) (N_pos n).le),
      mul_le_mul_of_nonneg_right large (show (0 : ℝ) ≤ n ^ 3 by positivity)]
  refine ⟨?_, ?_, fun secure => ?_⟩
  · have row : n ^ 2 ≤ len (Output n) := by simp
    rw [width, size_zero, Nat.sub_zero]
    linarith [Nat.mul_le_mul_left (n * 2 ^ n) (Nat.mul_le_mul lower row)]
  · obtain ⟨E, queries, memory, finds⟩ :=
      exists_rereader (h := Nat.clog 2 n) hn one_pos Nat.one_le_two_pow fits_output id fun _ key => key
    exact ⟨E, few queries, le_trans (by simpa using memory) small, fun H o ho => finds H _ o ho rfl⟩
  · obtain ⟨E, queries, memory, wins⟩ := exists_distinguisher (h := Nat.clog 2 n) hn one_pos Nat.one_le_two_pow
    have guess : 1 / (Fintype.card (Output n) : ℝ) < 1 / N n ^ n := by
      refine one_div_lt_one_div_of_lt (pow_pos (N_pos n) n) ?_
      rw [show Fintype.card (Output n) = 2 ^ (n + 1) * 2 ^ n ^ 2 by simp, N, ← pow_add, ← pow_mul, ← sq]
      push_cast
      exact pow_lt_pow_right₀ one_lt_two (by omega)
    linarith [secure E (few queries) (le_trans (by simpa using memory) small)]

end SmallMemory
