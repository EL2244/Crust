import Shared.LinearAlgebra.GrowthTactic
import LongSecrets.Statements
import LongSecrets.Programs.Lines
import LongSecrets.Programs.Table
/-!
# CDS protocols for exponentially long secrets (Sections 4 and 7)

A program that computes `f` from every initial state gives a protocol. Its ratio is twice the number of turns, and its secret length
is half the number of states. It remains to choose the parameters of the programs.
-/
namespace LongSecrets
open Finset Filter Real

theorem protocols_for_longer_secret : ProtocolsForLongerSecret := by
  rintro (_ | n) hn F _ _ f
  · omega
  refine ((computes_tableProgram f).hasProtocol F (T := 2) (by simp [tableProgram]; omega) ?_
    fun i => .inl (turns_tableProgram f i).le).mono (by norm_num)
  rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
  simp

/-- Proposition 7.5 and Corollary 7.4, put together. -/
theorem allHaveProtocols_of_blocks {n w b : ℕ} {c : ℝ} (hw : 1 ≤ w) (hb : 1 ≤ b) (fits : n ≤ b * w)
    (hc : 2 * (b * (2 ^ w - 1) : ℕ) ≤ c) : AllHaveProtocols n (fieldSize w b ^ b) c := by
  rintro F _ _ X₁ _ k len rfl f
  obtain ⟨V, _, _, p, computes, long, width, ends, count⟩ := exists_line_program hw hb fits f
  exact (computes.hasProtocol F long width fun
    | none => .inr ⟨(count none).le, ends⟩
    | some i => .inl (count (some i)).le).mono hc

theorem two_pow_le_fieldSize_pow {n w b : ℕ} (fits : n ≤ b * w) : 2 ^ n ≤ fieldSize w b ^ b := by
  rw [fieldSize, ← pow_mul']
  exact Nat.pow_le_pow_right two_pos (fits.trans (Nat.mul_le_mul_left b (Nat.le_add_right _ _)))

theorem two_pow_clog_le {b : ℕ} (hb : 1 ≤ b) : 2 ^ Nat.clog 2 (b + 1) ≤ 2 * b := by
  have := Nat.pow_pred_clog_lt_self one_lt_two (show 1 < b + 1 by omega)
  rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two (show 1 < b + 1 by omega)), Nat.pow_succ]
  omega

/-- For Theorem 7.1(a), every bit is a block. -/
theorem protocols_for_long_secret : ProtocolsForLongSecret := by
  refine fun n hn => ⟨fieldSize 1 n ^ n, two_pow_le_fieldSize_pow (by omega), Nat.pow_le_pow_left ?_ n,
    allHaveProtocols_of_blocks le_rfl (by omega) (by omega) (by simp)⟩
  rw [fieldSize, pow_add]
  linarith [two_pow_clog_le (show 1 ≤ n by omega)]

/-- For Theorem 7.1(b), a block has `w = ⌈(2/η) log (2n)⌉` bits. -/
theorem protocols_for_shorter_secret : ProtocolsForShorterSecret := by
  intro η pos le_one
  have short : ∀ᶠ n : ℕ in atTop, 2 / η * logb 2 (2 * n) + 1 ≤ η / 3 * n := by growth
  filter_upwards [short, eventually_ge_atTop 1] with n short hn
  have n_pos : (1 : ℝ) ≤ n := mod_cast hn
  have log_pos : 0 < logb 2 (2 * n) := logb_pos one_lt_two (by linarith)
  obtain ⟨w, hw, lower, upper⟩ : ∃ w : ℕ, 1 ≤ w ∧ 2 / η * logb 2 (2 * n) ≤ w ∧ w ≤ 2 / η * logb 2 (2 * n) + 1 :=
    ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  obtain ⟨b, hb, hbn, fits, tight⟩ : ∃ b, 1 ≤ b ∧ b ≤ n ∧ n ≤ b * w ∧ b * w ≤ n + w := by
    have := Nat.div_add_mod' (n - 1) w
    have := Nat.mod_lt (n - 1) hw
    have := Nat.div_le_self (n - 1) w
    exact ⟨(n - 1) / w + 1, Nat.succ_pos _, by rw [add_mul]; omega⟩
  refine ⟨fieldSize w b ^ b, two_pow_le_fieldSize_pow fits, ?_, allHaveProtocols_of_blocks hw hb fits ?_⟩
  · have extra : Nat.clog 2 (b + 1) ≤ η / 2 * w := calc
      _ ≤ logb 2 (2 * n) := by
          rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_natCast]
          exact_mod_cast (two_pow_clog_le hb).trans (Nat.mul_le_mul_left 2 hbn)
      _ = η / 2 * (2 / η * logb 2 (2 * n)) := by field_simp
      _ ≤ _ := by gcongr
    have tight : (b * w : ℝ) ≤ (1 + η / 3) * n := by linarith [show (b * w : ℝ) ≤ n + w from mod_cast tight]
    rw [fieldSize, ← pow_mul', Nat.cast_pow, ← rpow_natCast]
    push_cast
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    calc (b * (w + Nat.clog 2 (b + 1)) : ℝ) ≤ b * (w + η / 2 * w) := by gcongr
      _ = (1 + η / 2) * (b * w) := by ring
      _ ≤ (1 + η / 2) * ((1 + η / 3) * n) := by gcongr
      _ ≤ (1 + η) * n := by linarith [mul_le_of_le_one_left (show 0 ≤ η * n by positivity) le_one]
  · have : (2 : ℝ) ^ w ≤ (2 * n : ℝ) ^ (2 / η) * 2 := by
      rw [← rpow_natCast]
      refine (rpow_le_rpow_of_exponent_le one_le_two upper).trans_eq ?_
      rw [rpow_add two_pos, rpow_one, mul_comm (2 / η), rpow_mul zero_le_two, rpow_logb two_pos (by norm_num) (by positivity)]
    have turns : ((b * (2 ^ w - 1) : ℕ) : ℝ) ≤ n * 2 ^ w := mod_cast Nat.mul_le_mul hbn (Nat.sub_le _ _)
    linarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)]

/-- The case of `n` servers that hold one bit each. The bit of the first server is not counted. -/
theorem AllHaveProtocols.one_bit_each {n L : ℕ} {c : ℝ} (h : AllHaveProtocols (n - 1) L c) (hn : 1 ≤ n)
    (F : Type) [Field F] [Finite F] (f : (Fin n → Bool) → Bool) : HasProtocol F f L c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let join (x : ∀ i, Input Bool (fun _ : Fin n => 1) i) : Fin (n + 1) → Bool := Fin.cons (x none) fun i => x (some i) 0
  let input : ∀ i, Bool → Input Bool (fun _ : Fin n => 1) i := fun | none, a => a | some _, a => fun _ => a
  have join_input (x : Fin (n + 1) → Bool) : (join fun i => input i (x ((finSuccEquiv n).symm i))) = x :=
    funext (Fin.cases (congrArg x (finSuccEquiv_symm_none)) fun i => congrArg x (finSuccEquiv_symm_some i))
  obtain ⟨hL, hc, protocol, isFor, size⟩ := hasProtocol_iff.1 (h F Bool n (fun _ => 1) (by simp) fun x => f (join x))
  refine hasProtocol_iff.2 ⟨hL, hc, protocol.assign (finSuccEquiv n).symm input,
    .assign_of (fun x hx => isFor.reveals _ (by rwa [join_input])) fun x hx => isFor.hides _ (by rwa [join_input]), fun i => ?_⟩
  simpa only [LinearProtocol.size_assign, Equiv.symm_apply_eq, sum_ite_eq', mem_univ, ite_true] using size (finSuccEquiv n i)

end LongSecrets
