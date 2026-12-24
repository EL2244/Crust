import SymmetricActions.Outline
import SymmetricActions.Layouts.Root
import Shared.Complexity.PolyTime.Calculus.Nat

/-! # Comparing rates of growth -/

noncomputable section
namespace SymmetricActions
open Filter Complexity

theorem two_rpow_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ 2 ^ y := Real.rpow_le_rpow_of_exponent_le one_le_two h

theorem two_rpow_neg (x : ℝ) : (2 : ℝ) ^ (-x) = 1 / 2 ^ x := by rw [Real.rpow_neg zero_le_two, one_div]

theorem two_rpow_neg_nat (n : ℕ) : (2 : ℝ) ^ (-n : ℝ) = 1 / 2 ^ n := by rw [two_rpow_neg, Real.rpow_natCast]

theorem two_rpow_div (x y τ : ℝ) (k : ℕ) : (2 : ℝ) ^ x * 2 ^ y / (2 ^ (-τ)) ^ k = 2 ^ (x + y + k * τ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
  congr 1
  ring

theorem rpow_le_self {e : ℝ} (le : e ≤ 1) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ e ≤ n :=
  (eventually_ge_atTop 1).mono fun n one => Real.rpow_le_self_of_one_le (mod_cast one) le

theorem eventually_rpow_le {e e' : ℝ} (lt : e' < e) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ e' ≤ (n : ℝ) ^ e := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 lt)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C,
    eventually_gt_atTop 0] with n large pos
  exact (mul_le_mul_of_nonneg_right large (by positivity)).trans_eq
    ((Real.rpow_add (Nat.cast_pos.2 pos) _ _).symm.trans (by rw [sub_add_cancel]))

theorem two_thirds_le {n : ℕ} (two : 2 ≤ n) : (2 / 3 : ℝ) ≤ 1 - 1 / 2 ^ n := by
  linarith [one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (one_le_two (α := ℝ)) two)]

/-- `2 ^ b n` is eventually above `n ^ O(√n)`. -/
def Ample (b : ℕ → ℝ) : Prop := ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, (((n + 1) ^ (Nat.sqrt n + 1)) ^ c : ℕ) ≤ (2 : ℝ) ^ b n

theorem ample_power {e : ℝ} (half : 1 / 2 < e) : Ample fun n => (n : ℝ) ^ e := fun c => by
  obtain ⟨r, pos, small⟩ := Layouts.exists_sqrt_mul_root_le half 1 1
  filter_upwards [small, Layouts.eventually_pow_le_two_pow_root pos (4 * c), eventually_ge_atTop 2] with n small power two
  have base : n + 1 ≤ n ^ 2 := by nlinarith
  have exponent : Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n := by have := (Nat.sqrt_pos (n := n)).2 (by omega); omega
  have : ((n + 1) ^ (Nat.sqrt n + 1)) ^ c ≤ 2 ^ (Nat.sqrt n * (1 * Layouts.root r n ^ 1)) :=
    calc _ ≤ ((n ^ 2) ^ (2 * Nat.sqrt n)) ^ c := by gcongr; omega
      _ = (n ^ (4 * c)) ^ Nat.sqrt n := by ring
      _ ≤ (2 ^ Layouts.root r n) ^ Nat.sqrt n := Nat.pow_le_pow_left power _
      _ = _ := by ring
  exact le_trans (by rw [Real.rpow_natCast]; exact_mod_cast this) (two_rpow_le small)

theorem ample_linear {δ : ℝ} (pos : 0 < δ) : Ample fun n => δ * n := fun c => by
  filter_upwards [ample_power (e := 3 / 4) (by norm_num) c, eventually_rpow_le (show (3 / 4 : ℝ) < 1 by norm_num) δ⁻¹] with n le small
  rw [Real.rpow_one, inv_mul_le_iff₀ pos] at small
  exact le.trans (two_rpow_le small)

/-- In particular, it is above any polynomial in the time of the parties. -/
theorem Ample.pbound_le {b : ℕ → ℝ} {d s : ℕ → ℕ} (h : Ample b) (hd : ∀ n, d n ≤ Nat.sqrt n) (hs : PBound (clock d) s) :
    ∀ᶠ n in atTop, s n ≤ (2 : ℝ) ^ b n := by
  obtain ⟨c, hs⟩ := hs
  filter_upwards [h (4 * c), eventually_ge_atTop 1] with n le pos
  refine (Nat.cast_le.2 ((hs n).trans ?_)).trans le
  have small : n ^ d n ≤ (n + 1) ^ (Nat.sqrt n + 1) :=
    (Nat.pow_le_pow_left n.le_succ _).trans (Nat.pow_le_pow_right n.succ_pos (hd n).step)
  have large : n + 1 ≤ (n + 1) ^ (Nat.sqrt n + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  generalize (n + 1) ^ (Nat.sqrt n + 1) = X at small large
  have fourth : 2 ^ 3 * X ≤ X ^ 4 := Nat.mul_le_mul_right X (Nat.pow_le_pow_left (by omega) 3)
  rw [pow_mul]
  refine Nat.pow_le_pow_left (show (enc n).size + (enc (n ^ d n)).size + 1 + 1 ≤ _ from ?_) c
  rw [size_enc_nat, size_enc_nat]
  omega

/-- The largest length at which time `n ^ √n` is polynomial in `N`. -/
theorem exists_length : ∃ ν : ℕ → ℕ, PTime enc ν ∧ PBound enc (fun N => ν N ^ Nat.sqrt (ν N)) ∧ Tendsto ν atTop atTop ∧
    ∀ N, N < (ν N + 1) ^ (Nat.sqrt (ν N) + 1) := by
  have self (N : ℕ) : N < (N + 1) ^ (Nat.sqrt N + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have ex (N : ℕ) : ∃ n, N < (n + 1) ^ (Nat.sqrt n + 1) := ⟨N, self N⟩
  refine ⟨fun N => Nat.find (ex N), .find ex (by ptime [PDec.lt_pow]) (PTime.self.pbound.of_le fun N => Nat.find_le (self N)),
    PTime.self.succ.pbound.of_le fun N => ?_, tendsto_atTop.2 fun n => ?_, fun N => Nat.find_spec (ex N)⟩
  · dsimp only
    cases eq : Nat.find (ex N) with
    | zero => simp
    | succ n =>
      exact ((Nat.pow_le_pow_right n.succ_pos (Nat.sqrt_succ_le_succ_sqrt n)).trans (not_lt.1 (Nat.find_min (ex N) (by omega)))).step
  · filter_upwards [eventually_all.2 fun i : Fin n => eventually_ge_atTop ((i.val + 1) ^ (Nat.sqrt i + 1))] with N large
    exact not_lt.1 fun lt => (large ⟨_, lt⟩).not_gt (Nat.find_spec (ex N))

end SymmetricActions
