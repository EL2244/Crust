import AdviceCollisions.Amplitudes
import AdviceCollisions.Statements
import Shared.LinearAlgebra.Logb

/-!
# The choice of parameters (Step 7 of Section 5.2)

We make `k = S` runs. Up to logarithms they have `T' = S T` queries and space `S' = max S T`. So the induction has to cover the
ratio `T' / S' = min S T`, and `S' T'² / k²` is at most `(S + T) T²`. The logarithms are chosen a little differently from the
paper's.
-/

noncomputable section
namespace AdviceCollisions
variable {N S T h ℓ : ℕ}

/-- What the reduction needs of its parameters. There are `r` short blocks and `L` spare positions for each entry of the table.
The `S` runs together have space `S'` and `T'` queries. -/
structure Parameters (N S T h r L S' T' ℓ : ℕ) : Prop where
  short : (8 * S * T) ^ 3 ≤ r
  one_le_L : 1 ≤ L
  spare : 8 * T ≤ 2 ^ L
  queries : S * (32 * L * T) ≤ T'
  space : S + 128 * ℓ * L * T ≤ S'
  sizes : Sizes (N * r * L + S) N S' T' h ℓ S

theorem parameters (hN : 16 ≤ N) (hS : 1 ≤ S) (hT : 1 ≤ T) (hh : 1 ≤ h) (hℓ : 1 ≤ ℓ) (log_le : N ^ 8 ≤ 2 ^ ℓ)
    (few : 256 * ℓ ^ 2 * (S * T) ≤ N) : Parameters N S T h (N ^ 3) ℓ (256 * ℓ ^ 2 * max S T) (256 * ℓ ^ 2 * (S * T)) ℓ := by
  have le_N {a b s t : ℕ} (ha : a ≤ ℓ) (hb : b ≤ ℓ) (hs : s ≤ S) (ht : t ≤ T) : 256 * (a * b) * (s * t) ≤ N :=
    le_trans (by rw [sq]; gcongr) few
  have le_space {a s : ℕ} (ha : a ≤ ℓ) (hs : s ≤ max S T) : 256 * a ^ 2 * s ≤ 256 * ℓ ^ 2 * max S T := by gcongr
  have S_le := le_space hℓ (le_max_left S T)
  refine ⟨Nat.pow_le_pow_left ?_ 3, hℓ, ?_, ?_, ?_, ?_, hN, ?_, ?_, hh, ?_, hS, ?_⟩
  · linarith [le_N hℓ hℓ le_rfl le_rfl, Nat.zero_le (S * T)]
  · linarith [le_N hℓ hℓ hS le_rfl, Nat.le_self_pow (n := 8) (by decide) N]
  · calc S * (32 * ℓ * T) = 32 * (ℓ * 1) * (S * T) := by ring
      _ ≤ _ := by rw [sq]; gcongr; norm_num
  · linarith [le_space le_rfl (le_max_right S T)]
  · have : 0 < N * N ^ 3 * ℓ := by positivity
    omega
  · omega
  · exact Nat.mul_le_mul_left _ (max_le (Nat.le_mul_of_pos_right S hT) (Nat.le_mul_of_pos_left T hS))
  · have : ℓ ≤ N := by linarith [le_N le_rfl hℓ hS hT]
    have : S ≤ N ^ 5 := by linarith [le_N hℓ hℓ le_rfl hT, Nat.le_self_pow (n := 5) (by decide) N]
    calc _ ≤ 8 * (N * N ^ 3 * N + N ^ 5) * N * N := by gcongr
      _ = 16 * N ^ 7 := by ring
      _ ≤ N * N ^ 7 := Nat.mul_le_mul_right _ hN
      _ ≤ 2 ^ ℓ := Eq.trans_le (by ring) log_le
  · exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hℓ)

theorem one_le_min_rpow (hS : 1 ≤ S) (hT : 1 ≤ T) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ (min S T : ℝ) ^ x :=
  Real.one_le_rpow (le_min (Nat.one_le_cast.2 hS) (Nat.one_le_cast.2 hT)) hx

/-- Unless the theorem is trivial, all the runs together make at most `N` queries. -/
theorem queries_le_of_bound_lt (hN : 0 < N) (hS : 1 ≤ S) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ) (ℓ_le : 1024 * ℓ ≤ 2 ^ 14 * Real.logb 2 N)
    (nontrivial : bound N S T h < 1) : 256 * ℓ ^ 2 * (S * T) ≤ N := by
  have one_le_ℓ : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
  have logs : (256 * ℓ ^ 2 : ℝ) ≤ (2 ^ 14 * Real.logb 2 N) ^ (2 * h + 16) := calc
    _ ≤ (1024 * ℓ : ℝ) ^ 2 := by linarith [sq_nonneg (ℓ : ℝ)]
    _ ≤ (1024 * ℓ : ℝ) ^ (2 * h + 16) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ℓ_le _
  have work : (S * T : ℝ) ≤ S * T ^ 2 + T ^ 3 := by
    exact_mod_cast (Nat.mul_le_mul_left S (Nat.le_self_pow (n := 2) (by decide) T)).trans (Nat.le_add_right _ (T ^ 3))
  have root := one_le_min_rpow hS hT (x := 2 / h) (by positivity)
  have loss := mul_le_mul root logs (by positivity) (zero_le_one.trans root)
  rw [bound, ← mul_div_assoc, div_lt_one (Nat.cast_pos.2 hN)] at nontrivial
  have lt := (mul_le_mul loss work (by positivity) (le_trans (by positivity) loss)).trans_lt nontrivial
  rw [one_mul] at lt
  exact_mod_cast lt.le

/-- The bound of Proposition 5.2, for each run, is at most that of Theorem 4.2. -/
theorem W_le_bound (hS : 1 ≤ S) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ) (ℓ_le : 1024 * ℓ ≤ 2 ^ 14 * Real.logb 2 N) :
    32 * (W (256 * ℓ ^ 2 * max S T) (256 * ℓ ^ 2 * (S * T)) h ℓ / (S ^ 2 * N)) ≤ bound N S T h := by
  have one_le_ℓ : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
  have S_pos : (0 : ℝ) < S := Nat.cast_pos.2 hS
  have ratio : (((256 * ℓ ^ 2 * (S * T) : ℕ) : ℝ) / (256 * ℓ ^ 2 * max S T : ℕ)) = min (S : ℝ) T := by
    push_cast
    rw [← min_mul_max (S : ℝ) T, div_eq_iff (by positivity)]
    ring
  have root := one_le_min_rpow hS hT (x := 1 / h) (by positivity)
  have square : (min S T : ℝ) ^ (2 / h : ℝ) = ((min S T : ℝ) ^ (1 / h : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    exact congrArg _ (by push_cast; ring)
  rw [W, bound, ratio, square]
  generalize (min S T : ℝ) ^ (1 / h : ℝ) = x at root
  have rounded : ⌈x⌉₊ ≤ 2 * x := Nat.ceil_le_two_mul (by linarith)
  have larger : max (S : ℝ) T ≤ S + T := max_le (le_add_of_nonneg_right T.cast_nonneg) (le_add_of_nonneg_left S_pos.le)
  have spare : 128 * (256 * ℓ ^ 2 : ℝ) ^ 3 ≤ (1024 * ℓ) ^ 10 := by
    linarith [pow_le_pow_right₀ one_le_ℓ (by decide : 6 ≤ 10), pow_nonneg (zero_le_one.trans one_le_ℓ) 6]
  calc _ = 32 * (256 * ℓ ^ 2) ^ 3 * ⌈x⌉₊ ^ 2 * (1024 * ℓ) ^ (2 * h + 6) * (max (S : ℝ) T * T ^ 2 / N) := by
        generalize (1024 * ℓ : ℝ) ^ (2 * h + 6) = loss
        rw [← mul_div_mul_left _ (N : ℝ) (pow_pos S_pos 2).ne']
        push_cast
        ring
    _ ≤ 32 * (256 * ℓ ^ 2) ^ 3 * (2 * x) ^ 2 * (1024 * ℓ) ^ (2 * h + 6) * ((S + T) * T ^ 2 / N) := by gcongr
    _ = x ^ 2 * ((1024 * ℓ) ^ (2 * h + 6) * (128 * (256 * ℓ ^ 2) ^ 3)) * ((S * T ^ 2 + T ^ 3) / N) := by
        generalize (1024 * ℓ : ℝ) ^ (2 * h + 6) = loss
        ring
    _ ≤ x ^ 2 * ((1024 * ℓ) ^ (2 * h + 6) * (1024 * ℓ) ^ 10) * ((S * T ^ 2 + T ^ 3) / N) := by gcongr
    _ ≤ _ := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ℓ_le _) (sq_nonneg x)) (by positivity)

/-- **Step 7.** If the bound of Theorem 4.2 is below `1`, then the reduction has parameters that achieve it. -/
theorem exists_parameters (hN : 16 ≤ N) (hS : 1 ≤ S) (hT : 1 ≤ T) (hh : 1 ≤ h) (nontrivial : bound N S T h < 1) :
    ∃ r L S' T' ℓ, Parameters N S T h r L S' T' ℓ ∧ 32 * (W S' T' h ℓ / (S ^ 2 * N)) ≤ bound N S T h := by
  obtain ⟨ℓ, hℓ, log_le, ℓ_le⟩ : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ N ^ 8 ≤ 2 ^ ℓ ∧ 1024 * ℓ ≤ 2 ^ 14 * Real.logb 2 N := by
    have le_pow := Nat.le_pow_clog one_lt_two N
    have four_le : 4 ≤ Nat.clog 2 N := (Nat.pow_le_pow_iff_right one_lt_two).1 (hN.trans le_pow)
    refine ⟨Nat.clog 2 N * 8, by omega, (Nat.pow_le_pow_left le_pow 8).trans_eq (pow_mul _ _ _).symm, ?_⟩
    push_cast
    rify at four_le
    linarith [Real.clog_two_lt_logb_add_one N]
  exact ⟨_, _, _, _, ℓ, parameters hN hS hT hh hℓ log_le (queries_le_of_bound_lt (by omega) hS hT hℓ ℓ_le nontrivial),
    W_le_bound hS hT hℓ ℓ_le⟩

end AdviceCollisions
