import CollisionMemory.Levels
import CollisionMemory.Short
import CollisionMemory.Parameters

/-!
# The iteration (Section 6.6)

We start from computations with `S` queries and join `K` of them at each level. After `i` levels, computations with `Kⁱ S`
queries have size `exp O(S)` on the disk of radius `1 / Θ i`. The radius shrinks by `K` and a logarithm at each level. After
`h` levels, the slope is at most about `S Θ h`, which is `T √S` times the loss.
-/

noncomputable section
namespace CollisionMemory
open Shared.Quantum Dial
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype E] {M N T S K h ℓ B i : ℕ}

/-- The inverse of the radius after `i` levels. -/
def Θ (S K ℓ i : ℕ) : ℝ := 10000 * √S * (ℓ * K) * (1000 * (ℓ * K)) ^ i

theorem Θ_succ : Θ S K ℓ (i + 1) = 1000 * ℓ * (K * Θ S K ℓ i) := by simp only [Θ, pow_succ]; ring

section Radii
variable (hS : 1 ≤ S) (hK : 1 ≤ K) (hℓ : 1 ≤ ℓ)
include hK hℓ

theorem Θ_mono (le : i ≤ h) : Θ S K ℓ i ≤ Θ S K ℓ h := by
  have : (1 : ℝ) ≤ ℓ * K := by exact_mod_cast Nat.mul_pos hℓ hK
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) le) (by positivity)

omit hK in
theorem le_Θ (i : ℕ) : 10000 * √S * (ℓ * K ^ (i + 1)) ≤ Θ S K ℓ i := by
  have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  calc _ = 10000 * √S * (ℓ * K) * (1 * (1 * K)) ^ i := by rw [one_mul, one_mul]; ring
    _ ≤ _ := by unfold Θ; gcongr; norm_num

theorem sqrt_le_Θ (i : ℕ) : 10000 * √S ≤ Θ S K ℓ i :=
  (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.mul_pos hℓ (Nat.pow_pos hK))).trans (le_Θ hℓ i)

include hS in
theorem one_le_Θ (i : ℕ) : 1 ≤ Θ S K ℓ i := by
  linarith [sqrt_le_Θ (S := S) hK hℓ i, Real.one_le_sqrt.2 (show (1 : ℝ) ≤ S by exact_mod_cast hS)]

variable [NeZero B]
include hS

/-- The base case, with `S` queries and any memory. -/
theorem size_base {D : ℕ} {G : (X → Y) → Ket E} (state : QueryState S D G) {θ : ℂ} (inside : ‖θ‖ * Θ S K ℓ 0 ≤ 1) :
    (collisionDial X Y B).size G θ ≤ Real.exp (S * (‖θ‖ * Θ S K ℓ 0)) := by
  have le := mul_le_mul_of_nonneg_left (sqrt_le_Θ (S := S) hK hℓ 0) (norm_nonneg θ)
  have small : ‖θ‖ * √S ≤ 1e-4 := by linarith
  have nonneg : 0 ≤ S * (‖θ‖ * √S) := by positivity
  have square : (S * ‖θ‖) ^ 2 = S * (‖θ‖ * √S) ^ 2 := by rw [mul_pow ‖θ‖, Real.sq_sqrt (Nat.cast_nonneg S)]; ring
  refine (size_short state hS small).trans (Real.exp_le_exp.2 ?_)
  linarith only [nonneg, square, mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) S),
    mul_le_mul_of_nonneg_left small nonneg,
    mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm θ) (show 0 ≤ S * √S by positivity)]

variable (hB : 1000 ≤ B) (input : 10 ^ 7 * Fintype.card X ^ 2 * (6 * B * Fintype.card Y) ^ 2 ≤ (2 ^ ℓ) ^ 21)
include hB input

/-- One level: from the size after `i` levels to the coefficients after `i + 1`. -/
theorem next_level (small : Θ S K ℓ i ≤ 2 ^ ℓ)
    (size : ∀ θ, ‖θ‖ * Θ S K ℓ i ≤ 1 → (collisionDial X Y B).SizeBound (K ^ i * S) S θ (2 * S + 8)) :
    (collisionDial X Y B).CoeffBound (K ^ (i + 1) * S) S (S * Θ S K ℓ (i + 1)) (Θ S K ℓ (i + 1) / 10) := by
  have S_ge : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have K_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ℓ_ge : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have Θ_ge := one_le_Θ hS hK hℓ i
  have Θ_pos := one_pos.trans_le Θ_ge
  have two_le : (2 : ℝ) ≤ 2 ^ ℓ := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hℓ
  have exp_ge : ((2 : ℝ) ^ ℓ) ^ 21 ≤ Real.exp (21 * ℓ) := by
    rw [← pow_mul, show (21 * ℓ : ℝ) = (ℓ * 21 : ℕ) * 1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have tiny : Tiny X Y B (1 / Θ S K ℓ i) (21 * ℓ) := by
    refine ⟨le_trans (by exact_mod_cast input) exp_ge, ?_⟩
    rw [one_div, inv_mul_eq_div, le_div_iff₀ Θ_pos]
    calc _ = 2 * 2 * Θ S K ℓ i := by norm_num
      _ ≤ 2 ^ ℓ * 2 ^ ℓ * 2 ^ ℓ := by gcongr
      _ = (2 ^ ℓ) ^ 3 := by ring
      _ ≤ _ := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans exp_ge
  have log_le : Λ (K * (K ^ i * S)) S ≤ 17 * ℓ := by
    have : (K : ℝ) ^ (i + 1) ≤ 2 ^ ℓ := calc
      _ = 1 * 1 * (1 * (K : ℝ) ^ (i + 1)) := by ring
      _ ≤ 10000 * √S * (ℓ * K ^ (i + 1)) := by have := Real.one_le_sqrt.2 S_ge; gcongr; norm_num
      _ ≤ _ := (le_Θ hℓ i).trans small
    rw [Λ, show ((K * (K ^ i * S) : ℕ) / S : ℝ) = K ^ (i + 1) by rw [div_eq_iff (by positivity)]; push_cast; ring]
    linarith [(Real.logb_le_iff_le_pow one_lt_two (by positivity)).2 this]
  -- The disk is small enough for the surroundings.
  have surroundings : ((K + 1) * (K ^ i * S : ℕ) * (17 * ℓ) * (1 / Θ S K ℓ i)) ^ 2 ≤ S := by
    refine (Real.le_sqrt (by positivity) (by positivity)).1 ?_
    rw [mul_one_div, div_le_iff₀ Θ_pos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_Θ hℓ i) (Real.sqrt_nonneg _))
    rw [← mul_assoc √S, mul_left_comm √S, Real.mul_self_sqrt (Nat.cast_nonneg S), pow_succ]
    push_cast
    have nonneg : (0 : ℝ) ≤ K ^ i * S * ℓ := by positivity
    linarith [mul_le_mul_of_nonneg_left K_ge nonneg]
  have large : 1 ≤ K * Θ S K ℓ i := one_le_mul_of_one_le_of_one_le K_ge Θ_ge
  have nonneg := zero_le_one.trans large
  refine (join_segments hB hS (Nat.le_mul_of_pos_left S (Nat.pow_pos hK)) log_le (one_div_pos.2 Θ_pos)
    ((div_le_one Θ_pos).2 Θ_ge) tiny (by positivity) fun θ le => size θ ((le_div_iff₀ Θ_pos).1 le)).mono
    (le_of_eq (by ring)) ?_ ?_ <;> rw [Θ_succ, div_div_eq_mul_div, div_one]
  · generalize ((K + 1) * (K ^ i * S : ℕ) * (17 * ℓ) * (1 / Θ S K ℓ i)) ^ 2 = z at surroundings
    have total : 1.52 * (0.36 * S + 20 + (2 * S + 8) + 0.0912 * z) ≤ 1000 * ℓ * S := by
      linarith [mul_le_mul_of_nonneg_left ℓ_ge (Nat.cast_nonneg (α := ℝ) S)]
    linarith only [mul_le_mul_of_nonneg_left total nonneg]
  · linarith only [large, mul_le_mul_of_nonneg_left ℓ_ge nonneg]

/-- After any number of levels, the bound on the size is the same. Only the disk has shrunk. -/
theorem size_after_levels (small : Θ S K ℓ i ≤ 2 ^ ℓ) (θ : ℂ) (inside : ‖θ‖ * Θ S K ℓ i ≤ 1) :
    (collisionDial X Y B).SizeBound (K ^ i * S) S θ (2 * S + 8) := by
  induction i generalizing θ with
  | zero =>
    refine fun F _ G state => (size_base hS hK hℓ (state.mono (by simp) le_rfl) inside).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left inside (Nat.cast_nonneg (α := ℝ) S), Nat.cast_nonneg (α := ℝ) S]
  | succ i ih =>
    have small' := (Θ_mono hK hℓ i.le_succ).trans small
    have Θ_pos := one_pos.trans_le (one_le_Θ hS hK hℓ (i + 1))
    have size := (next_level hS hK hℓ hB input small' (ih small')).sizeBound (x := 2 / Θ S K ℓ (i + 1)) (θ := θ)
      (by positivity) (by
        rw [show 2 / Θ S K ℓ (i + 1) * (Θ S K ℓ (i + 1) / 10) = 2 / 10 by field_simp, ← mul_div_assoc, le_div_iff₀ Θ_pos]
        have : Real.exp (2 / 10) ≤ 1.5 := by numerical
        linarith [mul_le_mul inside this (Real.exp_pos _).le zero_le_one])
    rwa [show 2 / Θ S K ℓ (i + 1) * (S * Θ S K ℓ (i + 1)) = 2 * S by field_simp] at size

end Radii

/-- With `K = ⌈(T/S)^(1/h)⌉`, the `h` levels reach `T` queries, and the slope stays below `Υ`. -/
theorem Parameters.exists_levels (p : Parameters M N T S h ℓ) (hℓ : 1 ≤ ℓ) :
    ∃ K, 1 ≤ K ∧ T ≤ K ^ h * S ∧ 9 * (S * Θ S K ℓ h) ≤ Υ T S h ℓ := by
  have S_pos : (0 : ℝ) < S := Nat.cast_pos.2 p.one_le_S
  have ratio : (1 : ℝ) ≤ T / S := (one_le_div S_pos).2 (by exact_mod_cast p.S_le_T)
  have root_ge : 1 ≤ (T / S : ℝ) ^ (1 / h : ℝ) := Real.one_le_rpow ratio (by positivity)
  have root : ((T / S : ℝ) ^ (1 / h : ℝ)) ^ h * S = T := by
    rw [one_div, Real.rpow_inv_natCast_pow (by linarith) (Nat.pos_iff_ne_zero.1 p.one_le_h), div_mul_cancel₀ _ S_pos.ne']
  rw [Υ, W]
  generalize (T / S : ℝ) ^ (1 / h : ℝ) = x at root root_ge
  have le_K := Nat.le_ceil x
  have K_le : ⌈x⌉₊ ≤ 3.072 * x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  generalize ⌈x⌉₊ = K at le_K K_le
  refine ⟨K, by exact_mod_cast root_ge.trans le_K, ?_, ?_⟩
  · have : (T : ℝ) ≤ K ^ h * S := by rw [← root]; gcongr
    exact_mod_cast this
  have ℓ_ge : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [show (S * T ^ 2 * K ^ 2 * (3072 * ℓ) ^ (2 * h + 4) : ℝ) = S * (T * K * (3072 * ℓ) ^ (h + 2)) ^ 2 by
    generalize (3072 * ℓ : ℝ) = c; ring, Real.sqrt_mul S_pos.le, Real.sqrt_sq (by positivity)]
  calc _ ≤ 3072 ^ 2 / 10 ^ 6 * ℓ * (S * (10000 * √S * (ℓ * K) * (1000 * (ℓ * (3.072 * x))) ^ h)) := by
        unfold Θ; gcongr; linarith
    _ = _ := by
      rw [← root, show 1000 * (ℓ * (3.072 * x)) = 3072 * ℓ * x by ring, mul_pow _ x, pow_add]
      generalize (3072 * ℓ : ℝ) ^ h = c
      ring

/-- **Proposition 6.15.** The first `2S` coefficients of the final state are at most `Υ^k / k!`. If `Υ ≥ 8MS` there is no need
for this, since everything that we deduce from it is then trivial. -/
theorem FinalState.coeffNorm_le [NeZero B] {G : (X → Y) → Ket E} (final : FinalState T S G) (p : Parameters M N T S h ℓ)
    (hX : Fintype.card X ≤ M) (hY : Fintype.card Y ≤ N) (hB : 1000 ≤ B) (B_le : B ≤ 1000 * M ^ 2)
    (nontrivial : Υ T S h ℓ < 8 * M * S) {k : ℕ} (k_le : k ≤ 2 * S) :
    (collisionDial X Y B).coeffNorm G k ≤ Υ T S h ℓ ^ k / k.factorial := by
  obtain ⟨D, space, state⟩ := final
  obtain ⟨M_ge, N_ge, hS, S_le, h_ge, log_le⟩ := id p
  have bound {m n t : ℕ} (hm : m ≤ M) (hn : n ≤ N) (ht : t ≤ T) : 4 * m * n * t ≤ 2 ^ ℓ := le_trans (by gcongr) log_le
  have sixteen := bound M_ge N_ge (hS.trans S_le)
  have hℓ : 1 ≤ ℓ := Nat.pos_of_ne_zero fun zero => by simp [zero] at sixteen
  obtain ⟨K, hK, reaches, le_Υ⟩ := p.exists_levels hℓ
  have S_ge : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have Θ_pos (i : ℕ) := one_pos.trans_le (one_le_Θ hS hK hℓ i)
  have Θ_le := le_mul_of_one_le_left (Θ_pos h).le S_ge
  replace k_le : (k : ℝ) ≤ 2 * S := by exact_mod_cast k_le
  rcases S_le.lt_or_eq with lt | eq
  · have small : Θ S K ℓ h ≤ 2 ^ ℓ := by
      have : (4 * M * 2 * S : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast bound le_rfl N_ge S_le
      linarith [Θ_pos h]
    have input : 10 ^ 7 * Fintype.card X ^ 2 * (6 * B * Fintype.card Y) ^ 2 ≤ (2 ^ ℓ) ^ 21 := by
      have M_le : M ≤ 2 ^ ℓ := le_trans (by omega) (bound le_rfl N_ge (hS.trans S_le))
      have N_le : N ≤ 2 ^ ℓ := le_trans (by omega) (bound M_ge le_rfl (hS.trans S_le))
      generalize 2 ^ ℓ = P at M_le N_le sixteen ⊢
      calc _ ≤ 10 ^ 7 * M ^ 2 * (6 * (1000 * M ^ 2) * N) ^ 2 := by gcongr
        _ = 36 * 10 ^ 13 * (M ^ 6 * N ^ 2) := by ring
        _ ≤ P ^ 11 * (16 * 16) * (M ^ 6 * N ^ 2) :=
          Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sixteen 11)))
        _ ≤ P ^ 11 * (P * P) * (P ^ 6 * P ^ 2) := by gcongr
        _ = _ := by ring
    obtain ⟨i, rfl⟩ : ∃ i, h = i + 1 := ⟨h - 1, by omega⟩
    replace small := (Θ_mono hK hℓ i.le_succ).trans small
    refine (((next_level hS hK hℓ hB input small (size_after_levels hS hK hℓ hB input small)).le
      (state.mono reaches (space lt))).2 k).trans ?_
    have pos := Θ_pos (i + 1)
    gcongr
    linarith [mul_le_mul_of_nonneg_left k_le pos.le]
  -- With unlimited memory the base case is enough. Use Cauchy's estimate on a circle of radius about `k / Υ`.
  rcases k.eq_zero_or_pos with rfl | k_pos
  · simp [(collisionDial X Y B).coeffNorm_zero state.isState]
  have pos := Θ_pos 0
  have k_pos' : (0 : ℝ) < k := Nat.cast_pos.2 k_pos
  refine ((collisionDial X Y B).coeffNorm_le_of_size (r := k / (2 * S) / Θ S K ℓ 0) (B := Real.exp (1 / 2) ^ k)
    (by positivity) (fun θ on => ?_) k).trans ?_
  · rw [eq_div_iff pos.ne'] at on
    refine (size_base hS hK hℓ (state.mono eq.ge le_rfl) (by rwa [on, div_le_one (by positivity)])).trans (le_of_eq ?_)
    rw [on, ← Real.exp_nat_mul]
    exact congrArg Real.exp (by field_simp)
  have two : Real.exp (1 / 2) ≤ 2 := by numerical
  calc _ = (Real.exp (1 / 2) * (2 * (S * Θ S K ℓ 0))) ^ k / k ^ k := by
        rw [← div_pow, ← div_pow]; exact congrArg (· ^ k) (by field_simp)
    _ ≤ _ := by
      refine div_le_div₀ (pow_nonneg (Υ_nonneg ..) k) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
        (by exact_mod_cast k.factorial_le_pow)
      linarith [mul_le_mul_of_nonneg_right two (show 0 ≤ S * Θ S K ℓ 0 by positivity), Θ_pos h,
        mul_le_mul_of_nonneg_left (Θ_mono (S := S) hK hℓ h.zero_le) (Nat.cast_nonneg (α := ℝ) S)]

end CollisionMemory
