import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb
import VariableDensity.Definitions

/-!
# The parameters (Section 2.8, and the start of Section 4)

Let `s = log N`. The masks keep strings of `l = ⌊(1 - γ) s / 2⌋` bits, and there are `J = ⌊γ s / (9 log s)⌋` blocks of at
most `γ s / 4` bits. The address of an entry then has `s` bits in all:

* `(1 - γ) s` for the strings of the two stacks,
* `γ s / 2` for two guesses, that of the table and that of the lock which is being opened,
* `γ s / 3` for the names of the `J` keys in transit,
* `γ s / 6` for everything that is polynomial in `s`.
-/

noncomputable section
namespace VariableDensity
open Real

/-- Parameters with which the reduction fits into rows of length `N`. -/
structure Parameters (γ : ℝ) (N w D : ℕ) (L : ℝ) where
  /-- A mask uses the strings of at most `l` bits. -/
  l : ℕ
  /-- The short strings have at most `l₀ = a + 1` bits. -/
  a : ℕ
  /-- They form `J = n + 1` blocks. -/
  n : ℕ
  /-- A block has `g` strings of each length from 2 to `l₀`. -/
  g : ℕ
  /-- A lock holds `R` copies of each share. -/
  R : ℕ
  /-- `Q` bounds the small parameters, and `Q ^ 20` stands for the paper's `s ^ O(1)`. -/
  Q : ℕ
  w_pos : 0 < w
  /-- The function has all the strings that a mask uses. -/
  masks : 0 < l ∧ l ≤ D
  /-- The short strings predict seven labels in eight, and the function has them too. -/
  short : 8 * w ≤ 2 ^ (a + 1) ∧ a + 1 ≤ D
  /-- The blocks have room for the short strings. -/
  blocks : w ≤ (n + 1) * g
  /-- A majority is wrong with probability at most `2 ^ (-L)`. -/
  copies : 0 < R ∧ exp (-(R / 8)) ≤ 2 ^ (-L)
  small : w * l + 1 ≤ Q ∧ 2 ^ (a + 3) ≤ Q ∧ n + 1 ≤ Q ∧ g ≤ Q ∧ R + 1 ≤ Q
  /-- A row has room for a small factor, the names of the keys in transit, two guesses and two strings. -/
  length : Q ^ 20 * (w * l + 1) ^ (n + 1) * (2 ^ (g * a * (a + 1))) ^ 2 * (2 ^ l) ^ 2 ≤ N
  /-- The secret is light enough. -/
  weight : (Q ^ 20 * (w * l + 1) ^ (n + 1) : ℕ) ≤ (N : ℝ) ^ γ
  /-- Its masks have little enough noise in all. -/
  noise : (Q ^ 20 * (w * l + 1) ^ (n + 1) : ℕ) ≤ (N : ℝ) ^ (γ - 1 / 2) * 2 ^ l

/-! ## Counting bits -/

/-- `x` things can be numbered with `b` bits. -/
def FitsIn (x : ℕ) (b : ℝ) : Prop := x ≤ (2 : ℝ) ^ b

namespace FitsIn
variable {x y : ℕ} {b c : ℝ}

theorem mono (h : FitsIn x b) (le : b ≤ c) : FitsIn x c := le_trans h (rpow_le_rpow_of_exponent_le one_le_two le)

theorem two_pow (n : ℕ) : FitsIn (2 ^ n) n := by simp [FitsIn]

theorem mul (hx : FitsIn x b) (hy : FitsIn y c) : FitsIn (x * y) (b + c) := by
  rw [FitsIn, Nat.cast_mul, rpow_add two_pos]
  exact mul_le_mul hx hy y.cast_nonneg (by positivity)

theorem pow (hx : FitsIn x b) (n : ℕ) : FitsIn (x ^ n) (b * n) := by
  rw [FitsIn, Nat.cast_pow, rpow_mul zero_le_two, rpow_natCast]
  exact pow_le_pow_left₀ x.cast_nonneg hx n

end FitsIn

/-! ## The choice

Below, `N = 2 ^ s` and `s = 2 ^ t`. -/

variable {γ s t L : ℝ} {N w D : ℕ}

theorem exists_quotient {x d : ℝ} (nonneg : 0 ≤ x) (pos : 0 < d) : ∃ n : ℕ, n * d ≤ x ∧ x < (n + 1) * d :=
  ⟨⌊x / d⌋₊, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one _)⟩

/-- With `l₀ = ⌈log w⌉ + 3 ≤ 2 log s`, the short strings predict seven labels in eight. -/
theorem exists_short (s_eq : s = 2 ^ t) (pos : (1 : ℝ) ≤ w) (w_le : 16 * w ≤ s ^ 2) :
    ∃ a : ℕ, 8 * w ≤ 2 ^ (a + 1) ∧ a + 1 ≤ 2 * t ∧ 2 ^ (a + 3) ≤ 4 * s ^ 2 := by
  have above := le_pow_natCeil_logb one_lt_two w
  have below := pow_natCeil_logb_lt one_lt_two pos
  generalize ⌈logb 2 w⌉₊ = i at above below
  have few : (2 : ℝ) ^ (i + 3) ≤ s ^ 2 := by rw [pow_add]; linarith
  refine ⟨i + 2, ?_, ?_, by rw [pow_add, pow_add]; linarith⟩
  · have : w ≤ 2 ^ i := mod_cast above
    rw [pow_add, pow_add]
    omega
  · rw [s_eq, ← rpow_natCast, ← rpow_natCast, ← rpow_mul zero_le_two, rpow_le_rpow_left_iff one_lt_two] at few
    push_cast at few ⊢
    linarith

/-- The bound on `w` in Proposition 3.6 is what lets the short strings fit into few blocks of few bits. -/
theorem exists_blocks (one : 1 ≤ t) (large : 1000 * t ^ 2 ≤ γ * s) (w_le : w * (200 * t ^ 3) ≤ (γ * s) ^ 2) :
    ∃ n g : ℕ, w ≤ (n + 1) * g ∧ (n + 1) * (9 * t) ≤ γ * s ∧ g * (16 * t ^ 2) ≤ γ * s := by
  have t_le : t ≤ t ^ 2 := le_self_pow₀ one two_ne_zero
  obtain ⟨n, _, _⟩ := exists_quotient (x := γ * s - 9 * t) (d := 9 * t) (by linarith) (by linarith)
  obtain ⟨g, narrow, _⟩ := exists_quotient (x := γ * s) (d := 16 * t ^ 2) (by linarith) (by linarith)
  have room : γ * s * (γ * s) ≤ (n + 1) * (10 * t) * (g * (20 * t ^ 2)) := by apply mul_le_mul <;> linarith
  have fits : (w : ℝ) ≤ (n + 1) * g := le_of_mul_le_mul_right (a := 200 * t ^ 3) (by linarith) (by positivity)
  exact ⟨n, g, mod_cast fits, by linarith, narrow⟩

/-- `R = 16 ⌈s²⌉ + 1` copies make a majority reliable enough. -/
theorem exists_copies (L_le : L ≤ s ^ 2) : ∃ R : ℕ, (0 < R ∧ exp (-(R / 8)) ≤ 2 ^ (-L)) ∧ R ≤ 16 * s ^ 2 + 17 := by
  have above := Nat.le_ceil (s ^ 2)
  have below := Nat.ceil_lt_add_one (sq_nonneg s)
  have nats : log 2 * L ≤ s ^ 2 :=
    (mul_le_mul_of_nonneg_left L_le log_two_pos.le).trans (mul_le_of_le_one_left (sq_nonneg s) log_two_lt_one.le)
  refine ⟨16 * ⌈s ^ 2⌉₊ + 1, ⟨Nat.succ_pos _, ?_⟩, by push_cast; linarith⟩
  rw [rpow_def_of_pos two_pos, exp_le_exp]
  push_cast
  linarith [sq_nonneg s]

theorem exists_parameters (half : γ < 1 / 2) (N_eq : N = (2 : ℝ) ^ s) (s_eq : s = 2 ^ t) (one : 1 ≤ t)
    (large : 1000 * t ^ 2 ≤ γ * s) (le_w : s ≤ w) (w_le : w * (200 * t ^ 3) ≤ (γ * s) ^ 2) (le_D : s / 2 ≤ D)
    (L_le : L ≤ s ^ 2) : Nonempty (Parameters γ N w D L) := by
  have t_le : t ≤ t ^ 2 := le_self_pow₀ one two_ne_zero
  have s_pos : 0 < s := s_eq ▸ rpow_pos_of_pos two_pos t
  have γ_s := mul_le_mul_of_nonneg_right half.le s_pos.le
  have s_large : 2000 ≤ s := by linarith only [one, t_le, large, γ_s]
  have w_pos : (1 : ℝ) ≤ w := by linarith only [s_large, le_w]
  have w_small : 16 * w ≤ s ^ 2 := by
    have : (γ * s) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (le_trans (by positivity) large) (by linarith only [γ_s, s_pos]) 2
    linarith only [this, w_le, w_pos, le_mul_of_one_le_right w.cast_nonneg (one_le_pow₀ (n := 3) one)]
  -- The parameters. All the small ones are at most `Q = s³`.
  obtain ⟨l, l_le, lt_l⟩ := exists_quotient (x := s - γ * s) (by linarith only [γ_s, s_pos]) two_pos
  obtain ⟨a, predicts, a_le, a_small⟩ := exists_short s_eq w_pos w_small
  obtain ⟨n, g, blocks, few, narrow⟩ := exists_blocks one large w_le
  obtain ⟨R, copies, R_small⟩ := exists_copies L_le
  have l_small : l ≤ s / 2 := by linarith only [l_le, large, sq_nonneg t]
  have below_Q {x : ℕ} (h : x ≤ 16 * s ^ 2 + 18 ∨ x ≤ s) : x ≤ ⌊s ^ 3⌋₊ := Nat.le_floor <| by
    have square := mul_le_mul_of_nonneg_right s_large s_pos.le
    rcases h with h | h <;> linarith only [h, s_large, square, mul_le_mul_of_nonneg_right square s_pos.le]
  have small : w * l + 1 ≤ ⌊s ^ 3⌋₊ ∧ 2 ^ (a + 3) ≤ ⌊s ^ 3⌋₊ ∧ n + 1 ≤ ⌊s ^ 3⌋₊ ∧ g ≤ ⌊s ^ 3⌋₊ ∧ R + 1 ≤ ⌊s ^ 3⌋₊ := by
    refine ⟨Nat.le_floor ?_, below_Q (.inl ?_), below_Q (.inr ?_), below_Q (.inr ?_), below_Q (.inl ?_)⟩ <;> try push_cast
    · linarith only [mul_le_mul w_small l_small l.cast_nonneg (sq_nonneg s), pow_le_pow_left₀ (by norm_num) s_large 3]
    · linarith only [a_small, sq_nonneg s]
    · linarith only [few, γ_s, s_pos, le_mul_of_one_le_right (n.cast_add_one_pos (α := ℝ)).le one]
    · linarith only [narrow, γ_s, s_pos, le_mul_of_one_le_right g.cast_nonneg (one.trans t_le)]
    · linarith only [R_small]
  -- The count of bits.
  have Q : FitsIn ⌊s ^ 3⌋₊ (t * (3 : ℕ)) :=
    (Nat.floor_le (by positivity)).trans_eq (by rw [rpow_mul zero_le_two, rpow_natCast, ← s_eq])
  have paths : FitsIn (⌊s ^ 3⌋₊ ^ 20 * (w * l + 1) ^ (n + 1)) (γ * s / 2 - 1) :=
    ((Q.pow 20).mul (.pow (le_trans (Nat.cast_le.2 small.1) Q) _)).mono (by push_cast; linarith only [few, large, t_le, one])
  have guesses : FitsIn (2 ^ (g * a * (a + 1))) (γ * s / 4) := (FitsIn.two_pow _).mono <| by
    have : (g : ℝ) * a * (a + 1) ≤ g * (2 * t) * (2 * t) := by gcongr; linarith only [a_le]
    push_cast
    linarith only [this, narrow]
  refine ⟨{ l, a, n, g, R, blocks, copies, small, Q := _, w_pos := mod_cast w_pos,
            masks := ⟨?_, ?_⟩, short := ⟨predicts, ?_⟩, length := ?_, weight := ?_, noise := ?_ }⟩
  · exact Nat.cast_pos.1 (by linarith only [lt_l, γ_s, s_large] : (0 : ℝ) < l)
  · exact Nat.cast_le.1 (l_small.trans le_D)
  · exact_mod_cast (by linarith only [a_le, one, t_le, large, γ_s, le_D] : (a : ℝ) + 1 ≤ D)
  · rw [← Nat.cast_le (α := ℝ), N_eq]
    exact ((paths.mul (guesses.pow 2)).mul ((FitsIn.two_pow l).pow 2)).mono (by push_cast; linarith only [l_le])
  · rw [N_eq, ← rpow_mul zero_le_two]
    exact paths.mono (by linarith only [large, sq_nonneg t])
  · rw [N_eq, ← rpow_mul zero_le_two, ← rpow_natCast 2 l, ← rpow_add two_pos]
    exact paths.mono (by linarith only [lt_l])

/-- The two bounds on `w` are compatible only if `s` is large. -/
theorem large_of_width (pos : 0 < γ) (half : γ < 1 / 2) (s_eq : s = 2 ^ t) (one : 1 ≤ t) (le_w : s ≤ w)
    (w_le : w * (200 * t ^ 3) ≤ (γ * s) ^ 2) : 1000 * t ^ 2 ≤ γ * s := by
  have s_pos : 0 < s := s_eq ▸ rpow_pos_of_pos two_pos t
  have cube : 200 * t ^ 3 ≤ γ * (γ * s) := le_of_mul_le_mul_left (a := s)
    (by linarith only [w_le, mul_le_mul_of_nonneg_right le_w (by positivity : 0 ≤ 200 * t ^ 3)]) s_pos
  have halved := mul_le_mul_of_nonneg_right half.le (mul_pos pos s_pos).le
  have three : 3 ≤ t := (rpow_le_rpow_left_iff one_lt_two).1 <| by
    rw [← s_eq, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
    linarith only [cube, halved, mul_le_mul_of_nonneg_right half.le s_pos.le, one_le_pow₀ (n := 3) one]
  linarith only [cube, halved, mul_le_mul_of_nonneg_right three (sq_nonneg t), sq_nonneg t]

/-- **Under the hypotheses of Proposition 3.6, suitable parameters exist.** -/
theorem parameters_of_width (pos : 0 < γ) (half : γ < 1 / 2) (four : 4 ≤ N) (le_w : lg N ≤ w)
    (w_le : w ≤ γ ^ 2 * lg N ^ 2 / (200 * lg (lg N) ^ 3)) (le_D : lg N / 2 ≤ D) (L_le : L ≤ lg N ^ 2) :
    Nonempty (Parameters γ N w D L) := by
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have two : 2 ≤ lg N := by
    exact_mod_cast (le_logb_iff_pow_le (k := 2) one_lt_two N_pos).2 (by norm_num; exact_mod_cast four)
  have one : 1 ≤ lg (lg N) := one_le_logb one_lt_two two
  have s_eq : lg N = 2 ^ lg (lg N) := (two_rpow_logb (by linarith)).symm
  rw [le_div_iff₀ (by positivity), ← mul_pow] at w_le
  exact exists_parameters half (two_rpow_logb N_pos).symm s_eq one (large_of_width pos half s_eq one le_w w_le) le_w w_le
    le_D L_le

end VariableDensity
