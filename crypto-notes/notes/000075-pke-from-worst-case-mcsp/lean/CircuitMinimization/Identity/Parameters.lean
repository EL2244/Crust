import CircuitMinimization.Count.Logarithms
import CircuitMinimization.Identity.Tables
import Foundations.Math.ExpBounds

/-! # The size of the grid

Write L = log s and ℓ = log L. The grid has about L² cells on a side and about L / 8ℓ directions, so there are at most √s pairs of cells.
Hops have the length √L. Then the number of products is 2^O(s ℓ² / √L), and everything else is smaller. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset

theorem log₂_pow_le {x : ℝ} (pos : 0 < x) (large : 14 ^ 7 ≤ log₂ x) : log₂ x ^ 6 ≤ x := by
  have half : 1 / 2 ≤ Real.log 2 := le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos two_pos)
  have nonneg : 0 ≤ log₂ x := le_trans (by norm_num) large
  have natural : log₂ x * Real.log 2 = Real.log x := div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'
  calc log₂ x ^ 6 ≤ log₂ x ^ 6 * (log₂ x / 14 ^ 7) :=
        le_mul_of_one_le_right (by positivity) ((le_div_iff₀ (by norm_num)).2 (by rwa [one_mul]))
    _ = (log₂ x / 14) ^ 7 := by ring
    _ ≤ Real.exp (Real.log x / 7) ^ 7 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (Real.log x / 7), mul_le_mul_of_nonneg_left half nonneg]) 7
    _ = x := by rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (Real.log x / 7) = Real.log x by push_cast; ring, Real.exp_log pos]

theorem pow_le_two_pow {x : ℝ} {k m : ℕ} (pos : 0 < x) (h : k * log₂ x ≤ m) : x ^ k ≤ 2 ^ m := by
  rwa [← Real.rpow_natCast 2, ← Real.logb_le_iff_le_rpow one_lt_two (pow_pos pos k), Real.logb_pow]

theorem two_pow_le_pow {x : ℝ} {k m : ℕ} (pos : 0 < x) (h : m ≤ k * log₂ x) : 2 ^ m ≤ x ^ k := by
  rwa [← Real.rpow_natCast 2, ← Real.le_logb_iff_rpow_le one_lt_two (pow_pos pos k), Real.logb_pow]

/-- With M ≤ √s pairs of cells, 22 s arcs are enough. -/
theorem exists_room {s M : ℕ} (pos : 0 < M) (few : M ^ 2 ≤ s) :
    ∃ n₀ : ℕ, M * n₀ ≤ 22 * s ∧ ((10 * s : ℕ) : ℝ) / M + √(12 * (10 * s : ℕ)) ≤ n₀ := by
  have le : M ≤ s := (Nat.le_self_pow two_ne_zero M).trans few
  obtain ⟨n₀, lower, upper⟩ : ∃ n₀, 21 * s ≤ M * n₀ ∧ M * n₀ ≤ 22 * s :=
    ⟨21 * s / M + 1, (Nat.lt_mul_div_succ _ pos).le, by have := Nat.mul_div_le (21 * s) M; rw [mul_add]; omega⟩
  have posM : (0 : ℝ) < M := Nat.cast_pos.2 pos
  have few : (M : ℝ) ^ 2 ≤ s := by exact_mod_cast few
  have lower : 21 * (s : ℝ) ≤ M * n₀ := by exact_mod_cast lower
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (s : ℝ) = u * M := ⟨_, (div_mul_cancel₀ _ posM.ne').symm⟩
  rw [hu] at few lower
  have above : (M : ℝ) ≤ u := le_of_mul_le_mul_right (by rwa [← sq]) posM
  have enough : 21 * u ≤ n₀ := le_of_mul_le_mul_right (by linarith) posM
  have root : √(12 * (10 * (u * M))) ≤ 11 * u :=
    Real.sqrt_le_iff.2 ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left above (posM.le.trans above), sq_nonneg u]⟩
  refine ⟨n₀, upper, ?_⟩
  push_cast
  rw [hu, mul_div_assoc, mul_div_cancel_right₀ _ posM.ne']
  linarith

/-- The sides and the directions. -/
theorem exists_shape {L : ℝ} (pos : 0 < L) (two : 2 ≤ log₂ L) (small : 12 * log₂ L ≤ L) :
    ∃ Q J : ℕ, 2 ^ J = 4 ^ ⌈log₂ L⌉₊ ∧ 0 < Q ∧ L ^ 2 ≤ 2 ^ J ∧ 2 ^ J ≤ L ^ 3 ∧ Q ≤ L ∧ 4 * J * Q ≤ L ∧ L ≤ 24 * log₂ L * Q := by
  obtain ⟨J, side, lower, upper⟩ : ∃ J : ℕ, 2 ^ J = 4 ^ ⌈log₂ L⌉₊ ∧ 2 * log₂ L ≤ J ∧ J ≤ 3 * log₂ L :=
    ⟨2 * ⌈log₂ L⌉₊, pow_mul 2 2 _, by push_cast; linarith [Nat.le_ceil (log₂ L)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ log₂ L by linarith)]⟩
  have posJ : (0 : ℝ) < 4 * J := by linarith
  have one : 1 ≤ L / (4 * J) := (le_div_iff₀ posJ).2 (by linarith)
  have below := (le_div_iff₀ posJ).1 (Nat.floor_le (zero_le_one.trans one))
  have above := (div_le_iff₀ posJ).1 ((div_le_iff₀ two_pos).1 (Nat.div_two_lt_floor one).le)
  have posQ := Nat.floor_pos.2 one
  generalize ⌊L / (4 * J)⌋₊ = Q at below above posQ
  have nonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  exact ⟨Q, J, side, posQ, pow_le_two_pow pos (by push_cast; exact lower), two_pow_le_pow pos (by push_cast; exact upper),
    (le_mul_of_one_le_right nonneg (by linarith)).trans below, by linarith, by linarith [mul_le_mul_of_nonneg_left upper nonneg]⟩

/-- The number of products, in terms of r = √L and X = s / r. The choice of the arcs that hop outweighs all other guesses. -/
theorem logProducts_le {L r X N w : ℝ} {Q J : ℕ} (one : 1 ≤ r) (root : r * r = L) (three : 3 ≤ log₂ L) (huge : L ^ 5 ≤ X)
    (nonneg : 0 ≤ N) (few : N ≤ 22 * (X * r)) (bits : log₂ (N + 1) ≤ 2 * L) (hops : r ≤ w ∧ w ≤ 2 * r) (pos : 0 < Q)
    (side : r ≤ 2 ^ J ∧ 2 ^ J ≤ L ^ 3) (directions : Q ≤ L ∧ 4 * J * Q ≤ L ∧ L ≤ 24 * log₂ L * Q) :
    logProducts N Q (2 ^ J) w ≤ 2200 * (X * log₂ L ^ 2) := by
  have posQ : (0 : ℝ) < Q := Nat.cast_pos.2 pos
  have oneL : 1 ≤ L := root ▸ one_le_mul_of_one_le_of_one_le one one
  have oneX : 1 ≤ X := (one_le_pow₀ oneL).trans huge
  have logQ : log₂ Q ≤ log₂ L := Real.logb_le_logb_of_le one_lt_two posQ directions.1
  have logQ₀ : 0 ≤ log₂ Q := Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 pos)
  have grows : X ≤ X * log₂ L := le_mul_of_one_le_right (by linarith) (by linarith)
  have grows' : X * log₂ L ≤ X * log₂ L * log₂ L := le_mul_of_one_le_right (by linarith) (by linarith)
  have hopping : (w * N / Q + 1) * (log₂ Q + 3) ≤ 1057 * (X * log₂ L) * (2 * log₂ L) := by
    have : w * N / Q ≤ 1056 * (X * log₂ L) := (div_le_iff₀ posQ).2 <|
      calc w * N ≤ 2 * r * (22 * (X * r)) := mul_le_mul hops.2 few nonneg (by linarith)
        _ = 44 * X * L := by rw [← root]; ring
        _ ≤ 44 * X * (24 * log₂ L * Q) := mul_le_mul_of_nonneg_left directions.2.2 (by linarith)
        _ = _ := by ring
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have rank : 2 * 2 ^ J * N * Real.exp (-(w ^ 2 / (2 * Q))) ≤ 44 * X := by
    have long : L ≤ w * w := root ▸ mul_le_mul hops.1 hops.1 (by linarith) (by linarith [hops.1])
    have : (2 : ℝ) ^ (J + J) ≤ Real.exp (w ^ 2 / (2 * Q)) := (two_pow_le_exp _).trans
      (Real.exp_le_exp.2 ((le_div_iff₀ (by linarith)).2 (by push_cast; linarith [directions.2.1])))
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc 2 * 2 ^ J * N ≤ 2 * 2 ^ J * (22 * (X * 2 ^ J)) := mul_le_mul_of_nonneg_left
          (by linarith [mul_le_mul_of_nonneg_left side.1 (zero_le_one.trans oneX)]) (by positivity)
      _ = 44 * X * 2 ^ (J + J) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by linarith)
  have traffic : Q * 2 ^ J * log₂ (N + 1) ≤ L * L ^ 3 * (2 * L) :=
    have : 0 ≤ L := by linarith
    mul_le_mul (mul_le_mul directions.1 side.2 (by positivity) this) bits (Real.logb_nonneg one_lt_two (by linarith)) (by positivity)
  have direction : log₂ L ≤ X * log₂ L := le_mul_of_one_le_left (by linarith) oneX
  refine (add_le_add (add_le_add (add_le_add hopping rank) traffic) logQ).trans ?_
  linarith

/-- The length of a constraint. -/
theorem exists_length {c n s N : ℕ} (one : 1 ≤ c) (pos : 0 < s) (large : 20 ≤ log₂ s) (inputs : n ≤ s ^ c) (few : N ≤ 22 * s) :
    ∃ B : ℕ, 2 ^ 8 * (n + 2 + N) ^ 2 ≤ 2 ^ B ∧ ((N * B : ℕ) : ℝ) ≤ 80 * c * s * log₂ s := by
  have longer : log₂ s ≤ c * log₂ s := le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.2 one)
  have power : s ^ c ≤ 2 ^ ⌈c * log₂ s⌉₊ := by exact_mod_cast pow_le_two_pow (Nat.cast_pos.2 pos) (Nat.le_ceil (c * log₂ s))
  have round := Nat.ceil_lt_add_one (show 0 ≤ c * log₂ s by linarith)
  generalize ⌈c * log₂ s⌉₊ = b at power round
  refine ⟨8 + (b + 5) * 2, ?_, ?_⟩
  · have := Nat.le_self_pow (show c ≠ 0 by omega) s
    rw [pow_add, pow_mul, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  · have few : (N : ℝ) ≤ 22 * s := by exact_mod_cast few
    have nonneg : (0 : ℝ) ≤ s * (c * log₂ s) := mul_nonneg (Nat.cast_nonneg s) (by linarith)
    rw [Nat.cast_mul]
    refine (mul_le_mul few (show _ ≤ 3 * (c * log₂ s) by push_cast; linarith) (Nat.cast_nonneg _) (by positivity)).trans ?_
    linarith

/-- For large s there is a grid that fits the budget g = s ℓ³ / √L. -/
theorem exists_fits {c n s : ℕ} (one : 1 ≤ c) (inputs : n ≤ s ^ c) (large : 46 ≤ s) (largeL : 14 ^ 7 ≤ log₂ s)
    (largeℓ : 14 ^ 7 + 80 * c ≤ log₂ (log₂ s)) :
    ∃ Q J n₀ w B, Fits n s Q J n₀ w B ⌊s * log₂ (log₂ s) ^ 3 / √(log₂ s)⌋₊ ∧ 2 ^ J = 4 ^ ⌈log₂ (log₂ s)⌉₊ ∧
      ((arcs Q J n₀ * B : ℕ) : ℝ) ≤ 80 * c * s * log₂ s := by
  have c₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have large' : (46 : ℝ) ≤ s := by exact_mod_cast large
  have pos : (0 : ℝ) < s := by linarith
  have oneL : 1 ≤ log₂ s := by linarith
  have oneℓ : 1 ≤ log₂ (log₂ s) := by linarith
  have small : 12 * log₂ (log₂ s) ≤ log₂ s := le_trans ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans
    ((sq _).ge.trans (pow_le_pow_right₀ oneℓ (by omega)))) (log₂_pow_le (by linarith) (by linarith))
  obtain ⟨Q, J, side, posQ, sideLower, sideUpper, directions⟩ := exists_shape (L := log₂ s) (by linarith) (by linarith) small
  obtain ⟨n₀, few, room⟩ := exists_room (s := s) (M := 4 ^ (J * Q)) (by positivity) (by
    have : 2 ^ (2 * (J * Q) * 2) ≤ s ^ 1 := by
      exact_mod_cast two_pow_le_pow (k := 1) (m := 2 * (J * Q) * 2) pos (by push_cast; linarith [directions.2.1])
    rwa [pow_one, pow_mul, pow_mul 2 2] at this)
  have few : arcs Q J n₀ ≤ 22 * s := few
  obtain ⟨B, constraints, short⟩ := exists_length one (by omega) (by linarith) inputs few
  have few' : (arcs Q J n₀ : ℝ) ≤ 22 * s := by exact_mod_cast few
  have arcs₀ : (0 : ℝ) ≤ arcs Q J n₀ := Nat.cast_nonneg _
  have bits {y : ℝ} (pos' : 0 < y) (le : y ≤ 46 * s) : log₂ y ≤ 2 * log₂ s :=
    (Real.logb_le_logb_of_le one_lt_two pos' (le.trans ((mul_le_mul_of_nonneg_right large' pos.le).trans (sq _).ge))).trans
      (by rw [Real.logb_pow, Nat.cast_ofNat])
  -- Everything is measured in units of X = s / √L.
  have root := Real.mul_self_sqrt (zero_le_one.trans oneL)
  have oneR := Real.one_le_sqrt.2 oneL
  generalize √(log₂ s) = r at root oneR
  have posR : 0 < r := by linarith
  have rootLe : r ≤ log₂ s := (le_mul_of_one_le_right posR.le oneR).trans root.le
  obtain ⟨X, unit⟩ : ∃ X : ℝ, (s : ℝ) = X * r := ⟨_, (div_mul_cancel₀ _ posR.ne').symm⟩
  have huge : log₂ s ^ 5 ≤ X := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left rootLe (pow_nonneg (by linarith) 5)).trans
    ((pow_succ _ 5).ge.trans ((log₂_pow_le pos largeL).trans unit.le))) posR
  have logLe : log₂ s ≤ X := ((pow_one _).ge.trans (pow_le_pow_right₀ oneL (by omega))).trans huge
  have X₀ : 0 ≤ X := by linarith
  have grows : X ≤ X * log₂ (log₂ s) ^ 2 := le_mul_of_one_le_right X₀ (one_le_pow₀ oneℓ)
  have rootLeSide : r ≤ 2 ^ J := rootLe.trans (((pow_one _).ge.trans (pow_le_pow_right₀ oneL (by omega))).trans sideLower)
  have budget : 2200 * (X * log₂ (log₂ s) ^ 2) + 80 * c * X ≤ ⌊s * log₂ (log₂ s) ^ 3 / r⌋₊ := by
    have value : s * log₂ (log₂ s) ^ 3 / r = X * log₂ (log₂ s) ^ 2 * log₂ (log₂ s) :=
      (div_eq_iff posR.ne').2 ((congrArg (· * log₂ (log₂ s) ^ 3) unit).trans (by ring))
    have floor := Nat.lt_floor_add_one (s * log₂ (log₂ s) ^ 3 / r)
    have := value.ge.trans floor.le
    linarith only [this, mul_le_mul_of_nonneg_left largeℓ (X₀.trans grows), mul_le_mul_of_nonneg_left grows c₀, grows, logLe, oneL]
  generalize ⌊s * log₂ (log₂ s) ^ 3 / r⌋₊ = g at budget
  have cX : 0 ≤ c * X := mul_nonneg c₀ X₀
  refine ⟨Q, J, n₀, ⌈r⌉₊, B, ⟨by omega, posQ, Nat.lt_ceil.2 (by simpa using posR), room, constraints, ?_, ?_, ?_⟩, side, short⟩
  · exact (logProducts_le oneR root (by linarith) huge arcs₀ (by linarith) (bits (by linarith) (by linarith))
      ⟨Nat.le_ceil r, by linarith [Nat.ceil_lt_add_one posR.le]⟩ posQ ⟨rootLeSide, sideUpper⟩ directions).trans (by linarith)
  · rw [← Nat.cast_le (α := ℝ)]
    calc _ ≤ 80 * c * s * log₂ s := short
      _ = 80 * c * X * (r * log₂ s) := (congrArg (80 * c * · * log₂ s) unit).trans (by ring)
      _ ≤ g * 2 ^ J := mul_le_mul (by linarith) ((mul_le_mul_of_nonneg_right rootLe (by linarith)).trans
          ((sq _).ge.trans sideLower)) (mul_nonneg posR.le (by linarith)) (Nat.cast_nonneg g)
      _ = _ := by push_cast; rfl
  · have ends : ((2 ^ (2 * arcs Q J n₀ / 2 ^ J) : ℕ) : ℝ) ≤ 2 ^ (44 * X) := pow_le_two_rpow two_pos (by
      rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]
      refine Nat.cast_div_le.trans ((div_le_iff₀ (by positivity)).2 ?_)
      push_cast
      linarith [mul_le_mul_of_nonneg_left rootLeSide X₀])
    have gates : ((2 * arcs Q J n₀ + 2 : ℕ) : ℝ) ≤ 2 ^ (2 * log₂ s) :=
      (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).1 (bits (by positivity) (by push_cast; linarith))
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    refine (mul_le_mul ends gates (Nat.cast_nonneg _) (Real.rpow_nonneg zero_le_two _)).trans ?_
    rw [← Real.rpow_add two_pos, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end CircuitMinimization.Identity
