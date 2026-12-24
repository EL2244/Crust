import ShortCollisions.Statements
import ShortCollisions.Sponge.Bound
import Shared.LinearAlgebra.Logb

/-!
# The theorems on the sponge

Both come from one bound, with a choice of how far below a vertex we look (`d`) and how large a good tree may be (`n`). For two
blocks `d = 0`. Then accidents do not matter and the hint describes no trees, so `n` can be as large as `T` and no unwanted term is
left.
-/

noncomputable section
namespace ShortCollisions
open Real Cryptography Fintype

namespace Sponge
variable {G : Type} [AddCommGroup G] [Fintype G] {N S T B d : ℕ} [NeZero N] {n : ℝ}

variable (G N) in
theorem four_mul_le : 4 * (N : ℝ) ≤ 4 * N ^ 2 * card G :=
  le_trans (by linarith [le_self_pow₀ (Nat.one_le_cast.2 (NeZero.pos N) : (1 : ℝ) ≤ N) two_ne_zero])
    (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 card_pos))

variable (G N) in
theorem one_le_lg : 1 ≤ lg (4 * N ^ 2 * card G) :=
  one_le_logb one_lt_two (by linarith [four_mul_le G N, (Nat.one_le_cast.2 (NeZero.pos N) : (1 : ℝ) ≤ N)])

variable (G N S T B) in
/-- The conjectured bound dominates each of its parts. -/
theorem le_spongeStb : (S : ℝ) * T * B / N + T ^ 2 / N ≤ spongeStb (card G) N S T B ∧
    (T : ℝ) ^ 2 / card G ≤ spongeStb (card G) N S T B :=
  have pos : 0 < min (N : ℝ) (card G) := lt_min (Nat.cast_pos.2 (NeZero.pos N)) (Nat.cast_pos.2 card_pos)
  ⟨add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) pos (min_le_left _ _)),
    le_add_of_nonneg_of_le (by positivity) (div_le_div_of_nonneg_left (sq_nonneg _) pos (min_le_right _ _))⟩

variable (G N S T B) in
theorem spongeStb_nonneg : 0 ≤ spongeStb (card G) N S T B := le_trans (by positivity) (le_spongeStb G N S T B).2

variable (G N) in
theorem le_exp_lg : 4 * (N : ℝ) ^ 2 * card G ≤ exp (lg (4 * N ^ 2 * card G)) := by
  have large : 1 ≤ 4 * (N : ℝ) ^ 2 * card G := by linarith [four_mul_le G N, (Nat.one_le_cast.2 (NeZero.pos N) : (1 : ℝ) ≤ N)]
  exact (le_exp_log _).trans (exp_le_exp.2 (log_le_logb_two large))

/-- If the conjectured bound is small, the parameters are in the range of the proof. -/
theorem range_of_small (adm : Admissible N S T B) (small : 2 ^ 20 * (lg (4 * N ^ 2 * card G) * spongeStb (card G) N S T B) ≤ 1) :
    Range (card G) N S (3 * T) (2 * lg (4 * N ^ 2 * card G)) := by
  have hl := one_le_lg G N
  obtain ⟨vertices, labels⟩ := le_spongeStb G N S T B
  have total : 2 ^ 20 * (S * T * B + T ^ 2) ≤ N := by
    have : 2 ^ 20 * ((S : ℝ) * T * B + T ^ 2) / N ≤ 1 := by
      linear_combination 2 ^ 20 * vertices + 2 ^ 20 * le_mul_of_one_le_left (spongeStb_nonneg G N S T B) hl + small
    exact_mod_cast (div_le_one (Nat.cast_pos.2 (NeZero.pos N))).1 this
  have blocks : S * T ≤ S * T * B := Nat.le_mul_of_pos_right _ adm.blocks_pos
  refine ⟨adm.advice_pos, by linarith [adm.blocks_pos, adm.blocks_le], by linarith, ?_, ?_, ?_,
    (le_exp_lg G N).trans (exp_le_exp.2 (by linarith))⟩
  · rw [mul_left_comm S]; omega
  · rw [mul_pow]; omega
  · rw [← div_le_one (Nat.cast_pos.2 card_pos)]
    push_cast
    linear_combination 18432 * mul_le_mul_of_nonneg_left labels (zero_le_one.trans hl) + 9 / 512 * small

/-- **The bound behind both theorems.** -/
theorem advantage_le (adm : Admissible N S T B) (short : B ≤ d + 2) (trees : TreeSize N S (3 * T) B d n) :
    (spongeGame G N B).advantage S T ≤ 2 ^ 90 * lg (4 * N ^ 2 * card G) ^ 5 * spongeStb (card G) N S T B +
      (27648 * (ind (d ≠ 0) * (S ^ 2 * T ^ 3 / N ^ 2)) + 144 * (S * T ^ 2 / N / n)) := by
  have hl := one_le_lg G N
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have nonneg := spongeStb_nonneg G N S T B
  have extra : 0 ≤ 27648 * (ind (d ≠ 0) * ((S : ℝ) ^ 2 * T ^ 3 / N ^ 2)) + 144 * (S * T ^ 2 / N / n) := by
    have := ind_nonneg (d ≠ 0)
    have := trees.pos
    positivity
  have one := le_mul_of_one_le_left nonneg hl
  have five := mul_le_mul_of_nonneg_right (le_self_pow₀ hl (n := 5) (by omega)) nonneg
  -- There is nothing to prove unless the conjectured bound is small and the adversary wins with probability above `1 / N`.
  obtain large | small := le_total 1 (2 ^ 20 * (lg (4 * N ^ 2 * card G) * spongeStb (card G) N S T B))
  · exact (Game.advantage_le_one _ S T).trans (by linarith)
  refine Game.advantage_le _ (by linarith) fun A => ?_
  have le_one := (spongeGame G N B).success_le_one A
  obtain tiny | ε_large := le_total ((spongeGame G N B).success A) (1 / N)
  · have : (1 : ℝ) / N ≤ T ^ 2 / N :=
      div_le_div_of_nonneg_right (one_le_pow₀ (Nat.one_le_cast.2 (adm.blocks_pos.trans adm.blocks_le))) hN.le
    have : (0 : ℝ) ≤ S * T * B / N := by positivity
    linarith [(le_spongeStb G N S T B).1]
  have pos := (one_div_pos.2 hN).trans_le ε_large
  -- Trade the advice for offline runs.
  obtain ⟨finder, moment⟩ := exists_finder_of_advice bothWays (construction G (Fin N)) adm.blocks_le A pos.le le_rfl
  obtain ⟨off, helps⟩ := exists_offline (randomPermutation G (Fin N)) finder.run
    (fun F => finder.Wins (construction G (Fin N)) (bothWays F)) (half_pos pos) adm.advice_pos
    (fun _ _ _ view => finder.wins_of_view_eq _ view) moment (L := 2 * lg (4 * N ^ 2 * card G)) (by linarith) (by
      have : exp (-lg (4 * N ^ 2 * card G)) ≤ (spongeGame G N B).success A / 4 := by
        rw [exp_neg]
        exact (inv_anti₀ (by positivity) ((four_mul_le G N).trans (le_exp_lg G N))).trans (by linear_combination ε_large / 4)
      rw [two_mul, neg_add, exp_add]
      linear_combination mul_self_le_mul_self (exp_pos _).le this)
  -- Bound the chance of the online run, which makes `3 T` queries.
  have chance := helps.trans (chance_le (d := d) (n := n) (by simpa using range_of_small adm small) (by simpa using trees)
    off finder adm.blocks_pos short)
  have triple : spongeStb (card G) N S (3 * T) B ≤ 2 ^ 10 * spongeStb (card G) N S T B := by
    have : (0 : ℝ) ≤ S * T * B / N := by positivity
    simp only [spongeStb, Nat.cast_mul, Nat.cast_ofNat] at nonneg ⊢
    linear_combination 6 * this + 1015 * nonneg
  simp only [card_fin, Nat.cast_mul, Nat.cast_ofNat] at chance
  linear_combination 4 * chance + 2 ^ 80 * mul_le_mul_of_nonneg_left triple (pow_nonneg (zero_le_one.trans hl) 5)

/-- For longer messages the trees must be smaller by a factor of about `κ w`, where `κ = S T² / N`. -/
theorem advantage_le_of_factor (adm : Admissible N S T B) {w : ℝ} (one_le : 1 ≤ w) (large : B ≤ w ∨ T ≤ w * S) :
    (spongeGame G N B).advantage S T ≤
      2 ^ 91 * lg (4 * N ^ 2 * card G) ^ 5 * spongeStb (card G) N S T B + 2 ^ 91 * w * (S ^ 2 * T ^ 3 / N ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (adm.blocks_pos.trans adm.blocks_le)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = S * T ^ 2 / N := ⟨_, rfl⟩
  have κ_nonneg : 0 ≤ κ := by rw [hκ]; positivity
  have κ_mul : κ * N = S * T ^ 2 := (eq_div_iff hN.ne').1 hκ
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = T / (1 + 9 * κ * w) := ⟨_, rfl⟩
  have pos : 0 < n := by rw [hn]; positivity
  have total : n * (1 + 9 * κ * w) = T := (eq_div_iff (by positivity)).1 hn
  have noted : ind (B ≠ 0) * n = n := by rw [ind_of (Nat.one_le_iff_ne_zero.1 adm.blocks_pos), one_mul]
  have less := le_mul_of_one_le_right (by positivity : 0 ≤ n * κ) one_le
  have : 0 ≤ n * κ := by positivity
  -- With trees of this size, the run sees few labels and the hint is short.
  have trees : TreeSize N S (3 * T) B B n := by
    refine ⟨pos, by push_cast; linarith, ?_, ?_⟩ <;> rw [noted] <;> push_cast
    · have : 3 * κ * n ≤ T := by linarith
      exact le_of_mul_le_mul_right (by linear_combination (N : ℝ) * this - 3 * n * κ_mul) hT
    · have room : (T : ℝ) * B ≤ (S * B + 3 * T) * w := by
        have : 0 ≤ (S : ℝ) * B * w ∧ 0 ≤ (T : ℝ) * w := ⟨by positivity, by positivity⟩
        obtain h | h := large
        · linarith [mul_le_mul_of_nonneg_left h hT.le]
        · linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B)]
      have : 9 * κ * n * B ≤ S * B + 3 * T :=
        le_of_mul_le_mul_right (by linear_combination room + (B : ℝ) * total + (B : ℝ) * pos.le) (one_pos.trans_le one_le)
      linear_combination (N : ℝ) * this - 9 * n * B * κ_mul
  -- The roots of larger trees give the unwanted term.
  have roots : (S : ℝ) * T ^ 2 / N / n = S * T / N + 9 * w * (S ^ 2 * T ^ 3 / N ^ 2) := by
    rw [hn, div_div_eq_mul_div, div_eq_iff hT.ne', hκ]; ring
  have bound := advantage_le (G := G) adm (Nat.le_add_right B 2) trees
  have extra : (0 : ℝ) ≤ S ^ 2 * T ^ 3 / N ^ 2 := by positivity
  have blocks : (S : ℝ) * T / N ≤ S * T * B / N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 adm.blocks_pos)) hN.le
  have : (0 : ℝ) ≤ T ^ 2 / N := by positivity
  have nonneg := spongeStb_nonneg G N S T B
  rw [roots] at bound
  linarith [ind_mul_le (B ≠ 0) extra, le_mul_of_one_le_left extra one_le, (le_spongeStb G N S T B).1,
    le_mul_of_one_le_left nonneg (one_le_pow₀ (one_le_lg G N) (n := 5))]

end Sponge

open Sponge

/-- **The sponge STB conjecture holds for two blocks.** -/
theorem sponge_two_blocks : SpongeTwoBlocks := by
  refine ⟨2 ^ 91, fun G _ _ N S T _ adm => ?_⟩
  have hT : (0 : ℝ) < T := Nat.cast_pos.2 (adm.blocks_pos.trans adm.blocks_le)
  have bound := Sponge.advantage_le (G := G) (d := 0) (n := T) adm le_rfl
    ⟨hT, by push_cast; linarith, by simp, by simp only [ne_eq, not_true, ind_false, zero_mul, mul_zero]; positivity⟩
  have roots : (S : ℝ) * T ^ 2 / N / T = S * T * (2 : ℕ) / N / 2 := by rw [div_eq_iff hT.ne']; push_cast; ring
  have : (0 : ℝ) ≤ T ^ 2 / N := by positivity
  have nonneg := spongeStb_nonneg G N S T 2
  rw [roots, ind_of_not (not_not.2 rfl), zero_mul] at bound
  dsimp only
  linarith [(le_spongeStb G N S T 2).1, le_mul_of_one_le_left nonneg (one_le_pow₀ (Sponge.one_le_lg G N) (n := 5))]

/-- **The bound for any number of blocks.** -/
theorem sponge_bound : SpongeBound :=
  ⟨2 ^ 91, fun _ _ _ _ S T B _ adm => advantage_le_of_factor adm (le_max_left _ _)
    ((min_le_iff.1 (le_max_right 1 (min (B : ℝ) (T / S)))).imp_right (div_le_iff₀ (Nat.cast_pos.2 adm.advice_pos)).1)⟩

/-- **In four ranges the last term is absorbed.** -/
theorem sponge_conjecture_cases : SpongeConjectureCases := by
  refine ⟨2 ^ 92, fun G _ _ N S T B _ adm range => ?_⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 adm.advice_pos
  have parts := (le_spongeStb G N S T B).1
  have logs := le_mul_of_one_le_left (spongeStb_nonneg G N S T B) (one_le_pow₀ (Sponge.one_le_lg G N) (n := 5))
  have birthday : (0 : ℝ) ≤ T ^ 2 / N := by positivity
  have table : (0 : ℝ) ≤ S * T * B / N := by positivity
  dsimp only
  obtain large | sparse := le_total N (S * T * B)
  · have : (1 : ℝ) ≤ S * T * B / N := (one_le_div hN).2 (by exact_mod_cast large)
    exact (Game.advantage_le_one _ S T).trans (by linarith)
  -- It is enough to choose the factor `w` so that the last term is absorbed.
  suffices ∃ w : ℝ, 1 ≤ w ∧ (B ≤ w ∨ T ≤ w * S) ∧ w * (S ^ 2 * T ^ 3 / N ^ 2) ≤ S * T * B / N + T ^ 2 / N by
    obtain ⟨w, one_le, large, absorbed⟩ := this
    linarith [advantage_le_of_factor (G := G) adm one_le large]
  -- The fourth range lies in the third.
  have three : S * T ^ 2 ≤ N ∨ B * S ^ 2 * T ≤ N ∨ max S T * T ^ 2 ≤ B * N :=
    range.imp_right (.imp_right fun h => h.elim id fun ⟨root, cube⟩ => by
      obtain e | e := max_choice S T <;> rw [e]
      · linarith [Nat.mul_le_mul_left (S * T) root, Nat.mul_le_mul_left B sparse]
      · linarith)
  obtain h | h | h := three
  · have : (S : ℝ) * T ^ 2 / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast h)
    exact ⟨B, Nat.one_le_cast.2 adm.blocks_pos, .inl le_rfl, by linear_combination (S : ℝ) * T * B / N * this + birthday⟩
  · have : (B : ℝ) * S ^ 2 * T / N ≤ 1 := (div_le_one hN).2 (by exact_mod_cast h)
    exact ⟨B, Nat.one_le_cast.2 adm.blocks_pos, .inl le_rfl, by linear_combination (T : ℝ) ^ 2 / N * this + table⟩
  · have : max (S : ℝ) T * T ^ 2 / N ≤ B := (div_le_iff₀ hN).2 (by exact_mod_cast h)
    have cancel := div_mul_cancel₀ (max (S : ℝ) T) hS.ne'
    exact ⟨max (S : ℝ) T / S, (one_le_div hS).2 (le_max_left _ _), .inr ((le_max_right _ _).trans cancel.ge),
      by linear_combination (S : ℝ) * T / N * this + birthday + (S : ℝ) * T ^ 3 / N ^ 2 * cancel⟩

end ShortCollisions
