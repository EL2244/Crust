import SmallMemory.Climbing.OneLevel

/-!
# Climbing the tree (Section 8.2)

Eve has `N / 2 ^ g` qubits. On the first levels the sparse intervals become `2 ^ (g / 16)` times longer at each level, until one of them
covers her whole run. On the remaining levels her memory no longer matters, and the number of rows that she touches falls to `N ^ 0.3`.
That is too few to find the `n` tokens of the root.
-/

noncomputable section
namespace SmallMemory
open Finset Shared.Quantum
variable {n h t T : ℕ} {g : ℝ}

/-- The hypotheses of Theorem 4.3, in terms of `g = ε n` (8.4). -/
structure Regime (n h : ℕ) (g : ℝ) : Prop where
  large : 350 + 14 * Real.logb 2 n ≤ g
  le : g ≤ 0.7 * n
  height : 20 * h ≤ g

namespace Regime
variable (regime : Regime n h g)
include regime

/-- **(6.1).** -/
theorem le_n : 689 ≤ n := by
  have improve (m x : ℝ) (m0 : 0 < m) (hx : x ≤ Real.logb 2 m) (hm : m ≤ n) : 500 + 20 * x ≤ n := by
    linarith [regime.large, regime.le, Real.logb_le_logb_of_le one_lt_two m0 hm]
  have := improve 500 8.96 (by norm_num) (by numerical) (by linarith [regime.large, regime.le, Real.logb_two_natCast_nonneg n])
  have := improve 679 9.405 (by norm_num) (by numerical) (by linarith)
  exact_mod_cast (by linarith : (688 : ℝ) < n)

theorem logLE_n : LogLE n (Real.logb 2 n) :=
  .nat (Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast (by have := regime.le_n; omega))).ge

theorem logLE_leaves : LogLE (n * 4 ^ h) (g / 10 + Real.logb 2 n) :=
  (regime.logLE_n.mul (LogLE.four.pow h)).mono (by linarith [regime.height])

theorem sq_le {x : ℝ} (hx : 0.16 * n ≤ x) : (n : ℝ) ^ 2 ≤ 2 ^ x :=
  ((regime.logLE_n.pow 2).mono (by push_cast; linarith [regime.large, regime.le, Real.logb_two_natCast_nonneg n])).le

theorem le_spare {j : ℕ} (hj : LogLE j (n - 3 * g / 4)) : j ≤ spare n h := by
  obtain ⟨large, le, height⟩ := id regime
  have := Real.logb_two_natCast_nonneg n
  have levels : LogLE (h + 1) (Real.logb 2 n) := regime.logLE_n.of_le (by positivity) (by linarith)
  have fits := ((hj.mul (regime.logLE_leaves.mul levels)).mono (y := n) (by linarith)).le
  have : 0 < n := by have := regime.le_n; omega
  rw [Real.rpow_natCast] at fits
  exact (Nat.le_div_iff_mul_le (by positivity)).2 (by exact_mod_cast fits)

end Regime

variable {Work : Type} [Fintype Work] [DecidableEq Work] (P : Program (Input n) (Output n) Work) (tower : Tower n h)

/-- `(L, j - 1, γ j)`-sparse: every interval of at most `L` of the `T` queries touches fewer than `j` rows of level `t`. -/
def IntervalsTouch (T t L j : ℕ) (γ : ℝ) : Prop := ∀ a, ∀ q ≤ min L T, P.Sparse (tower.level t) (j - 1) (2 ^ (-(γ * j))) a q

/-- `(j - 1, j)`-sparse for initialized programs: the whole run touches fewer than `j = ⌈2 ^ x⌉` rows of level `t`. -/
def RunTouches (T t : ℕ) (x : ℝ) : Prop :=
  ∀ q ≤ T, P.Sparse (tower.level t) (⌈(2 : ℝ) ^ x⌉₊ - 1) (2 ^ (-⌈(2 : ℝ) ^ x⌉₊ : ℝ)) 0 q

variable {P tower} (regime : Regime n h g) (short : LogLE T (n ^ 2 / 650))
include regime short

/-- **Lengthening the intervals** by one level. The number of rows falls by a factor of 32, so that the old error can be summed over
the new sets of rows. -/
theorem IntervalsTouch.lengthen {L j : ℕ} {γ : ℝ} (below : IntervalsTouch P tower T t L (32 * j) γ) (ht : t < h)
    (memory : ∀ a, P.Remembers a (2 ^ (n - g))) (hγ : γ = 1 + (g + (g / 10 + Real.logb 2 n)) / 14)
    (many : 2 ^ (n - g) ≤ (j : ℝ)) (few : LogLE j (n - 3 * g / 4)) :
    IntervalsTouch P tower T (t + 1) (⌊(2 : ℝ) ^ (g / 16)⌋₊ * L) j γ := fun a q hq => by
  obtain ⟨large, le, -⟩ := id regime
  have := Real.logb_two_natCast_nonneg n
  have j0 : (0 : ℝ) < j := (two_rpow_pos _).trans_le many
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 2 ^ x = (j : ℝ) := ⟨_, Real.rpow_logb two_pos (by norm_num) j0⟩
  have lower : n - g ≤ x := (Real.rpow_le_rpow_left_iff one_lt_two).1 (hx ▸ many)
  have upper : x ≤ n - 3 * g / 4 := (Real.rpow_le_rpow_left_iff one_lt_two).1 (hx ▸ few.le)
  have hR : LogLE ⌊(2 : ℝ) ^ (g / 16)⌋₊ (g / 16) := .nat (Nat.floor_le (two_rpow_pos _).le)
  have R1 : 0 < ⌊(2 : ℝ) ^ (g / 16)⌋₊ := Nat.floor_pos.2 (Real.one_le_rpow one_le_two (by linarith))
  have hs : LogLE (32 * j - 1 : ℕ) ((5 : ℕ) + x) :=
    ((LogLE.two_pow 5).mul (.nat hx.ge)).of_le (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le _ _)
  have hN := (Real.rpow_natCast 2 n).le
  obtain ⟨W, next⟩ := tower.level_succ t ht
  rw [next]
  refine sparse_next (Λ := n + (g / 10 + Real.logb 2 n) - x) (θ := n - x - g / 8 - 10) W regime.le_n ht
    (short.of_le q.cast_nonneg (by exact_mod_cast hq.trans (min_le_right _ _))) (fun q' hq' => .of_le below a ?_)
    (memory a) (two_rpow_pos _).le (hR.mono (by linarith)) (by exact_mod_cast j0) (regime.le_spare few)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (sets := ((LogLE.two_pow n).mul regime.logLE_leaves).div hx.le)
    (chance := ((((hR.pow 2).mul (hs.pow 2)).div hN).div hx.le).mono (by push_cast; linarith))
    (degree := by linarith) (error := ?_) (memory := ?_)
  · rw [← Nat.mul_min_mul_left]
    exact (hq'.trans hq).trans (min_le_min_left _ (Nat.le_mul_of_pos_left T R1))
  · push_cast
    rw [hγ]
    linarith [mul_le_mul_of_nonneg_left lower j0.le]
  · linarith [regime.sq_le (x := n - g) (by linarith), mul_le_mul_of_nonneg_right (show 2 ≤ γ by linarith) j0.le]

/-- After `h₁` levels, one interval covers a run of `2 ^ (g h₁ / 16)` queries. -/
theorem runTouches_of_memory {h₁ : ℕ} (le_h : h₁ ≤ h) (memory : ∀ a, P.Remembers a (2 ^ (n - g)))
    (queries : T ≤ (2 : ℝ) ^ (g / 16 * h₁)) : RunTouches P tower T h₁ (n - g) := by
  obtain ⟨large, le, height⟩ := id regime
  have := Real.logb_two_natCast_nonneg n
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 + (g + (g / 10 + Real.logb 2 n)) / 14 := ⟨_, rfl⟩
  let R := ⌊(2 : ℝ) ^ (g / 16)⌋₊
  let j := ⌈(2 : ℝ) ^ (n - g)⌉₊
  have j2 : 1 < j := Nat.lt_ceil.2 (by simpa using Real.one_lt_rpow one_lt_two (show 0 < n - g by linarith))
  have claim (t) (ht : t ≤ h₁) : IntervalsTouch P tower T t (R ^ t * 2 ^ h₁) (32 ^ (h₁ - t) * j) γ := by
    induction t with
    | zero =>
      have := Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ 32 by norm_num) h₁) j2
      exact fun a q hq => P.sparse_of_le _ (two_rpow_pos _).le a (by simp only [pow_zero, Nat.sub_zero] at hq ⊢; omega)
    | succ t ih =>
      have below := ih (by omega)
      rw [show h₁ - t = h₁ - (t + 1) + 1 by omega, pow_succ', mul_assoc] at below
      rw [pow_succ', mul_assoc]
      have left : ((h₁ - (t + 1) : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast (by omega)
      refine below.lengthen regime short (by omega) memory hγ (Nat.ceil_le.1 (Nat.le_mul_of_pos_left j (by positivity))) ?_
      exact ((((LogLE.two_pow 5).pow (h₁ - (t + 1))).mul (.ceil (x := n - g) (by linarith))).of_le (Nat.cast_nonneg _)
        (by norm_num [j])).mono (by rw [Nat.cast_ofNat]; linarith)
  have covers : T ≤ R ^ h₁ * 2 ^ h₁ := by
    have R1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.floor_pos.2 (Real.one_le_rpow one_le_two (show 0 ≤ g / 16 by linarith))
    have : (2 : ℝ) ^ (g / 16) ≤ R * 2 := by linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ (g / 16))]
    rw [← mul_pow]
    rw [Real.rpow_mul two_pos.le, Real.rpow_natCast] at queries
    exact_mod_cast queries.trans (pow_le_pow_left₀ (two_rpow_pos _).le this h₁)
  intro q hq
  have top := claim h₁ le_rfl 0 q (by omega)
  rw [Nat.sub_self, pow_zero, one_mul] at top
  exact top.mono (two_rpow_le (neg_le_neg (le_mul_of_one_le_left j.cast_nonneg (by linarith))))

/-- **Reducing the number of rows** by one level, from `N / 2 ^ g'` to `N / 2 ^ (1.2 g')`. -/
theorem RunTouches.reduce {g' : ℝ} (below : RunTouches P tower T t (n - g')) (ht : t < h) (lower : g ≤ g') (upper : g' ≤ 0.7 * n) :
    RunTouches P tower T (t + 1) (n - 1.2 * g') := fun q hq => by
  obtain ⟨large, le, -⟩ := id regime
  have := Real.logb_two_natCast_nonneg n
  have many := Nat.le_ceil ((2 : ℝ) ^ (n - 1.2 * g'))
  have few := LogLE.ceil (x := n - 1.2 * g') (by linarith)
  have hR : LogLE (1 : ℕ) 0 := .nat (by simp)
  have hN := (Real.rpow_natCast 2 n).le
  obtain ⟨W, next⟩ := tower.level_succ t ht
  rw [next, ← one_mul (⌈(2 : ℝ) ^ (n - 1.2 * g')⌉₊ : ℝ)]
  refine sparse_next (Λ := 1.2 * g' + (g / 10 + Real.logb 2 n)) (θ := 0.8 * g') W regime.le_n ht
    (short.of_le q.cast_nonneg (by exact_mod_cast hq)) (fun q' hq' => .one (below q' (hq'.trans hq)))
    P.remembers_nothing le_rfl (hR.mono n.cast_nonneg) (Nat.ceil_pos.2 (two_rpow_pos _)) (regime.le_spare (few.mono (by linarith)))
    (by linarith) (by linarith) (by linarith) (by linarith)
    (sets := (((LogLE.two_pow n).mul regime.logLE_leaves).div many).mono (by linarith))
    (chance := ((((hR.pow 2).mul ((LogLE.ceil_sub_one _).pow 2)).div hN).div many).mono (by push_cast; linarith))
    (degree := by linarith) (error := ?_) (memory := ?_)
  · refine le_trans (mul_le_mul_of_nonneg_left (by linarith) few.nonneg)
      (((few.mul (LogLE.four.mul regime.logLE_n)).mono (by linarith)).le.trans (Nat.le_ceil _))
  · linarith [regime.sq_le (x := n - 1.2 * g') (by linarith), few.nonneg]

/-- **The root.** A run that touches at most `N ^ 0.3` rows at the tops of the trees hardly touches the row of the key. -/
theorem RunTouches.root {x : ℝ} (below : RunTouches P tower T h x) (lower : 0.16 * n ≤ x) (upper : x ≤ 0.3 * n) (J f w) :
    (tower.root.ex fun L => weight (touching (P.paths L J f 0 T) {()}) (ket w)) ≤ (2 : ℝ) ^ (-0.4 * n ^ 2 : ℝ) := by
  have hn : (689 : ℝ) ≤ n := by exact_mod_cast regime.le_n
  have square := mul_le_mul_of_nonneg_left hn n.cast_nonneg
  have error := (regime.sq_le lower).trans (Nat.le_ceil _)
  have one : LogLE (1 : ℕ) 0 := .nat (by simp)
  refine (ex_weight_touching_le (j := 1) (j' := 1) tower.top regime.le_n short (.one (below T le_rfl)) (one.mono (by linarith))
    (by have := regime.le_n; omega) le_rfl le_rfl (regime.le_spare (one.mono (by linarith [regime.le]))) J f rfl w).trans ?_
  have tables : (2 : ℝ) ^ (n + 18 : ℝ) ≤ 2 ^ n * (n : ℝ) ^ 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (by norm_num; linarith) (by positivity)
  have found := ((((((LogLE.four.mul (LogLE.e.pow 2)).mul (one.pow 2)).mul (((LogLE.ceil_sub_one x).mono upper).pow 2)).mul
    one).div tables).pow n)
  have guessed := ((LogLE.rpow (-0.99 * n ^ 2)).pow 1).mono (y := -0.99 * n ^ 2) (by simp)
  have inherited := ((LogLE.two_pow (1 + 2)).mul (one.mul (.rpow (-⌈(2 : ℝ) ^ x⌉₊)))).mono (y := -0.99 * n ^ 2)
    (by push_cast; linarith)
  rw [show n * (1 - 1 + 1) = n by omega]
  refine ((((LogLE.two_pow _).pow 2).mul ((LogLE.three.pow _).mul
    (found.add (((LogLE.exp (by positivity)).mul (guessed.add inherited)).mono ?_)))).mono ?_).le <;> push_cast <;> linarith

/-- **The whole climb.** -/
theorem ex_weight_root_le {h₀ h₁ : ℕ} (split : h₁ + h₀ = h) (enough : 0.7 * n ≤ 1.2 ^ h₀ * g)
    (least : ∀ i < h₀, 1.2 ^ i * g ≤ 0.7 * n) (memory : ∀ a, P.Remembers a (2 ^ (n - g)))
    (queries : T ≤ (2 : ℝ) ^ (g / 16 * h₁)) (J f w) :
    (tower.root.ex fun L => weight (touching (P.paths L J f 0 T) {()}) (ket w)) ≤ (2 : ℝ) ^ (-0.4 * n ^ 2 : ℝ) := by
  have g0 : 0 ≤ g := by linarith [regime.large, Real.logb_two_natCast_nonneg n]
  have claim (i) (hi : i ≤ h₀) : RunTouches P tower T (h₁ + i) (n - 1.2 ^ i * g) ∧ 1.2 ^ i * g ≤ 0.84 * n := by
    induction i with
    | zero => simpa using ⟨runTouches_of_memory regime short (by omega) memory queries, by linarith [regime.le]⟩
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact ⟨(ih (by omega)).1.reduce regime short (by omega) (le_mul_of_one_le_left g0 (one_le_pow₀ (by norm_num))) (least i hi),
        by linarith [least i hi]⟩
  obtain ⟨top, le⟩ := claim h₀ le_rfl
  rw [split] at top
  exact top.root regime short (by linarith) (by linarith) J f w

end SmallMemory
