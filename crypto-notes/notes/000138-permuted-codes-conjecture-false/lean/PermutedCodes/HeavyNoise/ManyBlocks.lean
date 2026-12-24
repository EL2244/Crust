import PermutedCodes.HeavyNoise.OneBlock
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# The tests on independent rows (Lemma 9.4)

If the rows are independent and identically distributed, so are the blocks. A block of noisy codewords is accepted with
probability about `k ^ -T`, and a uniform block with a much smaller one. So `T k ^ T` blocks separate the two cases.

The errors within a row may depend on one another, which is what the puzzles need.
-/

noncomputable section

namespace PermutedCodes.HeavyNoise

open Finset Equiv Filter Topology

variable {K : Type} [Field K] {N Q T k : ℕ}

/-! ## Large `N` -/

/-- The conditions that define `N₀` in the paper. -/
structure Large (k q N : ℕ) : Prop where
  ten_le : 10 ≤ N
  height_pos : 0 < height 2 N
  small : 10 * k ^ 2 / height 2 N + falseAlarm q (height 2 N) N ≤ 1 / 2

theorem eventually_large (k q : ℕ) : ∀ᶠ N in atTop, Large k q N := by
  have h : ∀ᶠ N : ℕ in atTop,
      10 ≤ N ∧ 0 < height 2 N ∧ 10 * k ^ 2 / height 2 N + falseAlarm q (height 2 N) N ≤ 1 / 2 := by growth
  exact h.mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩

/-- The chance `1 / N + T ν` that `B'` errs, in the two cases together. -/
def totalError (q N : ℕ) : ℝ := 1 / N + height 2 N * falseAlarm q (height 2 N) N

theorem tendsto_totalError (q : ℕ) : Tendsto (totalError q) atTop (𝓝 0) := by
  unfold totalError
  growth

theorem two_pow_height_two_lt (pos : 0 < N) : 2 ^ height 2 N < 2 * N ^ 2 := Nat.pow_clog_lt_mul one_lt_two (Nat.pow_pos pos)

/-- `k ^ T ≤ k N ^ Δ`, where `Δ` is the least integer with `2 ^ Δ ≥ k ^ 2`. -/
theorem pow_height_two_le (hk : 0 < k) (pos : 0 < N) : k ^ height 2 N ≤ k * N ^ Nat.clog 2 (k ^ 2) := by
  have short := two_pow_height_two_lt pos
  generalize height 2 N = T at *
  obtain _ | t := T
  · exact Nat.mul_pos hk (Nat.pow_pos pos)
  rw [pow_succ']
  refine Nat.mul_le_mul_left k ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_)
  calc (k ^ t) ^ 2 = (k ^ 2) ^ t := pow_right_comm ..
    _ ≤ (2 ^ Nat.clog 2 (k ^ 2)) ^ t := Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) _
    _ = (2 ^ t) ^ Nat.clog 2 (k ^ 2) := pow_right_comm ..
    _ ≤ (N ^ 2) ^ Nat.clog 2 (k ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ = _ := pow_right_comm ..

/-- `B'` reads polynomially many rows. -/
theorem polyBounded_rows (hk : 0 < k) : Shared.PolyBounded fun N => numBlocks k N * height 2 N := by
  refine .of_eventually_le (g := fun N => 2 * N ^ 2 * (k * N ^ Nat.clog 2 (k ^ 2)) * (2 * N ^ 2)) (by fun_prop) ?_
  filter_upwards [eventually_gt_atTop 0] with N pos
  have short := (Nat.lt_two_pow_self.trans (two_pow_height_two_lt pos)).le
  exact Nat.mul_le_mul (Nat.mul_le_mul short (pow_height_two_le hk pos)) short

/-! ## Blocks of independent rows -/

theorem map_blocks (μ : Law (Fin N → K)) {M : ℕ} (h : M * T ≤ Q) :
    (μ.iid (Fin Q)).map (fun Y (b : Fin M) => block T b Y) = (μ.iid (Fin T)).iid (Fin M) := by
  have rows := (Law.pi_map_comp (fun _ => μ) ((Fin.castLE_injective h).comp finProdFinEquiv.injective)).trans
    (Law.pi_uncurry _)
  refine Eq.trans (congrArg _ ?_) (congrArg (·.map Function.curry) rows :
    (μ.iid (Fin Q)).map (fun Y b t => Y (Fin.castLE h (finProdFinEquiv (b, t)))) = (μ.iid (Fin T)).iid (Fin M))
  ext Y b t i
  exact dite_eq_left (Fin.castLE h (finProdFinEquiv (b, t))).2

/-- `μ` is the law of a word that agrees, outside a random set `U` of positions, with a word of `C` disguised by a fixed key.
Each position is spared with probability at least `p`, and given that, any other with probability at least `1 / k`. -/
def IsNoisyWord (k : ℕ) (p : ℝ) (C : LinearCode K (Fin N)) (μ : Law (Fin N → K)) : Prop :=
  ∃ (σ : Perm (Fin N)) (π : Fin N → Perm K) (Ω : Type) (ν : Law Ω) (y : Ω → Fin N → K) (U : Ω → Finset (Fin N)),
    μ = ν.map y ∧ (∀ ω, ∃ c ∈ C, ∀ i ∉ U ω, y ω i = π i (c (σ i))) ∧ (∀ i, p ≤ ν.pr (i ∉ U ·)) ∧
    ∀ i i', ν.pr (i ∉ U ·) / k ≤ ν.pr fun ω => i ∉ U ω ∧ i' ∉ U ω

variable [Fintype K] [DecidableEq K] {C : LinearCode K (Fin N)} {μ : Law (Fin N → K)} {p : ℝ}

/-- The probability that a block is accepted, if its rows are drawn independently from `μ`. -/
def acceptance (k : ℕ) (μ : Law (Fin N → K)) : ℝ := (μ.iid (Fin (height 2 N))).pr (Accepts k)

theorem pr_flatTest (μ : Law (Fin N → K)) (h : height 2 N ≤ Q) :
    (μ.iid (Fin Q)).pr (fun Y => flatTest k ⟨Q, N, Y⟩) = acceptance k μ := by
  have first : ((μ.iid (Fin (height 2 N))).iid (Fin 1)).pr (fun x => Accepts k (x 0)) = acceptance k μ :=
    Law.pr_pi_apply (fun _ : Fin 1 => μ.iid (Fin (height 2 N))) 0 (Accepts k)
  rw [← first, ← map_blocks μ ((one_mul _).trans_le h)]
  simp [flatTest]

theorem pr_repeatedTest (μ : Law (Fin N → K)) (h : numBlocks k N * height 2 N ≤ Q) :
    (μ.iid (Fin Q)).pr (fun Y => repeatedTest k ⟨Q, N, Y⟩) = 1 - (1 - acceptance k μ) ^ numBlocks k N := by
  have := Law.pr_iid_forall (ι := Fin (numBlocks k N)) (μ.iid (Fin (height 2 N))) (¬ Accepts k ·)
  rw [Law.pr_not, Fintype.card_fin, ← map_blocks μ h] at this
  rw [acceptance, ← this, ← Law.pr_not]
  simp [repeatedTest]

theorem acceptance_unif_le (hk : 0 < k) (pos : 0 < N) :
    acceptance k (unif (Fin N → K)) ≤ falseAlarm (Fintype.card K) (height 2 N) N / k ^ height 2 N := by
  rw [acceptance, ← unif_fun]
  exact pr_accepts_unif_le hk pos (pow_le_two_pow_height 2 N)

/-- Parts (b) and (c) of Proposition 9.3 together. -/
theorem IsNoisyWord.le_acceptance (hμ : IsNoisyWord k p C μ) (hk : 2 ≤ k) (hp : 0 < p) (hC : HasLowDegree k C)
    (hq : 64 * rho k ^ 2 ≤ Fintype.card K) (large : Large k (Fintype.card K) N) :
    p ^ height 2 N * (1 / 2 + falseAlarm (Fintype.card K) (height 2 N) N) ≤ acceptance k μ := by
  obtain ⟨σ, π, Ω, ν, y, U, rfl, word, spared, others⟩ := hμ
  obtain ⟨ten, tall, small⟩ := large
  choose c hc hy using word
  obtain ⟨last, isLast⟩ : ∃ last : Fin N, last.1 + 1 = N := ⟨⟨N - 1, by omega⟩, Nat.sub_add_cancel (by omega)⟩
  have := falseAlarm_nonneg (Fintype.card K) (height 2 N) N
  calc _ ≤ ν.pr (last ∉ U ·) ^ height 2 N * (1 - 10 * k ^ 2 / height 2 N) :=
        mul_le_mul (pow_le_pow_left₀ hp.le (spared last) _) (by linarith) (by linarith) (pow_nonneg (ν.pr_nonneg _) _)
    _ ≤ (ν.iid (Fin (height 2 N))).pr fun ω => Admissible k last fun t => U (ω t) :=
        le_pr_admissible (by omega) (hp.trans_le (spared last)) (others last)
    _ ≤ _ := by
      rw [acceptance, Law.iid, Law.iid, Law.pi_map, Law.pr_map]
      exact Law.pr_mono _ fun ω h =>
        accepts_of_admissible hk hC hq tall ten isLast h σ π (fun t => hc (ω t)) fun t => hy (ω t)

/-! ## Lemma 9.4 -/

/-- **Lemma 9.4(a).** -/
theorem pr_repeatedTest_unif_le (hk : 0 < k) (pos : 0 < N) (h : numBlocks k N * height 2 N ≤ Q) :
    ((unif (Fin N → K)).iid (Fin Q)).pr (fun Y => repeatedTest k ⟨Q, N, Y⟩) ≤
      height 2 N * falseAlarm (Fintype.card K) (height 2 N) N := by
  rw [pr_repeatedTest _ h]
  calc _ ≤ numBlocks k N * acceptance k (unif (Fin N → K)) :=
        sub_le_comm.1 (Real.one_sub_mul_le_one_sub_pow ((Law.pr_le_one ..).trans one_le_two) _)
    _ ≤ numBlocks k N * (falseAlarm (Fintype.card K) (height 2 N) N / k ^ height 2 N) :=
        mul_le_mul_of_nonneg_left (acceptance_unif_le hk pos) (Nat.cast_nonneg _)
    _ = _ := by push_cast [numBlocks]; field_simp

/-- `e ^ (-T / 2) ≤ 2 ^ (-T / 2) ≤ 1 / N`. -/
theorem exp_neg_half_le (pos : 0 < N) (tall : N ^ 2 ≤ 2 ^ T) : Real.exp (-(T / 2)) ≤ 1 / N := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (mod_cast pos) (le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le ?_)
  calc (N : ℝ) ^ 2 ≤ 2 ^ T := mod_cast tall
    _ ≤ Real.exp 1 ^ T := pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **Lemma 9.4(b).** -/
theorem IsNoisyWord.le_pr_repeatedTest (hμ : IsNoisyWord k p C μ) (hk : 2 ≤ k) (hp : 1 / k ≤ p) (hC : HasLowDegree k C)
    (hq : 64 * rho k ^ 2 ≤ Fintype.card K) (large : Large k (Fintype.card K) N) (h : numBlocks k N * height 2 N ≤ Q) :
    1 - 1 / N ≤ (μ.iid (Fin Q)).pr fun Y => repeatedTest k ⟨Q, N, Y⟩ := by
  have pos : (0 : ℝ) < 1 / k := by positivity
  have often : (1 / k : ℝ) ^ height 2 N * (1 / 2) ≤ acceptance k μ :=
    (mul_le_mul (pow_le_pow_left₀ pos.le hp _) (le_add_of_nonneg_right (falseAlarm_nonneg ..)) (by norm_num)
      (pow_nonneg (pos.le.trans hp) _)).trans (hμ.le_acceptance hk (pos.trans_le hp) hC hq large)
  have expected : (height 2 N / 2 : ℝ) ≤ numBlocks k N * acceptance k μ :=
    le_of_eq_of_le (by push_cast [numBlocks, div_pow, one_pow]; field_simp)
      (mul_le_mul_of_nonneg_left often (Nat.cast_nonneg _))
  rw [pr_repeatedTest _ h, sub_le_sub_iff_left]
  calc _ ≤ Real.exp (-(numBlocks k N * acceptance k μ)) := Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) _
    _ ≤ Real.exp (-(height 2 N / 2)) := Real.exp_le_exp.2 (neg_le_neg expected)
    _ ≤ 1 / N := exp_neg_half_le (by have := large.ten_le; omega) (pow_le_two_pow_height 2 N)

end PermutedCodes.HeavyNoise
