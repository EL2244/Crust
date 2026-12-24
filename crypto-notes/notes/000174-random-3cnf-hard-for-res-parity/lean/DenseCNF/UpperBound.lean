import DenseCNF.Statements
import DenseCNF.Sparsity
import DenseCNF.UpperBound.FirstMoment
/-!
# Why the number of clauses cannot go much higher (Section 1)

Let `j` be about `8 t`, and call a clause almost binary if it has only two literals beyond the first `j` variables. A
random formula has so many of these clauses that they contradict each other (`prob_no_contradiction_le`), and tree-like
resolution finds such a contradiction in `O(2 ^ j n)` lines (`AlmostBinaryContradiction.refutes`).

In the lemmas the clauses have width `k + 2`.
-/
namespace DenseCNF
open ProofSystems RandomCNF Filter

namespace Easy
variable {n k m : ℕ}

/-- With about `8 t` variables set aside, we expect each assignment to falsify `n` almost binary clauses. -/
theorem exists_enough_variables (hk : 0 < k) (hn : k ≤ n) (hm : 2 ^ (k + 2) * n ≤ m) :
    ∃ j ≤ n, j ≤ 8 * sparsity (k + 2) n m + k + 1 ∧ n ≤ m * chance n k j := by
  set t := sparsity (k + 2) n m
  have nonneg : 0 ≤ t := sparsity_nonneg ..
  have power : t ^ k = n ^ (k + 1) / m := sparsity_pow (k := k + 2) (by omega) n m
  have ceil : ((⌈8 * t⌉₊ + k : ℕ) : ℝ) ≤ 8 * t + k + 1 := by
    push_cast; linarith [Nat.ceil_lt_add_one (a := 8 * t) (by positivity)]
  have all : 0 < n.descFactorial k := Nat.descFactorial_pos.2 hn
  obtain few | fits := le_total n (⌈8 * t⌉₊ + k)
  · -- There are not that many variables, so we take them all.
    refine ⟨n, le_rfl, (Nat.cast_le.2 few).trans ceil, ?_⟩
    rw [chance, div_self (by positivity), mul_one_div, le_div_iff₀' (by positivity)]
    exact mod_cast hm
  refine ⟨_, fits, ceil, ?_⟩
  have n_pos : 0 < n := hk.trans_le hn
  have m_pos : 0 < m := hm.trans_lt' (by positivity)
  have chosen : (8 * t) ^ k ≤ (⌈8 * t⌉₊ + k).descFactorial k :=
    (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) k).trans <| mod_cast
      (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_sub_le_descFactorial (⌈8 * t⌉₊ + k) k)
  have eight : 2 ^ (k + 2) ≤ 8 ^ k := (Nat.pow_le_pow_right two_pos (by omega)).trans_eq (pow_mul 2 3 k)
  calc (n : ℝ) = m * ((8 * t) ^ k / n ^ k / 8 ^ k) := by rw [mul_pow, power]; field_simp; ring
    _ ≤ m * chance n k (⌈8 * t⌉₊ + k) := by
        unfold chance
        gcongr _ * (?_ / ?_ / ?_)
        · exact mod_cast n.descFactorial_le_pow k
        · exact mod_cast eight

end Easy
open Easy

theorem HasTreeLikeRefutation.mono {V : Type} {Φ : CNF V} {S S' : ℝ} (h : HasTreeLikeRefutation Φ S) (le : S ≤ S') :
    HasTreeLikeRefutation Φ S' := h.imp fun _ ⟨refutes, tree, size⟩ => ⟨refutes, tree, size.trans le⟩

/-- **The upper bound:** a random formula has a tree-like refutation of size `2 ^ O(t + 1) n`. -/
theorem upper_bound : UpperBound := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  refine ⟨k + 8, fun m hm => ?_⟩
  have base : 2 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).2 Real.exp_one_gt_two
  refine tendsto_one_of_prob_not_le (k := fun _ => k + 2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) base) ?_
  filter_upwards [hm, eventually_ge_atTop (k + 2)] with n hm hn
  obtain ⟨j, hj, small, enough⟩ := exists_enough_variables (by omega) (by omega) hm
  have size : (2 : ℝ) ^ (j + 4) ≤ 2 ^ ((k + 8) * (sparsity (k + 2) n (m n) + 1)) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith [mul_nonneg k.cast_nonneg (sparsity_nonneg (k + 2) n (m n))]
  refine ⟨hn, (prob_no_contradiction_le hn hj enough).trans' <| prob_mono fun ω => mt fun contradiction => ?_⟩
  exact (contradiction.refutes (by omega)).refutation.mono (by push_cast; grw [size])

/-- **With `n ^ (k - 1)` clauses** we have `t = 1`, and the size is `O(n)`. -/
theorem easy_at_threshold : EasyAtThreshold := by
  intro k hk
  obtain ⟨C, short⟩ := upper_bound k hk
  refine ⟨2 ^ (C * (1 + 1)), tendsto_one_mono (k := fun _ => k) (short _ ?_) ?_⟩
  · filter_upwards [eventually_ge_atTop (2 ^ k), eventually_gt_atTop 0] with n large pos
    calc 2 ^ k * n ≤ n ^ 2 := (Nat.mul_le_mul_right n large).trans_eq (sq n).symm
      _ ≤ n ^ (k - 1) := Nat.pow_le_pow_right pos (by omega)
  · filter_upwards [eventually_gt_atTop 0] with n pos ω
    rw [sparsity, Nat.cast_pow, div_self (by positivity), Real.one_rpow]
    exact id

end DenseCNF
