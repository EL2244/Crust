import FiveNGates.Kernel
import FiveNGates.Kernel.Concentration

/-!
# The plain cut (Sections 2 and 8)

Color the kernel at random, and give each input the color of its home. Each party then holds about `n / 2` inputs, and
sends on a fraction `ν / 2` of the `3 (S - n)` edges. As long as the first number is the larger, both have hidden bits.
Nothing here depends on what the gates compute.
-/

namespace FiveNGates

open Finset Real Filter Classical

variable {n : ℕ} {ν θ k c : ℝ}

/-- Equation (2.1): the expected number of hidden bits. -/
theorem Snipping.le_ex_hiddenBits_of_isCut {D : Drawing n} (K : Snipping D) {X : RandomRegions K.Vertex k}
    (cut : X.IsCut K.kernel ν θ) (ς : Bool) :
    (1 / 2 - θ) * n - ν / 2 * Fintype.card K.Edge ≤ X.law.ex fun R => D.hiddenBits (K.region ∅ (R ς)) 1 := by
  have holds := sum_le_sum fun x (_ : x ∈ univ) => cut.le_holds ς (K.home (.input x))
  have sends := sum_le_sum fun (e : K.Edge) (_ : e ∈ univ) => cut.sends_le ς (.inl e)
  rw [D.ex_hiddenBits, K.sum_wire, sum_eq_zero (s := K.inputs) fun x hx => by
    simp [Drawing.Leaves, K.tail_exit hx, K.head_exit hx, K.home_inner hx]]
  simp only [Drawing.Leaves, mem_region, Set.mem_empty_iff_false, false_or, Pi.one_apply, mul_one]
  simp only [RandomRegions.holds, RandomRegions.sends, tail_edge, head_edge, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin] at holds sends
  linarith

/-- The plain cut for one length `n`. The expected number of hidden bits is at least `39 ε n`. -/
theorem plain_cut_at (cuts : HasRandomCuts ν θ k) (hk : 0 < k) (hν : 0 ≤ ν ∧ ν ≤ 1) (hc : 0 ≤ c) {ε : ℝ}
    (small : ε ≤ 1 / 100) (margin : 100 * ε ≤ 1 / 2 - θ - 3 / 2 * ν * (c - 1)) (large : √n + 2 ≤ ε * n)
    (larger : 352 * k * ((3 * c + 3) * n) ≤ (ε * n) ^ 2) {f : BitString n → F2} (h : HasCirc f ⌊c * n⌋₊) :
    HasRectangleDecomposition f ε := by
  obtain bottleneck | ⟨D, C, K, size, computes, few⟩ := decomposition_or_kernel h small large
  · exact bottleneck
  obtain ⟨X, cut⟩ := cuts _ _ K.kernel K.cubic
  have root := sqrt_nonneg n
  have εn := mul_le_mul_of_nonneg_right small n.cast_nonneg
  have size : D.size ≤ c * n := (Nat.cast_le.2 size).trans (Nat.floor_le (by positivity))
  have edges : Fintype.card K.Edge ≤ 3 * (c - 1) * n + 121 * (ε * n) := by linarith [K.card_edge, K.card_sink_le]
  have wires : Fintype.card D.Wire ≤ (3 * c + 3) * n := by linarith [D.card_wire, K.card_sink_le]
  have mean (ς) : 2 * (ε * n) + ε * n ≤ X.law.ex fun R => D.hiddenBits (K.region ∅ (R ς)) 1 := by
    linarith [K.le_ex_hiddenBits_of_isCut cut ς, mul_le_mul_of_nonneg_left edges hν.1,
      mul_le_mul_of_nonneg_right margin n.cast_nonneg, mul_le_mul_of_nonneg_right hν.2 (by linarith : 0 ≤ ε * n)]
  -- Each party is unlucky with probability less than one half, so in some coloring neither is.
  have unlucky (ς) : (X.law.pr fun R => D.hiddenBits (K.region ∅ (R ς)) 1 < 2 * (ε * n)) < 1 / 2 := by
    have : (0 : ℝ) < n := by linarith
    refine (K.pr_hiddenBits_lt X hk ς ∅ (by norm_num) (by linarith) wires (mean ς)).trans_lt ?_
    exact (exp_le_exp.2 (neg_le_neg ((one_le_div (by positivity)).2 larger))).trans_lt exp_neg_one_lt_half
  obtain ⟨R, hR, lucky⟩ := X.law.exists_not_of_pr_lt_one
    ((X.law.pr_or_le _ _).trans_lt ((add_lt_add (unlucky false) (unlucky true)).trans_eq (add_halves 1)))
  refine computes.hasRectangleDecomposition (fun ς => K.region ∅ (R ς))
    (fun v => by simpa using cut.disjoint R hR (K.home v)) ?_
  rintro (_ | _) <;> linarith [not_lt.1 (not_or.1 lucky).1, not_lt.1 (not_or.1 lucky).2]

/-- **Theorem 8.1**, for any source of random cuts. -/
theorem plain_cut_of_randomCuts (cuts : HasRandomCuts ν θ k) (hk : 0 < k) (hν : 0 < ν ∧ ν ≤ 1) (hc : 0 ≤ c)
    (reach : c < 1 + (1 - 2 * θ) / (3 * ν)) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ f : BitString n → F2, HasCirc f ⌊c * n⌋₊ → HasRectangleDecomposition f ε := by
  have margin := (lt_div_iff₀ (by linarith [hν.1])).1 (sub_lt_iff_lt_add'.2 reach)
  obtain ⟨ε, pos, small, margin⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 / 100 ∧ 100 * ε ≤ 1 / 2 - θ - 3 / 2 * ν * (c - 1) :=
    ⟨min 1 (1 / 2 - θ - 3 / 2 * ν * (c - 1)) / 100, div_pos (lt_min one_pos (by linarith)) (by norm_num),
      by gcongr; exact min_le_left _ _, by rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_right _ _⟩
  refine ⟨ε, pos, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max 4 (max ((2 / ε) ^ 2) (352 * k * (3 * c + 3) / ε ^ 2)))
  filter_upwards [eventually_ge_atTop N] with n hn f h
  obtain ⟨four, large, larger⟩ := by simpa only [max_le_iff] using hN.trans (Nat.cast_le.2 hn)
  refine plain_cut_at cuts hk ⟨hν.1.le, hν.2⟩ hc small margin ?_ ?_ h
  · have two : 2 ≤ √n := le_sqrt_of_sq_le (by linarith)
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ pos).1 (le_sqrt_of_sq_le large)) (sqrt_nonneg n)
    rw [← mul_assoc, mul_self_sqrt n.cast_nonneg] at this
    linarith
  · linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).1 larger) n.cast_nonneg]

end FiveNGates
