import DelsarteLimit.Ripples.Arcs
import Shared.Probability.Concentration.HammingBall

/-! # A complex point stands for a weight and a frequency (Section 2.2)

At a point of an edge, the moduli of the monomials form a binomial window around one weight, and their phases turn at
one frequency. So the sum of the bulk terms there is a ripple, as in (2.3), but for the heavy weights, which hardly
count. -/

noncomputable section

open Set Real ComplexConjugate

namespace DelsarteLimit

variable {N w : ℕ} {A : ℕ → ℝ} {x θ K : ℝ}

/-- What the weight `w` contributes to the window around `x N`. -/
def share (N : ℕ) (A : ℕ → ℝ) (x : ℝ) (w : ℕ) : ℝ := A w * (2 ^ N / size N A) * ((1 - x) ^ (N - w) * x ^ w)

/-- A ripple is a Fourier coefficient of the shares. -/
theorem ripple_eq (N : ℕ) (A : ℕ → ℝ) (x θ : ℝ) :
    ripple N A x θ = ‖∑ w ∈ Finset.Icc 1 N, share N A x w * Complex.exp (w * θ * Complex.I)‖ := by
  refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
  have : (N.choose w : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Finset.mem_Icc.1 hw).2).ne'
  congr 2
  rw [share, binomialEntry]
  by_cases h : size N A = 0
  · simp [h]
  · field_simp

namespace Feasible

variable (h : Feasible N A) (hx : x ∈ Ioc 0 (1 / 2))
include h hx

theorem norm_share : ‖share N A x w * Complex.exp (w * θ * Complex.I)‖ = share N A x w := by
  have := h.nonneg w
  have := h.size_pos
  have := hx.1
  have : 0 < 1 - x := by linarith [hx.2]
  have : 0 ≤ share N A x w := by unfold share; positivity
  simpa [Complex.norm_exp] using this

/-- The weights above `N / 2` have exponentially small shares in a window below `N / 2`, however large their entries. -/
theorem share_le_of_heavy (hw : w ≤ N) (heavy : N < 2 * w) : share N A x w ≤ exp (-(2 * (1 / 2 - x) ^ 2) * N) := by
  have hN : 0 < N := by omega
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  have half : 1 / 2 ≤ (w / N : ℝ) := by rw [le_div_iff₀ pos]; linarith [show (N : ℝ) < 2 * w by exact_mod_cast heavy]
  have entry : A w * (2 ^ N / size N A) ≤ exp (N * log 2) := by
    rw [← log_pow, exp_log (by positivity), mul_div_left_comm]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one h.size_pos).2 (h.le_size hw))
  have middle := pinsker (x := 1 / 2) (ξ := x) ⟨by norm_num, by norm_num⟩ ⟨hx.1, by linarith [hx.2]⟩
  rw [sub_half, log_div one_ne_zero two_ne_zero, log_one] at middle
  rw [share, Sheet.pow_mul_pow_eq_exp (by linarith [hx.2]) hx.1 hN hw]
  refine (mul_le_mul_of_nonneg_right entry (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp, ← mul_add, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ pos.le
  nlinarith [log_le_log hx.1 (show x ≤ 1 - x by linarith [hx.2])]

/-- If the entries are at most binomial, their shares fall off like a bell curve around `x N`. -/
theorem share_le (hK : 0 ≤ K) (binomial : AtMostBinomial N A K) (pos : 0 < w) (hw : 2 * w ≤ N) :
    share N A x w ≤ K * exp (-(2 * (w / N - x) ^ 2) * N) := by
  have le : w ≤ N := by omega
  have size := h.size_pos
  have entry : A w * (2 ^ N / DelsarteLimit.size N A) ≤ K * 2 ^ (N * binaryEntropy (w / N)) :=
    calc _ ≤ K * binomialEntry N A w * (2 ^ N / DelsarteLimit.size N A) := by gcongr; exact binomial w pos hw
      _ = K * N.choose w := by rw [binomialEntry]; field_simp
      _ ≤ _ := by gcongr; exact choose_le_two_rpow_binaryEntropy le
  have gap := pinsker (x := w / N) (ξ := x) ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast le) N.cast_nonneg⟩
    ⟨hx.1, by linarith [hx.2]⟩
  rw [share, Sheet.pow_mul_pow_eq_exp (by linarith [hx.2]) hx.1 (by omega) le]
  refine (mul_le_mul_of_nonneg_right entry (exp_pos _).le).trans ?_
  rw [rpow_def_of_pos two_pos, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK
  linarith [mul_le_mul_of_nonneg_left gap (N.cast_nonneg (α := ℝ)),
    congrArg ((N : ℝ) * ·) (binaryEntropy_mul_log_two (w / N))]

/-- Below the minimum distance there is nothing to ripple. -/
theorem ripple_le {δ : ℝ} (hK : 1 ≤ K) (binomial : AtMostBinomial N A K) (hd : HasDistance A (δ * N))
    (below : x ≤ δ) (hδ : δ ≤ 1 / 2) : ripple N A x θ ≤ (N + 1) * (K * exp (-(2 * (δ - x) ^ 2) * N)) := by
  have : 0 ≤ δ - x := by linarith
  rw [ripple_eq]
  refine norm_sum_weights_le (fun w hw => by grind) (by positivity) fun w hw => ?_
  obtain ⟨pos, hw⟩ := Finset.mem_Icc.1 hw
  rw [h.norm_share hx]
  rcases lt_or_ge (w : ℝ) (δ * N) with low | high
  · rw [share, hd w pos low, zero_mul, zero_mul]; positivity
  rcases lt_or_ge N (2 * w) with heavy | light
  · exact (h.share_le_of_heavy hx hw heavy).trans (le_trans (by gcongr) (le_mul_of_one_le_left (exp_pos _).le hK))
  · have : δ ≤ w / N := (le_div_iff₀ (by exact_mod_cast show 0 < N by omega)).2 high
    exact (h.share_le hx (by linarith) binomial pos light).trans (by gcongr)

/-- In a window below `N / 2`, the bulk accounts for almost all of the ripple. The other entries are erased or heavy. -/
theorem norm_sum_bulk_le_ripple {U : Sheet} {e : Edge} (hN : 0 < N) (hd : HasDistance A (U.dist e * N)) :
    ‖∑ w ∈ U.bulk e N, share N A x w * Complex.exp (w * θ * Complex.I)‖ ≤
      ripple N A x θ + (N + 1) * exp (-(2 * (1 / 2 - x) ^ 2) * N) := by
  have sub : U.bulk e N ⊆ Finset.Icc 1 N := fun w hw => by
    obtain ⟨le, bulk⟩ := (Sheet.mem_bulk e).1 hw
    refine Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero ?_, le⟩
    rintro rfl
    exact not_le.2 (U.dist_mem e).1 (bulk.trans_eq e.order_zero)
  have split := Finset.sum_sdiff (f := fun w => share N A x w * Complex.exp (w * θ * Complex.I)) sub
  rw [eq_sub_of_add_eq' split, ripple_eq]
  refine (norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_sum_weights_le (fun w hw => by grind) (exp_pos _).le fun w hw => ?_))
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Sheet.mem_bulk, not_and, not_le] at hw
  obtain ⟨⟨pos, le⟩, outside⟩ := hw
  rw [h.norm_share hx]
  rcases lt_or_ge N (2 * w) with heavy | light
  · exact h.share_le_of_heavy hx le heavy
  · have low : (w : ℝ) < U.dist e * N := (div_lt_iff₀ (by exact_mod_cast hN)).1 (e.order_of_le light ▸ outside le)
    rw [share, hd w pos low, zero_mul, zero_mul]; positivity

end Feasible

/-- On the edge, a sum of terms is a Fourier coefficient of their shares. -/
theorem Sheet.norm_sum_monomial (U : Sheet) (e : Edge) (hθ : θ ∈ Icc 0 (e.maxFreq U.σ)) {t : Finset ℕ}
    (ht : ∀ w ∈ t, w ≤ N) :
    ‖∑ w ∈ t, (A w * (2 ^ N / size N A) : ℝ) * U.monomial e N w (e.path θ)‖ =
      ‖∑ w ∈ t, share N A (U.edgeWeight e θ) w * Complex.exp (w * θ * Complex.I)‖ := by
  have norm := U.norm_on_edge e θ hθ
  have pos := sub_pos.2 (U.edgeWeight_mem_Ioo e hθ).2
  simp only [Sheet.monomial, U.ratio_on_edge e θ hθ]
  generalize U.edgeWeight e θ = x at *
  have ne : ((1 - x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pos.ne'
  -- All the terms share a phase `u^N`. The frequency is `θ` or `-θ`, which makes no difference to a real sequence.
  obtain ⟨u, hu⟩ : ∃ u, U.P₀ e (e.path θ) = (1 - x : ℝ) * u := ⟨_, (mul_div_cancel₀ _ ne).symm⟩
  rw [hu, norm_mul, Complex.norm_real, norm_of_nonneg pos.le] at norm
  have unit : ‖u‖ = 1 := by nlinarith
  calc _ = ‖u ^ N * ∑ w ∈ t, share N A x w * Complex.exp (w * (-(e.dir * θ) * Complex.I))‖ := by
        rw [Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun w hw => ?_)
        rw [share, Complex.exp_nat_mul, hu, Complex.ofReal_div, mul_mul_mul_comm, div_mul_cancel₀ _ ne]
        generalize A w * (2 ^ N / size N A) = c, 1 - x = y
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (ht w hw)
        rw [Nat.add_sub_cancel_left]
        push_cast
        ring
    _ = _ := by
        rw [norm_mul, norm_pow, unit, one_pow, one_mul]
        cases e
        · rw [← Complex.norm_conj]; simp [Edge.dir, ← Complex.exp_conj, mul_assoc]
        · simp [Edge.dir, mul_assoc]

end DelsarteLimit
