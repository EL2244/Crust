import LossyFunctions.Background
import LossyFunctions.Permutable.Sampler.Rejection
import LossyFunctions.Permutable.Sampler.Shape
import Shared.Cryptography.Efficient

/-!
# Drawing the midpoint of an exponentially long path

The hypergeometric law is drawn by rejection from a window about its center. The window is wide enough that the law
leaves it with exponentially small probability, and narrow enough that polynomially many trials succeed.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Finset

/-- The window extends for at least `p` widths on either side, and the weights have `p` binary digits. -/
def approxHypergeometric (p n t : ℕ) : Law ℕ :=
  rejection (t / 2 - width n t * p) (Nat.log 2 (2 * (width n t * p) + 1) + 1) p (2 * (48 * p) * p)
    (bell (approxMiss (4 * (2 * (6 * p) * (6 * p)) + p + 1)) n t)

theorem close_approxHypergeometric {p n t : ℕ} (pos : 0 < p) (h : t ≤ 2 * n) :
    Close ((288 * p + 2 * t + 3) / 2 ^ p) (approxHypergeometric p n t) (hypergeometric n t h) := by
  obtain ⟨Z, proportional⟩ := bell_proportional h
  have support : (hypergeometric n t h).support ⊆ range (t + 1) := fun j hj =>
    mem_range_succ_iff.2 (by_contra fun large => Law.mem_support.1 hj (by rw [mass_hypergeometric, ite_eq_right large]))
  generalize hypergeometric n t h = μ at *
  have wide := Nat.lt_pow_succ_log_self one_lt_two (2 * (width n t * p) + 1)
  have narrow : 2 ^ (Nat.log 2 (2 * (width n t * p) + 1) + 1) ≤ 6 * p * width n t := by
    rw [pow_succ]
    linarith [Nat.pow_log_le_self 2 (Nat.add_one_ne_zero (2 * (width n t * p))),
      Nat.mul_pos (show 0 < width n t from Nat.succ_pos _) pos]
  rw [Nat.succ_eq_add_one] at wide
  have center : 1 = Z * μ.mass (t / 2) := by rw [← proportional, bell_center, Rat.cast_one]
  have nonneg : 0 ≤ Z := (pos_of_mul_pos_left (center ▸ one_pos) (μ.mass_nonneg _)).le
  have one : 1 ≤ Z := center.trans_le (mul_le_of_le_one_right nonneg (μ.pr_le_one _))
  refine (close_rejection (Z := Z) (δ := 2 / 2 ^ p) (η := (t + 1) * (1 / 2 ^ p)) ?_ (fun i inside => ?_) ?_).mono
    (le_of_eq (by push_cast; ring))
  · -- The top of the bell fills a noticeable part of the window.
    let top := Ico ((t + 1) / 2) ((t + 1) / 2 + (width n t + 1) / 2)
    have high := top.card_nsmul_le_sum (fun j => Z * μ.mass j) (1 / 4) fun j hj => by
      have := (Rat.cast_le (K := ℝ)).2 (le_bell (n := n) (t := t) (j := j)
        (by rw [mem_Ico] at hj; unfold offset; omega))
      simpa [proportional] using this
    rw [← mul_sum, ← Law.pr_mem, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at high
    have half : (width n t : ℝ) ≤ 2 * ((width n t + 1) / 2 : ℕ) := by
      exact_mod_cast (by omega : width n t ≤ 2 * ((width n t + 1) / 2))
    have area : width n t ≤ 8 * Z := by linarith [mul_le_of_le_one_right nonneg (μ.pr_le_one (· ∈ top))]
    have narrow := (Nat.cast_le (α := ℝ)).2 narrow
    push_cast at narrow ⊢
    linarith [mul_le_mul_of_nonneg_left area (Nat.cast_nonneg p)]
  · -- Inside the window the series converges quickly.
    obtain ⟨low, high, error⟩ := approx_bell (n := n) (t := t) (j := t / 2 - width n t * p + i) (m := 6 * p)
      (by unfold offset; omega) p
    exact ⟨low, high, by simpa [proportional] using (Rat.cast_le (K := ℝ)).2 error⟩
  · -- Outside it every value is exponentially rare.
    rw [Law.pr_eq, μ.ex_eq_sum_of_subset support]
    refine (sum_le_card_nsmul _ _ (1 / 2 ^ p) fun j _ => ?_).trans_eq (by simp)
    split_ifs with inside
    · simp
    have rare := (Rat.cast_le (K := ℝ)).2 (bell_le (n := n) (t := t) (j := j) (p := p)
      (by rw [mem_Ico] at inside; unfold offset; omega))
    rw [mul_one]
    exact (le_mul_of_one_le_left (μ.mass_nonneg j) one).trans (by simpa [proportional] using rare)

theorem psample_approxHypergeometric {γ : Type} {e : γ → Tree} {p n t : γ → ℕ} (hp : PTime e p) (hn : BTime e n)
    (ht : BTime e t) : PSample e fun c => (approxHypergeometric (p c) (n c) (t c)).map Binary.mk := by
  simp only [approxHypergeometric, rejection, Law.map_map, Function.comp_def]
  polytime

/-- Whatever the coins, the answer has to be a possible midpoint. -/
def possible (n a b v : ℕ) : ℕ := if Climbs n a v ∧ Climbs n v b then v else (a + b) / 2

theorem midpoint_map_possible (n a b : ℕ) : (midpoint n a b).map (possible n a b) = midpoint n a b := by
  by_cases climbs : Climbs (2 * n) a b
  · refine Law.ext' fun φ => mul_left_cancel₀ (Nat.cast_ne_zero.2 (mt ways_eq_zero_iff.1 (not_not.2 climbs))) ?_
    rw [Law.ex_map, ways_mul_ex_midpoint n a b.lt_succ_self, ways_mul_ex_midpoint n a b.lt_succ_self]
    refine sum_congr rfl fun v _ => ?_
    unfold possible
    split_ifs with h
    · rfl
    · rcases not_and_or.1 h with no | no <;> simp [ways_eq_zero_iff.2 no]
  · simp [midpoint, climbs, possible]

theorem exists_midpointSampler : Nonempty MidpointSampler := by
  -- One number of coins serves for all lengths and heights of `k + 2` digits.
  obtain ⟨coins, sample, ptime_coins, ptime_sample, same⟩ := PSample.common (e := enc)
    (X := fun k => Str (k + 2) × Str (k + 2))
    (f := fun k x => (approxHypergeometric (2 * k + 12) (num x.1) (num x.2)).map Binary.mk)
    (psample_approxHypergeometric (by polytime) (by polytime) (by polytime)) (by polytime)
  refine ⟨coins, fun k n a b r => possible n a b (a + (sample k (bin _ n, bin _ (b - a)) r).val), fun k n a b r => ?_,
    fun k n a b r h => ?_, fun k n a b short => ?_, fun _ _ k hk => ptime_coins.pull k hk,
    fun γ e k n a b r hk hn ha hb hr => ?_⟩
  · unfold possible
    split_ifs <;> unfold Climbs at * <;> omega
  · unfold possible
    split_ifs <;> unfold Climbs at * <;> omega
  · by_cases climbs : Climbs (2 * n) a b
    · have height : b - a ≤ 2 * n := Nat.sub_le_iff_le_add'.2 climbs.2
      have error : (288 * (2 * k + 12) + 2 * (b - a) + 3) * 2 ^ k ≤ 1 * 2 ^ (2 * k + 12) :=
        (Nat.mul_le_mul_right (m := 4096 * 2 ^ k) _ (by have := k.lt_two_pow_self; omega)).trans_eq (by ring)
      have fits : 2 * n < 2 ^ (k + 2) := by have := k.two_pow_pos; rw [pow_add]; omega
      rw [← law_map (sample k _) fun j => possible n a b (a + j.val), ← same, num_bin (by omega), num_bin (by omega),
        ← midpoint_map_possible, midpoint, dite_eq_left climbs]
      refine ((close_approxHypergeometric (Nat.succ_pos _) height).map fun j => possible n a b (a + j)).mono ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast error
    · have none (v : ℕ) : possible n a b v = (a + b) / 2 := ite_eq_right (by unfold Climbs at *; omega)
      exact .of_eq (by simp [none, midpoint, climbs]) (by positivity)
  · have drawn : PTime e fun c => sample (k c) (bin _ (n c), bin _ (b c - a c)) (r c) :=
      ptime_sample.pull (fun c => ⟨⟨k c, bin _ (n c), bin _ (b c - a c)⟩, r c⟩)
        ((PTree.node hk (PTime.pair (ptime_bin (by polytime) hn) (ptime_bin (by polytime) (hb.subNat ha)))).node hr)
    polytime

end LossyFunctions.Permutable
