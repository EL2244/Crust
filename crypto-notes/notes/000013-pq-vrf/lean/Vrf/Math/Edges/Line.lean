import Vrf.Math.Edges.Statement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # One line: the edges -/
noncomputable section
namespace Vrf.Math.Edges
open Finset
variable {S N I : ℝ}

theorem wt_pos (n : ℤ) : 0 < wt S N I n := Real.exp_pos _
@[simp] theorem wt_zero : wt S N I 0 = 1 := by simp [wt]
theorem wt_neg (n : ℤ) : wt S N I (-n) = wt S N (-I) n := by unfold wt; congr 2; push_cast; ring
theorem wt_add (m n : ℤ) : wt S N I (m + n) = wt S N I m * wt S N (I + m * N) n := by
  unfold wt; rw [← Real.exp_add]; congr 1; push_cast; ring

theorem summable_wt_nat (hS : 0 < S) (hN : 0 < N) (I : ℝ) : Summable fun k : ℕ => wt S N I k := by
  refine .of_nonneg_of_le (fun k => (wt_pos _).le) (fun k => ?_)
    (Real.summable_exp_neg_nat.mul_left (Real.exp ((I - S) ^ 2 / N / (2 * S))))
  rw [← Real.exp_add, wt, Real.exp_le_exp, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity),
    div_add' _ _ _ hN.ne', le_div_iff₀ hN]
  push_cast
  nlinarith [sq_nonneg (k * N + (I - S))]
theorem summable_wt_succ (hS : 0 < S) (hN : 0 < N) (I : ℝ) : Summable fun k : ℕ => wt S N I (k + 1) := by
  simpa using (summable_nat_add_iff 1).2 (summable_wt_nat hS hN I)
theorem summable_wt (hS : 0 < S) (hN : 0 < N) (I : ℝ) : Summable (wt S N I) :=
  .of_nat_of_neg_add_one (summable_wt_nat hS hN I) (by simpa only [wt_neg] using summable_wt_succ hS hN (-I))
theorem summable_alt {f : ℕ → ℝ} (h : Summable f) : Summable fun k => (-1) ^ k * f k :=
  .of_norm (by simpa using h.norm)

/-- The alternating sum of the weights beyond the edge towards `y + V`. -/
def tail (S N I : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * wt S N I (k + 1)

theorem away_eq : away S N I = tail S N |I| := rfl
theorem back_eq : back S N I = if -N ≤ I ∧ I < N then tail S N (-|I|) else 1 - tail S N |I| := by
  simp only [back, g, wt_neg]; rfl

theorem tail_step (hS : 0 < S) (hN : 0 < N) (I : ℝ) : tail S N I = wt S N I 1 * (1 - tail S N (I + N)) := by
  rw [tail, (summable_alt (summable_wt_succ hS hN I)).tsum_eq_zero_add, tail, mul_sub, ← tsum_mul_left, sub_eq_add_neg,
    ← tsum_neg]
  congr 1
  · simp
  · refine tsum_congr fun k => ?_
    have := wt_add (S := S) (N := N) (I := I) 1 (k + 1)
    push_cast at this ⊢
    rw [one_mul] at this
    rw [add_comm (_ + 1 : ℤ) 1, this]; ring

theorem antitone_wt (hS : 0 < S) (hN : 0 < N) (hI : -N ≤ I) : Antitone fun k : ℕ => wt S N I (k + 1) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [wt, wt, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hN.le]

theorem tail_nonneg (hS : 0 < S) (hN : 0 < N) (hI : -N ≤ I) : 0 ≤ tail S N I := by
  simpa [tail] using (antitone_wt hS hN hI).alternating_series_le_tendsto
    (summable_wt_succ hS hN I).tendsto_alternating_series_tsum 0
theorem tail_le_one (hS : 0 < S) (hN : 0 < N) (hI : 0 ≤ I) : tail S N I ≤ 1 := by
  have h : wt S N I 1 ≤ 1 := by
    rw [wt, Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    push_cast; linarith
  rw [tail_step hS hN]
  nlinarith [tail_nonneg hS hN (I := I + N) (by linarith), wt_pos (S := S) (N := N) (I := I) 1]

theorem up_eq (hN : 0 < N) : up S N I = if -N ≤ I then tail S N I else 1 - tail S N (-I) := by
  rw [up, away_eq, back_eq]
  by_cases h : 0 ≤ I
  · rw [if_pos h, if_pos (by linarith), abs_of_nonneg h]
  · have h' : I < N := by linarith
    simp [h, h', abs_of_neg (not_le.1 h)]
theorem down_eq (hN : 0 < N) : down S N I = if I < N then tail S N (-I) else 1 - tail S N I := by
  rw [down, away_eq, back_eq]
  by_cases h : 0 ≤ I
  · have h' : -N ≤ I := by linarith
    simp [h, h', abs_of_nonneg h]
  · rw [if_neg h, if_pos (by linarith), abs_of_neg (not_le.1 h)]

theorem receives (hS : 0 < S) (hN : 0 < N) (I : ℝ) :
    wt S N I (-1) * up S N (I - N) + wt S N I 1 * down S N (I + N) = 1 := by
  have key (J : ℝ) : wt S N J (-1) * tail S N (J - N) + wt S N J 1 * (1 - tail S N (J + N)) = 1 := by
    have h := wt_add (S := S) (N := N) (I := J) (-1) 1
    simp only [neg_add_cancel, wt_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at h
    rw [← tail_step hS hN, tail_step hS hN (J - N), ← mul_assoc, ← h, sub_add_cancel]; ring
  rw [up_eq hN, down_eq hN]
  by_cases h : 0 ≤ I
  · rw [if_pos (by linarith), if_neg (by linarith), key]
  · have := key (-I)
    rw [wt_neg, neg_neg, ← wt_neg] at this
    rw [if_neg (by linarith), if_pos (by linarith), show -(I - N) = -I + N by ring, show -(I + N) = -I - N by ring]
    linarith

/-- The alternating sum of all the weights of the line. -/
theorem hasSum_tails (hS : 0 < S) (hN : 0 < N) (I : ℝ) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * wt S N I n) (1 - (tail S N I + tail S N (-I))) := by
  have e (k : ℕ) : (-1 : ℝ) ^ ((k : ℤ) + 1) = -(-1) ^ k := by
    rw [zpow_add_one₀ (by norm_num), zpow_natCast]; ring
  have e' (k : ℕ) : (-1 : ℝ) ^ (-((k : ℤ) + 1)) = -(-1) ^ k := by
    rw [zpow_neg, e, inv_neg, ← inv_pow, inv_neg, inv_one]
  have h := HasSum.of_add_one_of_neg_add_one (f := fun n : ℤ => (-1 : ℝ) ^ n * wt S N I n)
    (by simpa only [e, neg_mul] using (summable_alt (summable_wt_succ hS hN I)).hasSum.neg)
    (by simpa only [e', neg_mul, wt_neg] using (summable_alt (summable_wt_succ hS hN (-I))).hasSum.neg)
  convert h using 1
  simp only [tail, zpow_zero, wt_zero]; ring

theorem hasSum_even_odd {f : ℤ → ℝ} {a b : ℝ} (h0 : HasSum (fun n => f (2 * n)) a) (h1 : HasSum (fun n => f (2 * n + 1)) b) :
    HasSum f (a + b) := by
  have i0 : Function.Injective fun n : ℤ => 2 * n := fun a b h => by simpa using h
  have i1 : Function.Injective fun n : ℤ => 2 * n + 1 := fun a b h => by simpa using h
  have c : IsCompl (Set.range fun n : ℤ => 2 * n) (Set.range fun n : ℤ => 2 * n + 1) := by
    refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (Set.eq_univ_of_forall fun n => ?_)⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, h⟩; simp only at h; omega
    · rcases Int.even_or_odd' n with ⟨k, h | h⟩
      exacts [.inl ⟨k, h.symm⟩, .inr ⟨k, h.symm⟩]
  exact (i0.hasSum_range_iff.2 h0).add_isCompl c (i1.hasSum_range_iff.2 h1)

theorem tails_eq (hS : 0 < S) (hN : 0 < N) (I : ℝ) : tail S N I + tail S N (-I) =
    1 + (∑' n : ℤ, wt S N I (2 * n + 1) - ∑' n : ℤ, wt S N I (2 * n)) := by
  have h0 : Summable (wt S N I ∘ fun n : ℤ => 2 * n) := (summable_wt hS hN I).comp_injective fun a b h => by simpa using h
  have h1 : Summable (wt S N I ∘ fun n : ℤ => 2 * n + 1) := (summable_wt hS hN I).comp_injective fun a b h => by simpa using h
  have e0 (n : ℤ) : (-1 : ℝ) ^ (2 * n) = 1 := by rw [zpow_mul]; simp
  have e1 (n : ℤ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [zpow_add_one₀ (by norm_num), e0, one_mul]
  have h := hasSum_even_odd (f := fun n : ℤ => (-1 : ℝ) ^ n * wt S N I n)
    (by simpa only [e0, one_mul, Function.comp_def] using h0.hasSum)
    (by simpa only [e1, neg_one_mul, Function.comp_def] using h1.hasSum.neg)
  have := h.unique (hasSum_tails hS hN I)
  linarith

theorem sum_central (h : -N ≤ I ∧ I < N) : away S N I + back S N I = tail S N I + tail S N (-I) := by
  rw [away_eq, back_eq, if_pos h]
  rcases abs_cases I with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e, add_comm]

theorem line : Line := fun S N I hS hN => by
  refine ⟨tail_nonneg hS hN (by linarith [abs_nonneg I]), ?_, receives hS hN I, ?_⟩
  · rw [back_eq]
    split_ifs with h
    · exact tail_nonneg hS hN (by rw [neg_le_neg_iff, abs_le]; exact ⟨h.1, h.2.le⟩)
    · linarith [tail_le_one hS hN (abs_nonneg I)]
  · split_ifs with h
    · rw [sum_central h, tails_eq hS hN]
    · rw [back, if_neg h]; ring
end Vrf.Math.Edges
