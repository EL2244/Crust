import LossyFunctions.Permutable.Sampler.Missing
import Shared.Cryptography.Definitions.Attackers
import Shared.Complexity.Bits.Binary
import Shared.Probability.Basic
import Shared.Probability.Sampling

/-!
# Rejection sampling with approximate weights

Draw a number uniformly from a window, keep it with a probability close to its weight, and try again if it is not kept.
-/

noncomputable section
namespace LossyFunctions.Permutable
open Complexity Cryptography Finset

theorem ex_num (l : ℕ) (φ : ℕ → ℝ) : ((unif (Str l)).ex fun x => φ (num x)) = (∑ i ∈ range (2 ^ l), φ i) / 2 ^ l := by
  rw [ex_unif, ← Fin.sum_univ_eq_sum_range, ← (binEquiv l).symm.sum_comp]
  simp [binEquiv]

/-- A biased coin from `p` fair ones. -/
theorem abs_pr_num_lt_sub_le (p : ℕ) {q : ℚ} (nonneg : 0 ≤ q) (le : q ≤ 1) :
    |((unif (Str p)).pr fun y => (num y : ℚ) < 2 ^ p * q) - q| ≤ 1 / 2 ^ p := by
  have fits : ⌈2 ^ p * q⌉₊ ≤ 2 ^ p := Nat.ceil_le.2 (by simpa using le)
  have low : (2 ^ p * q : ℝ) ≤ ⌈2 ^ p * q⌉₊ := by exact_mod_cast Nat.le_ceil (2 ^ p * q)
  have high : ⌈2 ^ p * q⌉₊ < (2 ^ p * q + 1 : ℝ) := by
    exact_mod_cast Nat.ceil_lt_add_one (a := 2 ^ p * q) (by positivity)
  simp only [← Nat.lt_ceil]
  rw [Law.pr_eq, ex_num p fun i => if i < ⌈2 ^ p * q⌉₊ then 1 else 0, sum_boole, range_eq_Ico,
    Ico_filter_lt_of_le_right fits, Nat.card_Ico, Nat.sub_zero, div_sub' (by positivity),
    abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- If one trial yields each outcome with nearly `c` times its due probability, then the first success has nearly the
right law. -/
theorem close_first_success {Ω α : Type} {ν : Law Ω} {keep : Ω → Prop} [DecidablePred keep] {f : Ω → α} {μ : Law α}
    {c ε : ℝ} {M : ℕ} (often : 1 ≤ M * c) (trial : ∀ E, |(ν.pr fun ω => keep ω ∧ E (f ω)) - c * μ.pr E| ≤ c * ε)
    (p : ℕ) (default : Ω) : Close (1 / 2 ^ p + 2 * ε)
      ((ν.iid (Fin (2 * M * p))).map fun x => f (((List.ofFn x).find? (keep ·)).getD default)) μ := by
  have pos : 0 < c := pos_of_mul_pos_right (zero_lt_one.trans_le often) (Nat.cast_nonneg M)
  have kept : |ν.pr keep - c| ≤ c * ε := by simpa [Law.pr_eq_one μ fun _ => trivial] using trial fun _ => True
  rcases le_total (1 / 2) ε with large | small
  · exact close_of_pr_le fun E => (Law.pr_le_one _ _).trans
      (by linarith [μ.pr_nonneg E, show (0 : ℝ) ≤ 1 / 2 ^ p by positivity])
  refine Close.trans (((ν.close_iid_find? keep _ default).map f).mono ?_) fun E => le_of_mul_le_mul_left ?_ pos
  · refine pow_le_inv_two_pow (Nat.pos_of_ne_zero fun zero => ?_) (sub_nonneg.2 (ν.pr_le_one _)) ?_ p
    · norm_num [show M = 0 by omega] at often
    have half : c ≤ 2 * ν.pr keep := by linarith [(abs_le.1 kept).1, mul_le_mul_of_nonneg_left small pos.le]
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg M), ν.pr_nonneg keep]
  · have joint := trial E
    have scaled := mul_le_mul kept ((ν.cond keep).pr_le_one fun ω => E (f ω)) (Law.pr_nonneg _ _)
      ((abs_nonneg _).trans kept)
    rw [← Law.pr_mul_pr_cond] at joint
    rw [← abs_of_nonneg ((ν.cond keep).pr_nonneg _), ← abs_mul] at scaled
    calc _ = |c * (((ν.cond keep).pr fun ω => E (f ω)) - μ.pr E)| := by rw [abs_mul, abs_of_pos pos]; rfl
      _ ≤ _ := by rw [abs_le] at joint scaled ⊢; constructor <;> linarith [joint.1, joint.2, scaled.1, scaled.2]

/-- The window has `2 ^ w` numbers, from `start` on, and weights are read to `p` binary places. -/
def rejection (start w p trials : ℕ) (weight : ℕ → ℚ) : Law ℕ :=
  ((unif (Str w × Str p)).iid (Fin trials)).map fun x =>
    start + num (((List.ofFn x).find? fun c => (num c.2 : ℚ) < 2 ^ p * weight (start + num c.1)).getD
      (fun _ => 0, fun _ => 0)).1

/-- The weights are nearly proportional to `μ` and not too small on average, and `μ` rarely leaves the window. -/
theorem close_rejection {start w p M : ℕ} {weight : ℕ → ℚ} {μ : Law ℕ} {Z δ η : ℝ} (often : 2 ^ w ≤ M * Z)
    (inside : ∀ i < 2 ^ w, 0 ≤ weight (start + i) ∧ weight (start + i) ≤ 1 ∧
      |(weight (start + i) : ℝ) - Z * μ.mass (start + i)| ≤ δ)
    (outside : μ.pr (· ∉ Ico start (start + 2 ^ w)) ≤ η) :
    Close (1 / 2 ^ p + 2 * (M * (1 / 2 ^ p + δ) + η)) (rejection start w p (2 * M * p) weight) μ := by
  have often : 1 ≤ M * (Z / 2 ^ w) := by rwa [← mul_div_assoc, one_le_div (by positivity)]
  have pos := pos_of_mul_pos_right (zero_lt_one.trans_le often) (Nat.cast_nonneg M)
  refine close_first_success (keep := fun c : Str w × Str p => (num c.2 : ℚ) < 2 ^ p * weight (start + num c.1))
    (f := fun c => start + num c.1) often (fun E => ?_) p _
  have : DecidablePred E := Classical.decPred E
  have window : Z / 2 ^ w * (μ.pr fun v => E v ∧ v ∈ Ico start (start + 2 ^ w)) =
      (unif (Str w)).ex fun x => if E (start + num x) then Z * μ.mass (start + num x) else 0 := by
    rw [ex_num w fun i => if E (start + i) then Z * μ.mass (start + i) else 0,
      μ.pr_congr (F := (· ∈ (Ico start (start + 2 ^ w)).filter E)) fun v => by rw [mem_filter, and_comm], Law.pr_mem,
      sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, div_mul_eq_mul_div, mul_sum]
    simp only [mul_ite, mul_zero]
  have near : |((unif (Str w × Str p)).pr fun c =>
      (num c.2 : ℚ) < 2 ^ p * weight (start + num c.1) ∧ E (start + num c.1)) -
      Z / 2 ^ w * μ.pr fun v => E v ∧ v ∈ Ico start (start + 2 ^ w)| ≤ 1 / 2 ^ p + δ := by
    rw [window, unif_prod]
    refine (unif (Str w)).abs_ex_sub_le_const (φ := fun x => (unif (Str p)).pr fun y =>
      (num y : ℚ) < 2 ^ p * weight (start + num x) ∧ E (start + num x)) fun x => ?_
    obtain ⟨nonneg, le, near⟩ := inside _ (num_lt x)
    have := (abs_sub_le _ _ _).trans (add_le_add (abs_pr_num_lt_sub_le p nonneg le) near)
    by_cases h : E (start + num x)
    · simpa only [h, and_true, ite_true] using this
    · rw [ite_eq_right h, Law.pr_eq_zero _ fun _ both => h both.2, sub_zero, abs_zero]
      exact (abs_nonneg _).trans this
  have first := mul_le_mul_of_nonneg_right often ((abs_nonneg _).trans near)
  have second := mul_le_mul_of_nonneg_left
    ((μ.pr_mono (E := fun v => E v ∧ v ∉ Ico start (start + 2 ^ w)) fun _ h => h.2).trans outside) pos.le
  have := mul_nonneg pos.le (μ.pr_nonneg fun v => E v ∧ v ∉ Ico start (start + 2 ^ w))
  rw [← μ.pr_and_add_pr_and_not E (· ∈ Ico start (start + 2 ^ w))]
  rw [abs_le] at near ⊢
  constructor <;> linarith [near.1, near.2]

end LossyFunctions.Permutable
