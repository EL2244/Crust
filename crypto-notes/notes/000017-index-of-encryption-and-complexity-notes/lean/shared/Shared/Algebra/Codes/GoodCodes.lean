import Shared.Algebra.Codes.GilbertVarshamov
import Shared.Probability.Concentration.HammingBall
import Shared.Probability.Concentration.Hoeffding
import Shared.Probability.Fourier.Binary

/-! # Good binary codes exist

The Gilbert–Varshamov bound in terms of entropy, and its counterpart for small bias. -/

open Finset

/-- At every length there is a binary linear code of relative distance `δ` and any rate up to `1 - h(δ)`. -/
theorem LinearCode.exists_binary_of_entropy (ι : Type*) [Fintype ι] {δ : ℝ} (h0 : 0 ≤ δ) (half : δ ≤ 1 / 2) {k : ℕ}
    (hk : k < Fintype.card ι * (1 - binaryEntropy δ) + 1) :
    ∃ C : LinearCode (ZMod 2) ι, C.dim = k ∧ C.DistanceAtLeast (δ * Fintype.card ι) := by
  obtain ⟨C, hdim, hC⟩ := LinearCode.exists_dim_distanceAtLeast (ZMod 2) ι (k := k) (r := ⌊Fintype.card ι * δ⌋₊) <| by
    have vol := sum_choose_le_two_rpow_binaryEntropy (n := Fintype.card ι) h0 half (Nat.floor_le (by positivity))
    have lt : (2 : ℝ) ^ k * 2 ^ (Fintype.card ι * binaryEntropy δ) < 2 ^ (Fintype.card ι + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)
    rw [ZMod.card, Code.ballVolume_two]
    exact_mod_cast (mul_le_mul_of_nonneg_left vol (by positivity)).trans_lt lt
  exact ⟨C, hdim, hC.mono le_rfl (by linarith [Nat.lt_floor_add_one (Fintype.card ι * δ)])⟩

/-- Some `2 (n + 1) / ε²` words of length `n` form an `ε`-biased multiset. -/
theorem SmallBias.exists_of_card (Ω ι : Type*) [Fintype Ω] [Nonempty Ω] [Fintype ι] {ε : ℝ} (hε : 0 ≤ ε)
    (h : 2 * (Fintype.card ι + 1) ≤ Fintype.card Ω * ε ^ 2) : ∃ s : Ω → ι → ZMod 2, (law s).SmallBias ε := by
  classical
  obtain ⟨s, -, hs⟩ := Law.exists_sample_forall_abs_lt (ι := Ω) (μ := unif (ι → ZMod 2)) (ε := ε) (univ : Finset (ι → ZMod 2))
    (fun y x => bitSign (y ⬝ᵥ x)) (l := -1) (u := 1) (fun y _ x => abs_le.1 (abs_bitSign _).le) hε <| by
    have two : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
    have := pow_lt_pow_left₀ two zero_le_two (Nat.succ_ne_zero (Fintype.card ι))
    rw [← Real.exp_nat_mul, pow_succ] at this
    rw [card_univ, Fintype.card_fun, ZMod.card, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    push_cast at this ⊢
    exact this.trans_le (Real.exp_le_exp.2 (by rw [le_div_iff₀ (by norm_num)]; linarith))
  refine ⟨s, fun y hy => ?_⟩
  have := (hs y (mem_univ y)).le
  rw [Law.bias, ex_law, ex_unif]
  simpa only [Cube.ex_bitSign_dotProduct, ite_eq_right hy, sub_zero] using this
