import LatticeGap.Problems.Best
/-!
# Decoding with no radius given (Corollary 11.5(i))

We try every radius in a geometric progression of ratio `13/12`, and keep the closest lattice point returned. The
minimum distance lies between 1 and the length of any nonzero lattice vector, so the progression has polynomial length
even without the paper's use of LLL reduction.
-/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Filter Matrix

/-- The radius number `i`, for a gap of at most `4n`. -/
def trialRadius (n i : ℕ) : ℚ := (13 / 12) ^ i / (4 * n)

/-- The number of the last radius that has to be tried. -/
def lastRadius (n : ℕ) (B : IntBasis) : ℕ := 12 * ((4 * n * B.sqLength fun _ => 1).log2 + 1)

theorem exists_trialRadius {n : ℕ} {γ : ℝ} (B : IntBasis) (rank : 0 < B.rank) (lower : 1 ≤ γ) (upper : γ ≤ 4 * n) :
    ∃ i ≤ lastRadius n B,
      γ * trialRadius n i ≤ minDist B.lattice ∧ minDist B.lattice ≤ 13 / 12 * γ * trialRadius n i := by
  have hγ : 0 < γ := by linarith
  have hn : (0 : ℝ) < 4 * n := by linarith
  have long := B.one_le_minDist rank
  obtain ⟨i, below, above⟩ := exists_nat_pow_near (x := 4 * n * minDist B.lattice / γ) (y := 13 / 12)
    ((one_le_div hγ).2 (upper.trans (le_mul_of_one_le_right hn.le long))) (by norm_num)
  refine ⟨i, ?_, ?_⟩
  · have ones : (fun _ => 1 : Fin B.rank → ℤ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, rank⟩)
    have short : minDist B.lattice ≤ B.sqLength fun _ => 1 := (B.minDist_le_point ones).trans <|
      (le_self_pow₀ (B.one_le_norm_point ones) two_ne_zero).trans_eq
        (by rw [B.norm_point, Real.sq_sqrt (Nat.cast_nonneg _)])
    rw [← pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 13 / 12), lastRadius, pow_mul]
    generalize B.sqLength (fun _ => 1) = S at short
    calc _ ≤ 4 * n * minDist B.lattice := below.trans (div_le_self (by positivity) lower)
      _ ≤ 4 * n * S := by gcongr
      _ ≤ 2 ^ ((4 * n * S).log2 + 1) := mod_cast Nat.lt_log2_self.le
      _ ≤ _ := pow_le_pow_left₀ zero_le_two (by norm_num) _
  · rw [le_div_iff₀ hγ] at below
    rw [div_lt_iff₀ hγ, pow_succ] at above
    rw [trialRadius]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hn, le_div_iff₀ hn]
    constructor <;> linarith

/-- **Corollary 11.5(i).** The radius can be left out of the input, at the loss of a factor `13/12` in the gap. -/
theorem BDDIsEasy.decoding (easy : BDDIsEasy gap) : DecodingIsEasy widerGap := by
  obtain ⟨A, hA, often⟩ := easy
  obtain ⟨best, hbest, fails⟩ := exists_psample_closest (e := enc) (t := fun p : ℕ × Target => p.2)
    (fun p (i : Fin (lastRadius p.1 p.2.basis + 1)) => A (p.1, p.2, ⟨trialRadius p.1 i⟩)) (by ptime) (by polytime)
    (hA.call (n := fun p : Σ p : ℕ × Target, Fin (lastRadius p.1 p.2.basis + 1) =>
      (p.1.1, p.1.2, ⟨trialRadius p.1.1 p.2⟩)) (by polytime))
  refine ⟨best, samplable_iff.2 hbest, (often.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro n ⟨solves, hn⟩ t ⟨rank, y, mem, near⟩
  have lower := three_le_gap hn
  obtain ⟨i, hi, sparse, wide⟩ :=
    exists_trialRadius (n := n) (γ := gap n) t.basis (by omega) (by linarith) (by linarith [gap_le hn])
  refine le_trans (solves (t, ⟨trialRadius n i⟩) ⟨rank.le, ?_, ⟨y, mem, near.trans ?_⟩, sparse⟩)
    (pr_le_of_le_prod (fails (n, t)) ⟨i, Nat.lt_succ_of_le hi⟩)
  · unfold trialRadius
    positivity
  · exact (div_le_iff₀' (two_pos.trans_le (two_le_widerGap hn))).2 wide

/-- By repetition, a decoder can be made to fail with probability at most `3 ^ (-n - 1)`. -/
theorem DecodingIsEasy.amplify (easy : DecodingIsEasy widerGap) :
    ∃ A : ∀ p : ℕ × Target, Law (Fin p.2.basis.dim → Binary ℤ), Samplable A ∧ ∃ᶠ n in atTop, ∀ t : Target,
      t.basis.rank = n → t.IsWithin (minDist t.basis.lattice / widerGap n) →
        1 - (A (n, t)).pr t.IsClosest ≤ (1 / 3) ^ (n + 1) := by
  obtain ⟨A, hA, often⟩ := easy
  obtain ⟨best, hbest, fails⟩ := exists_psample_closest (e := enc) (t := fun p : ℕ × Target => p.2)
    (fun p (_ : Fin (p.1 + 1)) => A p) (by ptime) (by ptime) ((samplable_iff.1 hA).pull _ ptree_ext)
  refine ⟨best, samplable_iff.2 hbest, often.mono fun n solves t rank near => (fails (n, t)).trans ?_⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (sub_nonneg.2 (Law.pr_le_one _ _)) (by linarith [solves t ⟨rank, near⟩]) _

end LatticeGap
