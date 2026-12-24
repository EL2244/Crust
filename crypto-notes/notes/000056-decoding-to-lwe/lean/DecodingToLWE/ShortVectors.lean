import DecodingToLWE.ShortVectors.Finding
import DecodingToLWE.ShortVectors.Parameters
import DecodingToLWE.ShortVectors.WorstCase
import DecodingToLWE.Translation.RegularSecrets

/-! # Lattices with a planted short vector (Section 12.2)

The solution x of a sparse subset sum gives the short vector (x, -1) in the lattice of (H | H x). There is no other vector that
is nearly as short, and with a uniform target there is none at all (`Counting`). Short-Lists says that the two cases cannot be
told apart. Therefore x is hard to find (`Finding`), and the length of the shortest vector is hard to approximate
(`WorstCase`). -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Filter Matrix ShortVectors
variable {𝒜 : Attackers} {ε r : ℝ} {N u w B q K : ℕ}

/-! ## The gap -/

theorem ShortVectors.Fits.unionBound_le (fits : Fits N u w B r) : unionBound (Fin (N - 1)) u r ≤ 2 ^ (-(u : ℝ) / 2) := by
  have := fits.weight_pos.trans_le fits.weight_le
  rw [unionBound, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.sub_add_cancel (by omega)]
  exact fits.union_bound

theorem ShortVectors.Fits.prShort_le [NeZero q] (fits : Fits N u w B r) (large : N ≤ q) :
    prShort q u (Fin (N - 1)) r ≤ 2 ^ (-(u : ℝ) / 2) :=
  (ShortVectors.prShort_le (by linarith [fits.radius_nonneg, fits.radius_lt, (Nat.cast_le (α := ℝ)).2 large])).trans
    fits.unionBound_le

/-- **Corollary 12.2 (a) and (b).** -/
theorem lattice_gap : LatticeGap := by
  rintro ε ⟨pos, half⟩
  filter_upwards [eventually_fits pos half] with N fits
  intro J large u w r matrix
  replace fits : Fits N u w _ r := fits
  have radius : 2 * r < (2 ^ J : ℕ) := fits.radius_lt.trans_le (Nat.cast_le.2 large)
  have likely := sub_le_sub_left fits.unionBound_le 1
  refine ⟨likely.trans (no_short_vector (q := 2 ^ J) fits.radius_nonneg (by linarith [fits.radius_nonneg])), ?_⟩
  rw [Law.pr_prod']
  refine Law.const_le_ex_support _ fun x regular => ?_
  obtain ⟨T, (size : T.card = w), rfl⟩ := exists_set_of_regular fits.weight_pos fits.weight_le regular
  have planted := length_planted T
  rw [size] at planted
  refine (likely.trans (only_planted (x := fun j => if j ∈ T then 1 else 0) (fun j => ?_) radius)).trans
    (Law.pr_mono _ fun H only => ⟨⟨planted_in_lattice H _, planted.trans_le fits.planted_le⟩, planted, only⟩)
  by_cases chosen : j ∈ T <;> simp [chosen]

/-! ## The hardness -/

/-- Lemma 7.1 (a) for circuits: a subset sum stays hard when its lists are lengthened to fill `n` columns. -/
theorem ShortVectors.longer_lists [NeZero q] {n : ℕ}
    (hard : 𝒜.DecisionHard (subsetSum q u w B) (((K ^ 100) ^ 30) ^ 100) (1 / (((K ^ 100) ^ 30) ^ 100 : ℕ))) (lists : 0 < w)
    (long : 0 < B) (fit : w * B ≤ n) (two : 2 ≤ K) (hq : q ≤ K) (hu : u ≤ K) (hn : n ≤ K) :
    𝒜.DecisionHard (regularSum q u n w) K (1 / K) := by
  have hw : w ≤ K := (Nat.le_mul_of_pos_right _ long).trans (fit.trans hn)
  have hB : B ≤ K := (Nat.le_mul_of_pos_left _ lists).trans (fit.trans hn)
  have : NeZero B := ⟨long.ne'⟩
  have programs := Attackers.programHard_subsetSum (K := K ^ 100) (.zmod _) lists (by poly) (by poly) (by poly) (by poly)
    (by poly) hard
  rw [← pow_mul, show 100 * 20 = 2000 from rfl] at programs
  exact Attackers.decisionHard_regularSum (V := Fin B) (.zmod _) lists (by rwa [Fintype.card_fin]) two hq hu hn programs

/-- The lists of Short-Lists, with ε / 2 in place of ε, fit into the N - 1 columns of H. So (H, H x) is pseudorandom. -/
theorem ShortVectors.pseudorandom (hard : ShortLists 𝒜) (pos : 0 < ε) (half : ε < 1 / 2) (c : ℕ) :
    Polynomially fun N S δ => ∀ J : ℕ, 2 ^ J ≤ N ^ c →
      𝒜.DecisionHard (regularSum (2 ^ J) (latticeRows ε N) (N - 1) (latticeWeight ε N)) S δ := fun j => by
  obtain ⟨k, hk⟩ : ∃ k, k = c + j + 1 := ⟨_, rfl⟩
  obtain ⟨a, loss⟩ : ∃ a, ∀ N : ℕ, N ^ a = (((N ^ k) ^ 100) ^ 30) ^ 100 := ⟨k * 100 * 30 * 100, fun N => by simp only [pow_mul]⟩
  filter_upwards [eventually_fits pos half, eventually_ge_atTop 2,
    (tendsto_rows pos).eventually (hard (ε / 2) ⟨by linarith, by linarith⟩ (2 * c) (2 * a))] with N fits two short J small
  -- What is polynomial in N is polynomial in the number of rows.
  have power (a : ℕ) : N ^ a ≤ latticeRows ε N ^ (2 * a) := (Nat.pow_le_pow_left fits.rank_le a).trans (pow_mul ..).ge
  have lists := Attackers.Indist.mono (short J (small.trans (power c))) (power a) (one_div_nat_le (by positivity) (power a))
  rw [loss] at lists
  have size : N ^ j ≤ N ^ k := by poly
  exact Attackers.Indist.mono (longer_lists lists fits.weight_pos fits.length_pos fits.lists_fit (by poly) (by poly)
    (fits.rows_lt.le.trans (by poly)) (by poly)) size (one_div_nat_le (by positivity) size)

/-- **Corollary 12.2, the hardness.** -/
theorem short_vectors (hard : ShortLists 𝒜) : ShortVectorsAreHard 𝒜 := by
  rintro ε ⟨pos, half⟩ c j
  obtain ⟨k, hk⟩ : ∃ k, k = c + j + 1 := ⟨_, rfl⟩
  filter_upwards [eventually_fits pos half, eventually_ge_atTop 2, pseudorandom hard pos half c j,
    pseudorandom hard pos half c (k * 20 * 30), failure_negligible pos (j + 1)]
    with N fits two decision stronger negligible J large small
  have stronger := Attackers.Indist.mono (S' := ((N ^ k) ^ 20) ^ 30) (stronger J small) (by simp only [pow_mul, le_rfl])
    (one_div_nat_le (by positivity) (show N ^ (j + 1) ≤ N ^ (k * 20 * 30) by poly))
  have search := hard_to_find stronger fits.weight_pos fits.weight_le (by omega) fits.planted_le (by poly) (by poly)
    (fits.rows_lt.le.trans (by poly))
  refine ⟨decision J small, search.mono (show N ^ j ≤ (N ^ k) ^ 20 by rw [← pow_mul]; poly) ?_⟩
  have twice := one_div_nat_le (S := N ^ j * 2) (T := N ^ (j + 1)) (by positivity) (Nat.mul_le_mul_left _ two)
  rw [Nat.cast_mul, ← div_div, Nat.cast_ofNat] at twice
  linarith only [fits.prShort_le large, negligible, twice]

/-- **The shortest vector is hard to approximate in the worst case.** The modulus is a power of two between N and 2 N. -/
theorem shortest_vector (hard : ShortLists 𝒜) : ShortestVectorIsHard 𝒜 := by
  rintro ε ⟨pos, half⟩ c
  filter_upwards [eventually_fits pos half, eventually_ge_atTop 30, pseudorandom hard pos half 2 ((c + 2) * 100),
    failure_negligible pos 1] with N fits thirty decision negligible
  have two : 2 ≤ N := by omega
  have tiny {e : ℕ} (pos : e ≠ 0) : 1 / ((N ^ e : ℕ) : ℝ) ≤ 1 / 30 := by
    simpa only [Nat.cast_ofNat] using one_div_nat_le (S := 30) (by omega) (thirty.trans (Nat.le_self_pow pos N))
  obtain ⟨J, large, small⟩ : ∃ J, N ≤ 2 ^ J ∧ 2 ^ J < 2 * N :=
    ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, Nat.pow_clog_lt_mul one_lt_two (by omega)⟩
  refine ⟨√(latticeWeight ε N + 1), Real.sqrt_pos.2 (by positivity), ?_⟩
  exact hard_in_worst_case (K := N ^ (c + 2))
    (Attackers.Indist.mono (decision J (small.le.trans (by poly))) (pow_mul ..).ge (tiny (by omega)))
    ((fits.prShort_le large).trans (negligible.trans (tiny one_ne_zero))) (by omega) (Nat.le_sub_one_of_lt fits.rows_lt)
    fits.weight_pos fits.weight_le (by rintro rfl; omega) small (by poly) (by poly)

end DecodingToLWE
