import SumOfPermutations.Corollary
import SumOfPermutations.Programming

/-!
# The theorems

Each construction with two summands is a presentation of random perfect matchings (`Constructions.lean`). The weighted
simulator is secure and fast for matchings (`Matchings.lean`), and for each construction one program implements it at
every size (`Programming/Constructions.lean`). Longer sums are in `Summands.lean`.
-/

namespace SumOfPermutations
open Translation (exists_program_sumOfTwo exists_program_edmd exists_program_keyedSumOfTwo exists_program_sumOfOne
  exists_program_keyedSumOfOne)

/-! ## Two permutations -/

theorem SimulatorProgram.Implements.meetsMainBound {X Q R : Shape} {S : SimulatorProgram X element Q R} {G K : Type} [AddGroup G]
    [Fintype G] [Finite K] [Finite (X.Value G K)] {T : Translation (bipartite G) K (X.Value G K) (Q.Value G K) (R.Value G K)} {C}
    (h : S.Implements G K T.simulator) (presents : T.Presents C) (large : 2 ^ 32 ≤ Fintype.card G) :
    S.MeetsMainBound G K C (S.size * 21) :=
  ⟨h.isFast (T.isFast (Real.natLog_two_le_logb _)) (le_trans (by norm_num) (le_logb_card large)) (by norm_num)
      (by gcongr; norm_num),
    fun _ _ q_pos q_le μ_ge μ_le => (h.simulates (presents.simulates_bipartite large q_pos q_le μ_ge μ_le)).mono le_rfl
      (by unfold bound; gcongr; norm_num)⟩

theorem two_permutations : TwoPermutations := by
  obtain ⟨S, implements⟩ := exists_program_sumOfTwo
  exact ⟨S, S.size * 21, fun G _ _ large => ⟨(implements G).meetsMainBound (presents_sumOfTwo G) large,
    fun q hq => (implements G).isPrompt (sumOfTwo_isPrompt large hq) (by norm_num)⟩⟩

theorem edmd_indifferentiable : EDMD := by
  obtain ⟨S, implements⟩ := exists_program_edmd
  exact ⟨S, _, fun G _ _ => (implements G).meetsMainBound (presents_edmd G)⟩

theorem cipher_with_two_keys : CipherWithTwoKeys := by
  obtain ⟨S, implements⟩ := exists_program_keyedSumOfTwo
  exact ⟨S, _, fun G K _ _ _ => (implements G K).meetsMainBound (presents_keyedSumOfTwo G K)⟩

/-! ## One permutation -/

theorem SimulatorProgram.Implements.meetsSingleBound {X Q : Shape} {S : SimulatorProgram X string Q string} {m : ℕ} {K : Type}
    [Finite K] [Finite (X.Value (Bits m) K)]
    {T : Translation (complete m) K (X.Value (Bits m) K) (Q.Value (Bits m) K) (ZMod 2 × Bits m)} {C}
    (h : S.Implements (Bits m) K T.simulator) (presents : T.Presents C) (large : 32 ≤ m + 1) :
    S.MeetsSingleBound m K C (S.size * 19) :=
  ⟨h.isFast (T.isFast ((complete m).log_le_n.trans_eq complete_n)) (by simp) (by norm_num) (by norm_num),
    fun _ _ q_pos q_le μ_ge μ_le => h.simulates (presents.simulates_complete large q_pos q_le μ_ge μ_le)⟩

theorem one_permutation : OnePermutation := by
  obtain ⟨S, implements⟩ := exists_program_sumOfOne
  exact ⟨S, _, fun m => (implements m).meetsSingleBound (presents_sumOfOne m)⟩

theorem cipher_with_one_key : CipherWithOneKey := by
  obtain ⟨S, implements⟩ := exists_program_keyedSumOfOne
  exact ⟨S, _, fun K _ m => (implements K m).meetsSingleBound (presents_keyedSumOfOne K m)⟩

/-! ## The front page -/

/-- Theorem 6.2 and Corollary 6.3, for strings of `n` bits. -/
theorem exists_xor_simulator : ∃ (S : PermutationSimulator 2) (c : ℝ), ∀ n : ℕ, 32 ≤ n →
    let N : ℝ := 2 ^ n
    let Secure := S.Simulates (Bits n) Unit (sumOfTwo (Bits n))
    S.IsFast (Bits n) Unit n c ∧
    (∀ q : ℕ, q ≤ N / 128 → Secure q (2 * n * (q / N) ^ (3 / 2 : ℝ) + 1000 * √q / N)) ∧
    ((1449 : ℝ) ≤ n → ∀ q : ℕ, q ≤ N / n ^ (2 / 3 : ℝ) → Secure q (3 / √(Real.logb 2 n))) ∧
    (N = 2 ^ 128 → Secure (2 ^ 121) 0.095) := by
  obtain ⟨S, c, main⟩ := two_permutations
  refine ⟨S, c, fun n hn => ?_⟩
  have card : Fintype.card (Bits n) = 2 ^ n := by simp
  have large := (Nat.pow_le_pow_right two_pos hn).trans card.ge
  have meets := (main (Bits n) large).1
  simpa only [card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow] using
    And.intro meets.1 (almost_all_queries S _ _ _ c large meets)

/-- For strings, the count of queries in `programs_are_simulators` is a whole number. -/
theorem SimulatorProgram.Simulates.indifferentiable {S : PermutationSimulator 2} {n q : ℕ} {c ε : ℝ}
    (secure : S.Simulates (Bits n) Unit (sumOfTwo (Bits n)) q ε) (fast : S.IsFast (Bits n) Unit n c) :
    (sumOfTwo (Bits n)).Indifferentiable q (2 * q + n) ε := by
  have usual := programs_are_simulators S _ _ _ q _ c _ fast secure
  rwa [show 2 * (q : ℝ) + n = (2 * q + n : ℕ) by push_cast; rfl, Nat.floor_natCast] at usual

theorem xor_of_two_permutations : XorOfTwoPermutations := fun n q hn hq => by
  obtain ⟨S, c, main⟩ := exists_xor_simulator
  obtain ⟨fast, secure, -⟩ := main n hn
  exact (secure q ((le_div_iff₀' (by norm_num)).2 (by exact_mod_cast hq))).indifferentiable fast

theorem at_128_bits : At128Bits := fun q hq => by
  obtain ⟨S, c, main⟩ := exists_xor_simulator
  obtain ⟨fast, -, -, secure⟩ := main 128 (by norm_num)
  exact ((secure rfl).mono hq le_rfl).indifferentiable fast

open Filter in
theorem advantage_vanishes : AdvantageVanishes := by
  obtain ⟨S, c, main⟩ := exists_xor_simulator
  refine ⟨S, c, fun n hn => (main n hn).1, fun ε pos => ?_⟩
  have limit : Tendsto (fun n : ℕ => 3 / √(Real.logb 2 n)) atTop (nhds 0) := tendsto_const_nhds.div_atTop <|
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)
  filter_upwards [limit.eventually_le_const pos, eventually_ge_atTop 1449] with n small hn q hq
  exact ((main n (by omega)).2.2.1 (by exact_mod_cast hn) q hq).mono le_rfl small

open Filter in
/-- One permutation, used twice, also lasts up to `2 ^ n / n ^ (2/3)` queries, where `n = m + 1`. -/
theorem one_permutation_vanishes : ∃ (S : SimulatorProgram element string (bit ⊗ string) string) (c : ℝ),
    (∀ m : ℕ, 32 ≤ m + 1 → S.IsFast (Bits m) Unit (m + 1 : ℕ) c) ∧
    ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ q : ℕ, q ≤ (2 ^ (m + 1) / (m + 1) ^ (2 / 3 : ℝ) : ℝ) →
      S.Simulates (Bits m) Unit (sumOfOne m) q ε := by
  obtain ⟨S, c, main⟩ := one_permutation
  refine ⟨S, c, fun m hm => (main m hm).1, fun ε pos => ?_⟩
  have grows : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have power := (tendsto_rpow_atTop (y := 2 / 3) (by norm_num)).comp grows
  have first := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop <|
    Real.tendsto_sqrt_atTop.comp ((Real.tendsto_logb_atTop one_lt_two).comp grows)
  filter_upwards [first.eventually_le_const (div_pos pos (by norm_num : (0 : ℝ) < 6)), power.eventually_ge_atTop (4 / ε),
    power.eventually_ge_atTop 256, eventually_ge_atTop 1448] with m small extra cap hm q hq
  obtain rfl | q_pos := q.eq_zero_or_pos
  · exact S.simulates_zero pos.le
  have large : (1448 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨-, μ, μ_ge, μ_le, le⟩ := exists_bound_le_vanishing (N := 2 ^ (m + 1)) (n := m + 1)
    (by rw [← Real.rpow_natCast]; push_cast; rfl) (by linarith) hq
  have q_le {t : ℝ} (t_pos : 0 < t) (h : t ≤ (m + 1 : ℝ) ^ (2 / 3 : ℝ)) : (q : ℝ) ≤ 2 ^ (m + 1) / t :=
    hq.trans (div_le_div_of_nonneg_left (by positivity) t_pos h)
  refine ((main m (by omega)).2 q μ q_pos (q_le (by norm_num) cap) μ_ge (by exact_mod_cast μ_le)).mono le_rfl ?_
  have triple : bound 9 80 (2 ^ (m + 1)) q μ ≤ 3 * bound 3 40 (2 ^ (m + 1)) q μ := by
    have : (0 : ℝ) ≤ μ ^ (3 / 2 : ℝ) * √q / 2 ^ (m + 1) := by positivity
    have : (0 : ℝ) ≤ 2 ^ (m + 1) / μ.factorial * (1.01 * q / 2 ^ (m + 1)) ^ μ := by positivity
    simp only [bound, mul_assoc, mul_div_assoc] at *
    linarith
  have last : 2 * q / (2 : ℝ) ^ (m + 1) ≤ ε / 2 := by
    have := q_le (by positivity) extra
    rw [div_div_eq_mul_div] at this
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith [show 3 / √(Real.logb 2 (m + 1)) ≤ ε / 6 from small]

end SumOfPermutations
