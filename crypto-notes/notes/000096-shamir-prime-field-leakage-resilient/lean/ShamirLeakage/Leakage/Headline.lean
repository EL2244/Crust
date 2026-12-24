import ShamirLeakage.Leakage.Local
import ShamirLeakage.Leakage.ManyParties

/-! # The conjecture (Theorem 1.1), which is Theorem 8.2 at a constant ratio and with no corrupted parties -/

namespace ShamirLeakage

open Filter Real Resilience

theorem Scheme.Resilient.advantage_le {F : Type} {n θ m : ℕ} {S : Scheme F n} {ε : ℝ} (h : S.Resilient θ m ε)
    (L : Leakage F n m) (s s' : F) : S.advantage L s s' ≤ ε := by
  simpa only [Law.map_map, advantage] using (statDist_map_le _ _ Prod.snd).trans (h ∅ θ.zero_le (fun _ => L) s s')

/-- **Theorem 1.1(a).** -/
theorem one_bit : OneBit := by
  intro α hα base above
  obtain ⟨a, resilient⟩ := local_leakage
  obtain ⟨d, c, -, hc, ample⟩ := eventually_ample a hα
  obtain ⟨γ, hγ, small⟩ := exists_between (lt_min one_pos (sub_pos.2 above))
  rw [lt_min_iff] at small
  have arc : 0 < 2 / π := div_pos two_pos pi_pos
  have pos : 0 < base := arc.trans above
  -- The exponent in Theorem 8.2 is `t - 1`, and a slightly smaller base makes up for the missing factor.
  obtain ⟨k₀, gain⟩ := exists_pow_lt_of_lt_one pos ((div_lt_one pos).2 (by linarith : 2 / π + γ < base))
  filter_upwards [ample, eventually_le_mul_log hc ((1 : ℕ) / γ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((k₀ + 1 : ℝ) / α)] with n ample log many t ratio le p _ z hz L s s'
  obtain ⟨k, rfl, ample⟩ := ample t 0 (by simpa using ratio)
  have long : k₀ ≤ k := by simpa using ((div_le_iff₀' hα).1 many).trans ratio
  calc _ ≤ (arcFactor 1 + γ) ^ k :=
        ((resilient n _ 0 k d 1 le rfl ample.pos ample.steps le_rfl p z hz).2 γ hγ small.1.le
          (ample.large_of_le log)).advantage_le L s s'
    _ = ((2 / π + γ) / base) ^ k * base ^ k := by simp [← mul_pow, pos.ne', arcFactor]
    _ ≤ base * base ^ k := mul_le_mul_of_nonneg_right
      ((pow_le_pow_of_le_one (by positivity) ((div_le_one pos).2 (by linarith)) long).trans gain.le) (by positivity)
    _ = _ := (pow_succ' _ _).symm

/-- **The conjecture of Benhamouda, Degwekar, Ishai and Rabin.** -/
theorem conjecture : Conjecture := by
  intro α hα
  filter_upwards [one_bit α hα 0.639 ((div_lt_iff₀ pi_pos).2 (by linarith [pi_gt_d2])), eventually_gt_atTop 0]
    with n bound pos t ratio le p _ z hz L s s'
  have : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ratio
  exact (bound t ratio le p z hz L s s').trans_lt
    (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.cast_pos.1 this).ne')

/-- **Theorem 1.1(b).** -/
theorem logarithmically_many_bits : LogarithmicallyManyBits := by
  intro α hα
  obtain ⟨a, resilient⟩ := local_leakage
  obtain ⟨d, c, -, hc, ample⟩ := eventually_ample a hα
  refine ⟨c, hc, ?_⟩
  filter_upwards [ample] with n ample t m ratio le hm bits p _ z hz L s s'
  obtain ⟨k, dealer, ample⟩ := ample t 0 (by simpa using ratio)
  refine (((resilient n t 0 k d m le dealer ample.pos ample.steps hm p z hz).1
    (ample.large_of_le bits)).advantage_le L s s').trans (exp_le_exp.2 ?_)
  have power : (4 : ℝ) ^ m ≤ 48 * 16 ^ (c * logb 2 n) :=
    calc (4 : ℝ) ^ m ≤ 16 ^ (m : ℝ) := by rw [rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ ≤ 16 ^ (c * logb 2 n) := rpow_le_rpow_of_exponent_le (by norm_num) bits
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [neg_div]
  linarith [ample.negligible, div_le_div_of_nonneg_left k.cast_nonneg (by positivity) power]

end ShamirLeakage
