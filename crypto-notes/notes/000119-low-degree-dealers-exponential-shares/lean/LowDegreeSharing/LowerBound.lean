import LowDegreeSharing.LowerBound.Count
import LowDegreeSharing.AlmostAll
import Shared.LinearAlgebra.Numerical

/-!
# The lower bound (Theorem 4.4) and its consequences

A scheme of degree `d` with `B` bits of shares gives a description of about `B ^ (d + 1)` bits (`LowerBound/Count`), and a
typical access structure has none shorter than `W / 2` bits (`AlmostAll`). What is left is to solve for `B`.
-/

namespace LowDegreeSharing

open Filter Finset Real

variable {n d : ℕ} {δ ε : ℝ}

/-- `Γ` has a scheme of degree `d` whose rough copy has at most `W / 8` bits of coefficients for each secret. -/
def IsCheap (d : ℕ) (δ ε : ℝ) (Γ : AccessStructure n) : Prop :=
  ∃ B : ℕ, 8 * (B * chooseAtMost (B + extraBits δ ε) d) ≤ width n ∧
    ∃ P : Scheme n, P.HasDegree d ∧ P.Realizes Γ δ ε ∧ P.size ≤ B

/-- Few access structures are cheap: apply the count to the largest `B` that is allowed. -/
theorem fraction_isCheap_le (hn : 13 ≤ n) (hd : 1 ≤ d) (errors : SmallErrors δ ε) :
    fraction n (IsCheap d δ ε) ≤ 2 ^ (-(width n : ℝ) / 2) := by
  have finite : {B | 8 * (B * chooseAtMost (B + extraBits δ ε) d) ≤ width n}.Finite := by
    refine (Set.finite_le_nat (width n)).subset fun B h => le_trans ?_ (Set.mem_ofPred.1 h)
    have := Nat.le_mul_of_pos_right B (Nat.zero_lt_of_lt (lt_chooseAtMost (B + extraBits δ ε) hd))
    omega
  obtain ⟨B, allowed, largest⟩ := Set.exists_max_image _ id finite ⟨0, by simp⟩
  refine le_trans (Law.pr_mono _ ?_) (fraction_le_of_card_le (by omega) (few_short_schemes n d B δ ε hd errors) ?_)
  · rintro Γ ⟨B', h, P, degree, realizes, short⟩
    exact ⟨P, degree, realizes, short.trans (Nat.cast_le.2 (largest B' h))⟩
  · rw [Set.mem_ofPred_eq, chooseAtMost] at allowed
    linarith [linear_le_width hn]

/-- The number of bits in the coefficients, in a form from which a root can be taken. -/
theorem mul_chooseAtMost_le {m : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) : (m * chooseAtMost m d : ℝ) ≤ (4 * m / d) ^ (d + 1) := by
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  have bernoulli : (d / 4 : ℝ) ≤ (1 + 1 / 3) ^ d := le_trans (by linarith) (one_add_mul_le_pow (by norm_num) d)
  calc (m * chooseAtMost m d : ℝ) ≤ m * (exp 1 * m / d) ^ d := by
        rw [chooseAtMost, Nat.cast_sum]
        gcongr
        exact Nat.sum_choose_le_exp_mul_div_pow hm
    _ = 4 * m / d * (d / 4 * (exp 1 * m / d) ^ d) := by field_simp
    _ ≤ 4 * m / d * ((1 + 1 / 3) ^ d * (3 * m / d) ^ d) := by gcongr; numerical
    _ = _ := by rw [← mul_pow, pow_succ']; congr 2; ring

/-- Solving for the length `m` of the seed. -/
theorem le_seed_of_width_lt {m : ℕ} (hn : 13 ≤ n) (hd : 1 ≤ d) (low : d ≤ n - 2 * logb 2 n - 4)
    (long : width n < 8 * (m * chooseAtMost m d)) : d / 4 * (2 ^ n / (12 * √n)) ^ (1 / (d + 1) : ℝ) ≤ (m : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := mod_cast (by omega : 1 ≤ n)
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  have long : 2 ^ n / (12 * √n) < m * chooseAtMost m d :=
    (exponential_le_width hn).trans_lt ((div_lt_iff₀' (by norm_num)).2 (mod_cast long))
  -- A seed of fewer than `d` bits would have too few monomials.
  have hm : d ≤ m := by
    by_contra! short
    have monomials : (chooseAtMost m d : ℝ) ≤ 2 ^ m := by
      simpa [chooseAtMost, one_add_one_eq_two] using Nat.sum_choose_mul_pow_le_one_add_pow zero_le_one m (range (d + 1))
    have short' : (m : ℝ) < d := mod_cast short
    have log := logb_nonneg one_lt_two hn'
    refine long.not_ge ((le_div_iff₀ (by positivity)).2 ?_)
    calc m * chooseAtMost m d * (12 * √n) ≤ n * 2 ^ m * (2 ^ 4 * n : ℝ) := by
          gcongr
          exacts [by exact_mod_cast (by linarith : (m : ℝ) ≤ n), by norm_num,
            sqrt_le_iff.2 ⟨by positivity, le_self_pow₀ hn' two_ne_zero⟩]
      _ = 2 ^ (logb 2 n + m + ((4 : ℕ) + logb 2 n)) := by
        simp only [rpow_add two_pos, rpow_natCast, two_rpow_logb (one_pos.trans_le hn')]
      _ ≤ 2 ^ n := by
        rw [← rpow_natCast 2 n]
        exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  rw [← le_div_iff₀' (by positivity), one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
    ← Nat.cast_add_one, rpow_natCast, div_div_eq_mul_div, mul_comm (m : ℝ)]
  exact long.le.trans (mul_chooseAtMost_le hd hm)

/-- **Theorem 4.4.** -/
theorem explicit_lower_bound : ExplicitLowerBound := by
  intro n δ ε hn errors
  have rare : (fraction n fun Γ => ∃ d ∈ Icc 1 n, IsCheap d δ ε Γ) ≤ n * 2 ^ (-(width n : ℝ) / 2) :=
    (Law.pr_exists_mem_le_card_mul _ _ fun d hd => fraction_isCheap_le hn (mem_Icc.1 hd).1 errors).trans_eq (by simp)
  refine le_fraction_of_rare rare fun Γ typical d hd low P degree realizes => ?_
  have hdn : d ≤ n := (Nat.cast_le (α := ℝ)).1 (by linarith [logb_two_natCast_nonneg n])
  have long : width n < 8 * (⌈P.size⌉₊ * chooseAtMost (⌈P.size⌉₊ + extraBits δ ε) d) :=
    not_le.1 fun h => typical ⟨d, mem_Icc.2 ⟨hd, hdn⟩, _, h, P, degree, realizes, Nat.le_ceil _⟩
  have seed := le_seed_of_width_lt (m := ⌈P.size⌉₊ + extraBits δ ε) hn hd low (long.trans_le (by gcongr; omega))
  have rounding : ⌈P.size⌉₊ < P.size + 1 := Nat.ceil_lt_add_one (sum_nonneg fun _ _ => logb_two_natCast_nonneg _)
  rw [Nat.cast_add] at seed
  linarith [errors.extraBits_lt]

theorem Scheme.Realizes.mono {P : Scheme n} {Γ : AccessStructure n} {δ' ε' : ℝ} (h : P.Realizes Γ δ ε) (hδ : δ ≤ δ')
    (hε : ε ≤ ε') : P.Realizes Γ δ' ε' where
  reveals A hA := (h.reveals A hA).imp fun _ right s => (sub_le_sub_left hδ 1).trans (right s)
  hides A hA s s' := (h.hides A hA s s').trans hε

theorem hundred_parties : HundredParties := by
  refine le_trans ?_ ((explicit_lower_bound 100 (1 / 4) (1 / 4) (by norm_num) (by norm_num [SmallErrors])).trans
    (Law.pr_mono _ ?_))
  · have wide : (10 ^ 29 : ℝ) ≤ Nat.choose 100 50 := by numerical
    refine sub_le_sub_left ?_ 1
    calc _ ≤ (2 : ℝ) ^ ((7 : ℕ) : ℝ) * 2 ^ (-(Nat.choose 100 50 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by rw [rpow_natCast]; norm_num) (rpow_nonneg zero_le_two _)
      _ ≤ _ := by
        rw [← rpow_add two_pos]
        generalize (Nat.choose 100 50 : ℝ) = W at wide
        exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  · intro Γ bound δ ε hδ hε P degree realizes
    exact lt_of_lt_of_le (by rw [gap]; numerical) (bound 2 one_le_two (by numerical) P degree (realizes.mono hδ hε))

/-- The asymptotic form of Theorem 4.4, for all degrees at once: shares of `2 ^ x` bits need `x ≥ n / (d + 1) - log n`. -/
theorem almostAll_exponent_le (errors : SmallErrors δ ε) :
    AlmostAll fun n Γ => ∀ (d : ℕ) (x : ℝ) (P : Scheme n), 1 ≤ d → 0 ≤ x → P.HasDegree d → P.Realizes Γ δ ε →
      P.size ≤ 2 ^ x → n / (d + 1) - logb 2 n ≤ x := by
  have nonneg := errors.logb_nonneg
  refine (AlmostAll.of_explicit ((eventually_ge_atTop 13).mono fun n hn => explicit_lower_bound n δ ε hn errors)).mono ?_
  generalize logb 2 (1 / gap δ ε) = L at nonneg
  have large : ∀ᶠ n : ℕ in atTop,
      1 ≤ 12 * √n ∧ 2 ≤ logb 2 n ∧ 2 * logb 2 n + 4 ≤ n / 2 ∧ 12 * √n * (4 * (2 * L + 9)) ≤ n := by growth
  filter_upwards [large, eventually_gt_atTop 0] with n ⟨root, log, half, slack⟩ pos Γ bound d x P hd hx degree realizes short
  have hd' : (1 : ℝ) ≤ d := mod_cast hd
  by_cases! low : (n / 2 : ℝ) < d
  · have : (n / (d + 1) : ℝ) ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
    linarith
  have bound := bound d hd (by linarith) P degree realizes
  have one : (1 : ℝ) ≤ 2 ^ x := one_le_rpow one_le_two hx
  set y := (2 ^ n / (12 * √n)) ^ (1 / (d + 1) : ℝ) with hy
  have small : y ≤ 4 * (2 * L + 9) * 2 ^ x := by
    have : 0 ≤ y := by positivity
    linarith [mul_le_mul_of_nonneg_right hd' this, mul_le_mul_of_nonneg_left one nonneg]
  rw [sub_le_iff_le_add', ← rpow_le_rpow_left_iff one_lt_two, rpow_add two_pos, two_rpow_logb (by positivity)]
  calc (2 : ℝ) ^ (n / (d + 1) : ℝ) = (12 * √n) ^ (1 / (d + 1) : ℝ) * y := by
        rw [hy, ← mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity), ← rpow_natCast,
          ← rpow_mul zero_le_two, mul_one_div]
    _ ≤ (12 * √n) ^ (1 : ℝ) * (4 * (2 * L + 9) * 2 ^ x) :=
      mul_le_mul (rpow_le_rpow_of_exponent_le root ((div_le_one (by positivity)).2 (by linarith))) small
        (by positivity) (by positivity)
    _ ≤ n * 2 ^ x := by rw [rpow_one, ← mul_assoc]; gcongr

/-- **The theorem of the introduction.** -/
theorem exponential_shares : ExponentialShares := by
  intro d δ ε hd errors
  refine (almostAll_exponent_le errors).mono ?_
  filter_upwards [show ∀ᶠ n : ℕ in atTop, logb 2 n < n / (d + 1) by growth] with n large Γ bound F _ _ P poly realizes
  have bound (x) (hx) := bound d x P hd hx poly.hasDegree realizes
  have one : 1 < P.size := not_le.1 fun h => by linarith [bound 0 le_rfl (by rwa [rpow_zero])]
  exact (le_logb_iff_rpow_le one_lt_two (by linarith)).1
    (bound _ (logb_nonneg one_lt_two one.le) (le_rpow_logb one_lt_two _))

theorem superpolynomial_shares : SuperpolynomialShares := by
  intro d c δ ε slow errors
  refine (almostAll_exponent_le errors).mono ?_
  have large : ∀ᶠ n : ℕ in atTop, 0 < logb 2 n ∧ 4 * (c + 1) * logb 2 n < n := by growth
  have slow := slow.tendsto_div_nhds_zero.eventually_lt_const (u := (1 / (2 * (c + 1)) : ℝ)) (by positivity)
  filter_upwards [large, eventually_gt_atTop 0, slow] with n ⟨log, large⟩ pos slow Γ bound P degree realizes
  by_contra! short
  have bound := bound (d n + 1) (c * logb 2 n) P (by omega) (by positivity) (degree.mono (by omega)) realizes
    (by rw [two_rpow_mul_logb (by positivity), rpow_natCast]; exact short.le)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), Nat.cast_succ] at bound
  rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)] at slow
  linarith

theorem short_shares_need_high_degree : ShortSharesNeedHighDegree := by
  intro C δ ε errors
  obtain ⟨K, hK, hC⟩ : ∃ K, 0 < K ∧ C ≤ K := ⟨max C 1, by positivity, le_max_left _ _⟩
  refine ⟨(2 * (K + 1))⁻¹, by positivity, (almostAll_exponent_le errors).mono ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, 0 < logb 2 n ∧ 1 ≤ √n ∧ 4 * (K + 1) * logb 2 n ≤ √n := by growth
  filter_upwards [large] with n ⟨log, root, large⟩ Γ bound d P degree realizes short
  have bound := bound (d + 1) (K * √n * logb 2 n) P (by omega) (by positivity) (degree.mono (by omega)) realizes
    (short.trans (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)))
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), Nat.cast_succ] at bound
  have : √n * √n ≤ √n * ((K + 1) * logb 2 n * (d + 2)) := by
    rw [mul_self_sqrt n.cast_nonneg]
    linarith [mul_le_mul_of_nonneg_right root (by positivity : 0 ≤ logb 2 n * (d + 2))]
  rw [div_le_iff₀ log, inv_mul_le_iff₀ (by positivity)]
  linarith [le_of_mul_le_mul_left this (by linarith)]

theorem quasipolynomial_shares_need_high_degree : QuasipolynomialSharesNeedHighDegree := by
  intro C δ ε errors
  obtain ⟨K, hK, hC⟩ : ∃ K, 0 < K ∧ C ≤ K := ⟨max C 1, by positivity, le_max_left _ _⟩
  refine ⟨(2 * (K + 1))⁻¹, by positivity, (almostAll_exponent_le errors).mono ?_⟩
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ logb 2 n ∧ 4 * (K + 1) * logb 2 n ^ 2 ≤ n := by growth
  filter_upwards [large] with n ⟨log, large⟩ Γ bound d P degree realizes short
  have bound := bound (d + 1) (K * logb 2 n ^ 2) P (by omega) (by positivity) (degree.mono (by omega)) realizes
    (short.trans (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)))
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), Nat.cast_succ] at bound
  rw [div_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ log two_ne_zero) (by positivity : (0 : ℝ) ≤ d + 2)]

theorem cheap_sharing_needs_long_secrets : CheapSharingNeedsLongSecrets := by
  intro d c δ ε hd errors
  refine (almostAll_exponent_le errors).mono ?_
  filter_upwards [eventually_gt_atTop 0] with n pos Γ bound P degree realizes cheap
  have one : 1 ≤ logb 2 (Nat.card P.Secret) := by
    rw [le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 Nat.card_pos), rpow_one]
    exact_mod_cast Finite.one_lt_card
  generalize logb 2 (Nat.card P.Secret) = L at one cheap
  have bound := bound d (c * logb 2 n + logb 2 L) P hd
    (add_nonneg (mul_nonneg c.cast_nonneg (logb_two_natCast_nonneg n)) (logb_nonneg one_lt_two one)) degree realizes
    (by rwa [rpow_add two_pos, two_rpow_mul_logb (by positivity), rpow_natCast, two_rpow_logb (by linarith)])
  exact (le_logb_iff_rpow_le one_lt_two (by linarith)).1 (by linarith)

end LowDegreeSharing
