import OTThreshold.Threshold.CrepeauKilian
import OTThreshold.Threshold.Ratios
import OTThreshold.Threshold.Reductions

/-! # Choosing the parameters of Amp

With `O(log κ)` XORs the leakage is as small an inverse polynomial as we like, and the correlation is still an inverse
polynomial, so `O(log κ)` levels of distillation are enough. The number of votes grows only with `κ` and with the number of
levels, and the leakage can be made to beat it. -/

noncomputable section
namespace OTThreshold.Amp
open Complexity Source Filter

/-! ## The vote over all depths -/

/-- The number of votes at each depth that brings the error down to `8 ^ -n`. -/
def votes (n depth : ℕ) : ℕ := 70000 * n * (depth + 1)

/-- The majority of the weak OTs of all depths. -/
def voted (n depth : ℕ) (S : Source F2 F2) : Source Sent Received :=
  majority fun i : Fin (depth + 1) × Fin (votes n depth) => weakOT i.1 S

section
variable {S : Source F2 F2} {n depth : ℕ} {η : ℝ}

/-- The votes of the right depth carry the majority, since no other depth is against them. -/
theorem voted_error (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (deep : 1 ≤ 2 ^ depth * S.correlation) (hn : 0 < n) :
    (voted n depth S).error ≤ 1 / 8 ^ n := by
  obtain ⟨L, right⟩ := exists_weakOT_reliable hρ deep
  refine (majority_error _ (t := votes n depth * (1 / 108)) (by positivity) ?_).trans ?_
  · simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    gcongr
    exact right.trans (Finset.single_le_sum (f := fun L : Fin (depth + 1) => reliability (weakOT L S))
      (fun L _ => weakOT_harmless hρ L) (Finset.mem_univ L))
  · rw [Real.exp_neg, ← one_div]
    gcongr
    calc (8 : ℝ) ^ n = (1 + 1) ^ (3 * n) := by rw [pow_mul]; norm_num
      _ ≤ Real.exp 1 ^ (3 * n) := by gcongr; exact Real.add_one_le_exp 1
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, votes]
        push_cast
        rw [le_div_iff₀ (by positivity)]
        linarith [sq_nonneg (n * (depth + 1) : ℝ)]

theorem voted_sender (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (hη : 0 ≤ η)
    (ratio : adv₂ S.forAlice ≤ η ^ 2 * S.correlation) :
    adv (voted n depth S).forSender ≤ (depth + 1) * votes n depth * (8 * η) :=
  (majority_sender _).trans ((Finset.sum_le_sum fun _ _ => weakOT_sender hρ hη ratio _).trans_eq (by simp))

theorem voted_receiver (hρ : S.correlation ∈ Set.Icc 0 (1 / 2)) (hη : 0 ≤ η)
    (ratio : adv₂ S.forBob ≤ η ^ 2 * S.correlation) :
    adv (voted n depth S).forReceiver ≤ (depth + 1) * votes n depth * (8 * η) :=
  (majority_receiver _).trans ((Finset.sum_le_sum fun _ _ => weakOT_receiver hρ hη ratio _).trans_eq (by simp))

end

/-! ## R-Reduce and then S-Reduce -/

section
variable {T : Source Sent Received} {n : ℕ}

theorem cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := mod_cast n.lt_two_pow_self.le

theorem reduced_error (small : T.error ≤ 1 / 8 ^ n) : (reduceS n (reduceR n T)).error ≤ 1 / 2 ^ n :=
  calc _ ≤ n * (n * T.error) := (reduceS_error ..).trans (by gcongr; exact reduceR_error ..)
    _ ≤ n * (n * (1 / (2 * 2 * 2) ^ n)) := by gcongr; exact small.trans_eq (by norm_num)
    _ ≤ 2 ^ n * (2 ^ n * (1 / (2 * 2 * 2) ^ n)) := by gcongr <;> exact cast_le_two_pow n
    _ = 1 / 2 ^ n := by rw [mul_pow, mul_pow]; field_simp

theorem reduced_sender (small : n * adv T.forSender ≤ 1 / 4) : adv (reduceS n (reduceR n T)).forSender ≤ 1 / 2 ^ n :=
  calc _ ≤ adv (reduceR n T).forSender ^ n := reduceS_sender ..
    _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (adv_nonneg _) (by linarith [reduceR_sender n T]) n
    _ = 1 / 2 ^ n := one_div_pow ..

theorem reduced_receiver (hn : 0 < n) (small : n * adv T.forReceiver ≤ 1 / 4) :
    adv (reduceS n (reduceR n T)).forReceiver ≤ 1 / 2 ^ n :=
  have nonneg := adv_nonneg T.forReceiver
  calc _ ≤ n * adv T.forReceiver ^ n := (reduceS_receiver ..).trans (by gcongr; exact reduceR_receiver ..)
    _ ≤ 2 ^ n * (1 / 4) ^ n := by
      gcongr
      exacts [cast_le_two_pow n, (le_mul_of_one_le_left nonneg (mod_cast hn)).trans small]
    _ = 1 / 2 ^ n := by rw [← mul_pow, ← one_div_pow]; norm_num

end

/-! ## All together -/

/-- About `log₂ κ`. -/
def digits (κ : ℕ) : ℕ := κ.log2 + 1

/-- The leakage `θ ^ j` after `j = O(log κ)` XORs beats the number of weak OTs that `d j` levels call for. -/
theorem exists_enough_xors {θ : ℝ} (nonneg : 0 ≤ θ) (lt : θ < 1) (d : ℕ) : ∃ c > 0, ∀ κ : ℕ,
    let j := c * digits κ
    ↑(κ + 1) * ((↑(d * j) + 1) * votes (κ + 1) (d * j) * (8 * θ ^ j)) ≤ 1 / 4 := by
  obtain ⟨c, pos, small⟩ := ((eventually_gt_atTop 0).and <|
    ((tendsto_pow_const_mul_const_pow_of_lt_one 2 nonneg lt).const_mul (2240000 * (2 * (d + 1)) ^ 2 : ℝ)).eventually
      (gt_mem_nhds ((mul_zero _).trans_lt one_pos))).exists
  refine ⟨c, pos, fun κ => ?_⟩
  have hc : (1 : ℝ) ≤ c := mod_cast pos
  have copies : (κ + 1 : ℝ) ≤ 2 ^ digits κ := mod_cast Nat.lt_log2_self
  have levels : (1 + digits κ * (d * c) : ℝ) ≤ ((d + 1) * c) ^ digits κ :=
    (one_add_mul_le_pow (le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ d * c)) _).trans (by gcongr; linarith)
  calc _ = 2240000 * ((κ + 1) * (1 + digits κ * (d * c))) ^ 2 * θ ^ (c * digits κ) / 4 := by rw [votes]; push_cast; ring
    _ ≤ 2240000 ^ digits κ * (2 ^ digits κ * ((d + 1) * c) ^ digits κ) ^ 2 * θ ^ (c * digits κ) / 4 := by
      gcongr
      exact le_self_pow₀ (by norm_num) κ.log2.succ_ne_zero
    _ = (2240000 * (2 * (d + 1)) ^ 2 * (c ^ 2 * θ ^ c)) ^ digits κ / 4 := by simp only [mul_pow, sq, pow_mul]; ring
    _ ≤ 1 / 4 := by gcongr; exact pow_le_one₀ (by positivity) small.le

/-- Amp at the security parameter `κ`. It takes `c log κ` XORs, and tries up to `d` times as many levels. -/
def ampAt (N : LocalNoise) (c d κ : ℕ) : Source F2 F2 → Source Sent Received :=
  amp N (c * digits κ) (d * (c * digits κ)) (votes (κ + 1) (d * (c * digits κ))) (κ + 1)

/-- **Theorem 10.1,** apart from the running time. -/
theorem exists_ampAt {α a b : ℝ} (ha : 0 < a) (hb : 0 < b) (past : √(a * b) < α) :
    ∃ (N : LocalNoise) (c d : ℕ), ∀ (κ : ℕ) (S : Source F2 F2), α ≤ S.correlation →
      (ampAt N c d κ S).error ≤ 1 / 2 ^ κ ∧
      (adv₂ S.forAlice ≤ a → adv (ampAt N c d κ S).forSender ≤ 1 / 2 ^ κ) ∧
      (adv₂ S.forBob ≤ b → adv (ampAt N c d κ S).forReceiver ≤ 1 / 2 ^ κ) := by
  -- Local noise leaves a correlation of at least `β > 2 ^ -d`, and both ratios at most `θ < 1`.
  obtain ⟨N, β, θ, hβ, hθ, lt, balanced⟩ := exists_balancing_noise ha hb past
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hβ one_half_lt_one
  obtain ⟨c, hc, enough⟩ := exists_enough_xors θ.sqrt_nonneg ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow])) d
  refine ⟨N, c, d, fun κ S correlated => ?_⟩
  obtain ⟨⟨low, high⟩, alice, bob⟩ := balanced S correlated
  -- The XOR of `j` samples raises the correlation and both ratios to the power `j`.
  let j := c * digits κ
  let S' := xorSamples j (addNoise N S)
  have power : S'.correlation = (addNoise N S).correlation ^ j := correlation_xorSamples ..
  have hρ : S'.correlation ∈ Set.Icc 0 (1 / 2) := power ▸ ⟨pow_nonneg (by linarith) j,
    (pow_le_of_le_one (by linarith) (by linarith) (Nat.mul_pos hc κ.log2.succ_pos).ne').trans high⟩
  have deep : 1 ≤ 2 ^ (d * j) * S'.correlation := by
    rw [power, pow_mul, ← mul_pow]
    exact one_le_pow₀ ((div_le_iff₀' (by positivity)).1 (by rw [← one_div_pow]; linarith))
  have tiny {x : ℝ} (nonneg : 0 ≤ x) (ratio : x ≤ θ * (addNoise N S).correlation) :
      x ^ j ≤ (√θ ^ j) ^ 2 * S'.correlation := by
    rw [power, pow_right_comm, Real.sq_sqrt hθ, ← mul_pow]
    gcongr
  -- Distillation and the vote give a weak OT, and the two reductions make it strong.
  have spare : (1 : ℝ) / 2 ^ (κ + 1) ≤ 1 / 2 ^ κ := by gcongr <;> simp
  refine ⟨(reduced_error (voted_error hρ deep κ.succ_pos)).trans spare,
    fun knows => (reduced_sender (le_trans ?_ (enough κ))).trans spare,
    fun knows => (reduced_receiver κ.succ_pos (le_trans ?_ (enough κ))).trans spare⟩ <;> gcongr
  · exact voted_sender hρ (by positivity) ((adv₂_xorSamples_forAlice ..).trans_le (tiny (adv₂_nonneg _) (alice knows)))
  · exact voted_receiver hρ (by positivity) ((adv₂_xorSamples_forBob ..).trans_le (tiny (adv₂_nonneg _) (bob knows)))

end OTThreshold.Amp
