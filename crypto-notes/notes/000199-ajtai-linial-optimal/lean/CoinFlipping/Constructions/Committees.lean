import CoinFlipping.Background.IteratedLog
import CoinFlipping.Constructions.AjtaiLinial
import CoinFlipping.Constructions.LightestBin
import CoinFlipping.Constructions.Risk

/-!
# Committees (Remark 10.6)

Each of `r - 1` rounds shrinks the group to polylogarithmic size, and the last committee applies the function of Ajtai
and Linial. After `j` rounds our committee has about `(log⁽ʲ⁾ n)⁴` members. The errors of the rounds telescope, so their
sum is bounded independently of `r`.
-/

namespace CoinFlipping

open Filter Finset Real

/-- Some `r`-round protocol for `n` players, with short messages, keeps the probability of each value below `p + c α`
when a fraction `α` of the players is corrupted. -/
def Resists (n r : ℕ) (p c : ℝ) : Prop :=
  ∃ P : Protocol n r ℕ Bool, P.MessagesUpTo n ∧ ∀ Q b, P.risk Q b ≤ p + c * (#Q / n)

variable {n k r : ℕ} {p p' c ε : ℝ}

theorem Resists.mono (h : Resists n r p c) (hp : p ≤ p') : Resists n r p' c :=
  h.imp fun _ h => ⟨h.1, fun Q b => by linarith [h.2 Q b]⟩

/-- The last round applies a resilient function. -/
theorem resists_of_resilient {f : (Fin n → Bool) → Bool} {δ : ℝ} (hn : 1 ≤ n)
    (balanced : |(unif _).pr (f · = true) - 1 / 2| ≤ δ) (resilient : ∀ Q, influence (unif _) f Q ≤ c * (#Q / n)) :
    Resists n 1 (1 / 2 + δ) c := by
  obtain ⟨P, short, hP⟩ := Protocol.exists_first_round (B := n) (fun x => Protocol.const n (f x)) (Nat.succ_le_succ hn)
    fun _ _ _ => by simp [Protocol.const]
  refine ⟨P, short, fun Q b => ?_⟩
  have risk := hP Q b (CanForce Q f b) 0 le_rfl fun x hx y hy => by rw [Protocol.risk_const, ite_eq_right fun h => hx ⟨y, hy, h⟩]
  have fair : (unif _).pr (f · = b) ≤ 1 / 2 + δ := by
    have : (unif _).pr (f · = false) = 1 - (unif _).pr (f · = true) := by simp [← Law.pr_not]
    cases b <;> linarith [abs_le.1 balanced]
  linarith [pr_canForce_le (unif _) f Q b, resilient Q]

/-- Each earlier round elects a committee. -/
theorem Resists.elect (h : Resists k r p c) (hk : 0 < k) (hn : k ≤ n) (hc : 0 ≤ c) (hε : 0 < ε) :
    Resists n (r + 1) (p + c * (k / n + ε) + (n + 1) * exp (-(ε ^ 2 * k / 2))) c := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨P, short, hP⟩ := h
  obtain ⟨elect, fair⟩ := exists_election hk hn hε
  obtain ⟨P', short', hP'⟩ := Protocol.exists_first_round (B := n) (fun y => P.onCommittee (elect y))
    (by simpa using Nat.div_le_self n k) fun _ _ _ m hm => (short _ _ m hm).trans hn
  have p0 : 0 ≤ p := by simpa using Protocol.risk_nonneg.trans (hP ∅ true)
  refine ⟨P', short', fun Q b => le_trans ((hP' Q b _ (p + c * (#Q / n + (k / n + ε))) ?_ fun x good y hy => ?_).trans
    (add_le_add le_rfl (fair Q))) (by linarith)⟩
  · generalize #Q = q; positivity
  · exact ((P.risk_onCommittee_le _).trans (hP _ b)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_not_ge fun h => good ⟨y, hy, h⟩) hc))

/-- `Resists` holds for every number of players between `x` and `x⁵`. -/
def ResistsNear (x : ℝ) (r : ℕ) (p c : ℝ) : Prop := ∀ n : ℕ, x ≤ n → n ≤ x ^ 5 → Resists n r p c

private theorem eventually_le_two_rpow (a : ℝ) (k : ℕ) : ∀ᶠ y : ℝ in atTop, a * y ^ k ≤ 2 ^ y :=
  ((isLittleO_pow_exp_pos_mul_atTop k (log_pos one_lt_two)).const_mul_left a).eventuallyLE.mono fun y h =>
    (le_norm_self _).trans (h.trans (by simp [rpow_def_of_pos]))

/-- One more round allows exponentially more players. -/
theorem eventually_resistsNear_succ : ∀ᶠ y : ℝ in atTop, ∀ (r : ℕ) (p c : ℝ), 1 ≤ c →
    ResistsNear y r (p - c * (4 / y)) c → ResistsNear (2 ^ y) (r + 1) (p - c * (4 / 2 ^ y)) c := by
  filter_upwards [eventually_le_two_rpow 1 6, eventually_ge_atTop 14] with y fits large r p c hc h n lower upper
  have y0 : 0 < y := by linarith
  have c0 : 0 ≤ c := by linarith
  have round {z : ℝ} (hz : 2 ≤ z) (j : ℕ) : z ^ j + 1 ≤ z ^ (j + 1) := by
    have one : 1 ≤ z ^ j := one_le_pow₀ (by linarith)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hz (zero_le_one.trans one)]
  -- Elect `k ≈ y⁴` of the `n ≈ 2 ^ y` players, with `ε = 1 / y`.
  obtain ⟨k, k_lower, k_upper⟩ : ∃ k : ℕ, y ^ 4 ≤ k ∧ k ≤ y ^ 5 :=
    ⟨⌈y ^ 4⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (round (by linarith) 4)⟩
  have yk : y ≤ k := (le_self_pow₀ (by linarith) (by omega)).trans k_lower
  have kn : (k : ℝ) ≤ n := by linarith [pow_le_pow_right₀ (by linarith : 1 ≤ y) (by omega : 5 ≤ 6)]
  refine ((h k yk k_upper).elect (ε := 1 / y) (Nat.cast_pos.1 (y0.trans_le yk)) (Nat.cast_le.1 kn) c0
    (by positivity)).mono ?_
  -- Each of the errors is at most `1 / y`.
  have small : y ^ 5 / 2 ^ y ≤ 1 / y := (div_le_div_iff₀ (by positivity) y0).2 (by linarith)
  have share : (k / n : ℝ) ≤ 1 / y := le_trans (by gcongr) small
  have last : 4 / 2 ^ y ≤ 1 / y := le_trans (by gcongr; linarith) small
  have unlikely : (n + 1) * exp (-((1 / y) ^ 2 * k / 2)) ≤ 1 / y := by
    have ey := add_one_le_exp y
    have two : 2 ^ y ≤ exp y := by rw [← exp_one_rpow]; gcongr; linarith [add_one_le_exp 1]
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) y0, one_mul]
    calc (n + 1) * y ≤ (exp y ^ 5 + 1) * exp y := by grw [upper, two]; gcongr; linarith
      _ ≤ exp y ^ 6 * exp y := mul_le_mul_of_nonneg_right (round (by linarith) 5) (exp_pos y).le
      _ = exp (14 * y / 2) := by rw [← pow_succ, ← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ exp (y * y / 2) := by gcongr
      _ = exp ((1 / y) ^ 2 * y ^ 4 / 2) := by congr 1; field_simp
      _ ≤ _ := by gcongr
  linear_combination unlikely + mul_le_mul_of_nonneg_left share c0 + mul_le_mul_of_nonneg_left last c0 +
    mul_le_mul_of_nonneg_right hc (one_div_pos.2 y0).le

/-- The function of Ajtai and Linial, for a committee of about `2 ^ ℓ` players. -/
theorem exists_resistsNear_one :
    ∃ C ≥ (1 : ℝ), ∀ δ > 0, ∀ᶠ ℓ : ℝ in atTop, ResistsNear (2 ^ ℓ) 1 (1 / 2 + δ) (C * ℓ ^ 2) := by
  obtain ⟨C, hC⟩ := ajtaiLinial
  refine ⟨25 * max C 1, by linarith [le_max_right C 1], fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hC δ hδ)
  filter_upwards [eventually_le_two_rpow (N + 1 : ℕ) 0] with ℓ large n lower upper
  have hn : N + 1 ≤ n := Nat.cast_le.1 (by linarith : ((N + 1 : ℕ) : ℝ) ≤ n)
  obtain ⟨f, balanced, resilient⟩ := hN n (by omega)
  have log0 : 0 ≤ logb 2 n := logb_nonneg one_lt_two (Nat.one_le_cast.2 (by omega))
  have log : logb 2 n ≤ 5 * ℓ := (logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 (by omega)) upper).trans_eq (by
    rw [logb_pow, logb_rpow two_pos (by norm_num)]; norm_num)
  refine resists_of_resilient (by omega) balanced fun Q => (resilient Q).trans ?_
  generalize #Q = q
  calc _ ≤ max C 1 * q * (5 * ℓ) ^ 2 / n := by gcongr; exact le_max_left _ _
    _ = _ := by ring

/-- **Remark 10.6.** -/
theorem committees : Committees := by
  obtain ⟨C, C1, last⟩ := exists_resistsNear_one
  refine ⟨C, fun δ hδ => ?_⟩
  have errors : ∀ᶠ ℓ : ℝ in atTop, 1 ≤ ℓ ∧ C * ℓ ^ 2 * (4 / 2 ^ ℓ) ≤ δ / 2 := by
    filter_upwards [eventually_ge_atTop 1, eventually_le_two_rpow (8 * C / δ) 2] with ℓ one large
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at large
    exact ⟨one, by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 (errors.and ((last (δ / 2) (half_pos hδ)).and eventually_resistsNear_succ))
  refine ⟨L, fun n r hr large => ?_⟩
  have large (j : ℕ) (hj : j ≤ r) := hL _ (large.trans (iterLog_anti n hj))
  have undo (j : ℕ) (hj : j < r) : iterLog j n = 2 ^ iterLog (j + 1) n := by
    rw [iterLog_succ_of_pos (one_pos.trans_le (large _ hj).1.1), two_rpow_logb (one_pos.trans_le (large j hj.le).1.1)]
  obtain ⟨⟨ℓ1, errors⟩, last, -⟩ := large r le_rfl
  have c1 : 1 ≤ C * iterLog r n ^ 2 := one_le_mul_of_one_le_of_one_le C1 (one_le_pow₀ ℓ1)
  -- After `j` elections, `k` rounds are left.
  have main (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (h : j + k = r) :
      ResistsNear (iterLog j n) k (1 / 2 + δ - C * iterLog r n ^ 2 * (4 / iterLog j n)) (C * iterLog r n ^ 2) := by
    induction k, hk using Nat.le_induction generalizing j with
    | base =>
      rw [undo j (by omega), h]
      exact fun m lower upper => (last m lower upper).mono (by linarith)
    | succ k _ ih =>
      rw [undo j (by omega)]
      exact (large (j + 1) (by omega)).2.2 _ _ _ c1 (ih _ (by omega))
  obtain ⟨P, short, hP⟩ := (main r hr 0 (zero_add r) n le_rfl (le_self_pow₀ (large 0 r.zero_le).1.1 (by omega))).mono
    (sub_le_self _ (mul_nonneg (by linarith) (div_nonneg zero_le_four (iterLog_nonneg 0 n))))
  exact ⟨P, short, fun Q σ b => ((Protocol.prob_le_risk σ).trans (hP Q b)).trans_eq (by ring)⟩

end CoinFlipping
