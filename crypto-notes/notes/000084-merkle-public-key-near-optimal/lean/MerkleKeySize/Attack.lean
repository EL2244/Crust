import MerkleKeySize.Statements
import MerkleKeySize.Attack.LongKeys
import MerkleKeySize.Background.Encoding
import Shared.LinearAlgebra.Logb

/-! # Theorem 3.3 and its corollaries

The work is done in `attack_on_average`. What is left is to choose `s` and `t`. -/

namespace MerkleKeySize
open Real KEM

theorem the_attack : TheAttack := by
  intro b κ W a CT E hW ha s t hs ht G
  have : NeZero t := ⟨by omega⟩
  obtain ⟨j, best⟩ := (unif (Fin t)).exists_ex_le fun j => E.start.ex (·.value ((s + 2 * j + 1) * W))
  exact (E.breakable_start ((s + 2 * j + 1) * W)).mono (Nat.mul_le_mul_right W (by omega))
    ((attack_on_average hW ha hs t (log_card_bitString b)).trans best)

theorem KEM.QueriesAtMost.gen {PK CT Key : Type} {E : KEM PK CT Key} {W : ℕ} (h : E.QueriesAtMost W) :
    E.GenQueriesAtMost W := fun O r =>
  le_trans (by simp [aliceQueries]) (h.alice O r ((E.enc (E.publicKey (r, O)) (Classical.arbitrary _)).run O).1)

/-- `O(√(ab))` runs of Bob and `O(b)` rehearsals are enough. -/
theorem cost_of_the_attack : CostOfTheAttack := by
  intro ε hε
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 < k ∧ ε = 2 / k + 1 / k := ⟨3 / ε, by positivity, by field_simp; norm_num⟩
  refine ⟨k + 2 * k ^ 2 + 3, fun b κ W a CT E hW ha hb => ?_⟩
  have b1 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 hb
  have root := sqrt_nonneg ((a : ℝ) * b)
  have G : b * log 2 ≤ 2 * b := by nlinarith [log_two_lt_one]
  have hs := (Nat.lt_floor_add_one (k * √(a * b))).le
  have ht := Nat.le_ceil (k ^ 2 * b)
  have hs' := Nat.floor_le (show 0 ≤ k * √(a * b) by positivity)
  have ht' := Nat.ceil_lt_add_one (show 0 ≤ k ^ 2 * b by positivity)
  have attack := the_attack b κ W a CT E hW ha (⌊k * √(a * b)⌋₊ + 1) ⌈k ^ 2 * b⌉₊ (Nat.le_add_left ..)
    (Nat.ceil_pos.2 (by positivity))
  generalize ⌊k * √(a * b)⌋₊ = s, ⌈k ^ 2 * b⌉₊ = t at *
  refine ⟨(s + 1 + 2 * t) * W, ?_, attack.mono (Nat.mul_le_mul_right W (Nat.sub_le _ _)) ?_⟩
  · push_cast
    rw [← mul_add, mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sq_nonneg k) root, mul_nonneg hk.le (zero_le_one.trans b1)]) W.cast_nonneg
  · have lies : 2 * √(2 * (b * log 2) * a) / (exp 1 * (s + 1 : ℕ)) ≤ 2 / k := by
      have : √(2 * (b * log 2) * a) ≤ 2 * √(a * b) :=
        calc _ ≤ √(2 * (2 * b) * a) := by gcongr
          _ = _ := by rw [show (2 * (2 * b) * a : ℝ) = 2 ^ 2 * (a * b) by ring, sqrt_mul (by positivity), sqrt_sq zero_le_two]
      push_cast
      rw [div_le_div_iff₀ (by positivity) hk]
      nlinarith [mul_le_mul_of_nonneg_right this hk.le,
        mul_le_mul_of_nonneg_right exp_one_gt_two.le (show (0 : ℝ) ≤ s + 1 by positivity)]
    have noticed : √(b * log 2 / (2 * t)) ≤ 1 / k :=
      calc _ ≤ √(2 * b / (2 * (k ^ 2 * b))) := by gcongr √(?_ / (2 * ?_))
        _ = 1 / k := by rw [show (2 * b / (2 * (k ^ 2 * b)) : ℝ) = (1 / k) ^ 2 by field_simp, sqrt_sq (by positivity)]
    linarith

/-- For `b ≤ W`, the runs of Bob dominate. -/
theorem eve_decrypts : EveDecrypts := by
  intro ε hε
  obtain ⟨C, attack⟩ := cost_of_the_attack ε hε
  refine ⟨2 * |C|, fun b κ W CT E hW hb hbW => ?_⟩
  obtain ⟨T, cost, breaks⟩ := attack b κ W W CT E hW hW.gen hb
  have root : (b : ℝ) ≤ √(b * W) := le_sqrt_of_sq_le (by rw [sq]; gcongr)
  refine ⟨T, cost.trans ?_, breaks⟩
  rw [mul_comm (W : ℝ) b, mul_comm (b : ℝ) W, mul_comm (W : ℝ) b]
  calc _ ≤ |C| * (W * √(b * W) + W * √(b * W)) := by
        rw [mul_comm (b : ℝ) W] at root ⊢
        gcongr
        exact le_abs_self C
    _ = _ := by ring

theorem quadratic_security_needs_linear_key : QuadraticSecurityNeedsLinearKey := by
  intro c ε hc hε
  obtain ⟨C, attack⟩ := eve_decrypts ε hε
  obtain ⟨r, hr, cheap⟩ : ∃ r : ℝ, 0 < r ∧ (|C| + 1) * r = c := ⟨c / (|C| + 1), by positivity, by field_simp⟩
  refine ⟨min (r ^ 2) 1, by positivity, ⌈2 / c⌉₊, fun b κ W CT E large hW secure => not_lt.1 fun short => secure ?_⟩
  rw [min_mul_of_nonneg _ _ W.cast_nonneg, lt_min_iff, one_mul] at short
  rcases b.eq_zero_or_pos with rfl | pos
  · refine (the_attack 0 κ W W CT E hW hW.gen 1 1 le_rfl le_rfl).mono (Nat.le_floor ?_) (by simpa using hε.le)
    push_cast
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 (Nat.ceil_le.1 large)) (W.cast_nonneg (α := ℝ))]
  · obtain ⟨T, hT, breaks⟩ := attack b κ W CT E hW pos (Nat.cast_le.1 short.2.le)
    have root : √(b * W) ≤ r * W :=
      sqrt_le_iff.2 ⟨by positivity, by linarith [mul_le_mul_of_nonneg_right short.1.le (W.cast_nonneg (α := ℝ))]⟩
    refine breaks.mono (Nat.le_floor (hT.trans ?_)) le_rfl
    calc C * W * √(b * W) ≤ (|C| + 1) * W * (r * W) := by gcongr; linarith [le_abs_self C]
      _ = c * W ^ 2 := by rw [← cheap]; ring

theorem security_needs_key_length : SecurityNeedsKeyLength := by
  intro ε hε
  obtain ⟨C, attack⟩ := eve_decrypts ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  refine ⟨max (C ^ 2) ((2 * k) ^ 2), fun b κ W T CT E hb pos hW secure => ?_⟩
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  have k0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have cheaper {T' : ℕ} (breaks : E.Breakable T' (E.agreement - ε)) : (T : ℝ) ≤ T' :=
    Nat.cast_le.2 (le_of_not_ge fun le => secure (breaks.mono le le_rfl))
  rcases le_total b W with short | long
  · obtain ⟨T', cost, breaks⟩ := attack b κ W CT E hW hb short
    calc (T : ℝ) ^ 2 / W ^ 3 ≤ (C * W * √(b * W)) ^ 2 / W ^ 3 := by gcongr; exact (cheaper breaks).trans cost
      _ = C ^ 2 * b := by rw [mul_pow, sq_sqrt (by positivity)]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) b.cast_nonneg
  · have : NeZero (k * W) := ⟨(Nat.mul_pos (Nat.cast_pos.1 k0) pos).ne'⟩
    have loss : 2 * (W / (k * W : ℕ) : ℝ) = 2 / k := by push_cast; field_simp
    have breaks := (attack_on_long_keys hW hW.gen (k * W)).mono le_rfl (p' := E.agreement - ε)
      (by linarith [(div_lt_comm₀ hε k0).1 hk])
    calc (T ^ 2 / W ^ 3 : ℝ) ≤ (2 * (k * W) * W) ^ 2 / W ^ 3 := by gcongr ?_ ^ 2 / _; exact_mod_cast cheaper breaks
      _ = (2 * k) ^ 2 * W := by field_simp
      _ ≤ _ := by gcongr ?_ * ?_; exacts [le_max_right .., Nat.cast_le.2 long]

theorem inv_card_bitString_le {κ : ℕ} (h : 7 ≤ κ) : (1 : ℝ) / Fintype.card (BitString κ) ≤ 1 / 2 ^ 7 := by
  rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- On average the attacker makes `(s + t) W` queries, so a secure scheme obeys this inequality. -/
theorem KEM.HasSecurity.agreement_le {b κ W s t : ℕ} {bits : ℝ} {CT : Type} {E : KEM (BitString b) CT (BitString κ)}
    (secure : E.HasSecurity bits) (hW : E.QueriesAtMost W) (pos : 0 < W) (hs : 0 < s) (ht : 0 < t) :
    E.agreement - 2 * √(2 * (b * log 2) * W) / (exp 1 * s) - √(b * log 2 / (2 * t)) ≤
      (s + t) * W / 2 ^ bits + 1 / Fintype.card (BitString κ) := by
  have : NeZero t := ⟨ht.ne'⟩
  refine (attack_on_average hW hW.gen hs t (log_card_bitString b)).trans
    ((Law.ex_mono _ fun j => secure.ex_start_value_le (Nat.mul_pos (Nat.succ_pos _) pos)).trans_eq ?_)
  push_cast
  simp only [Law.ex_add, Law.ex_div_const, Law.ex_mul_const, Law.ex_const_mul, Law.ex_const, ex_unif_fin_val]
  ring

theorem public_key_is_long : PublicKeyIsLong := by
  intro b κ W bits CT E cheap hW secure correct hκ
  rcases W.eq_zero_or_pos with rfl | pos
  · simp
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, 2 ^ bits = ρ * W := ⟨2 ^ bits / W, by field_simp⟩
  have large : 128 ≤ ρ := by
    rw [rpow_sub two_pos, hρ, show (2 : ℝ) ^ (7 : ℝ) = 128 by norm_num] at cheap
    exact le_of_mul_le_mul_right (by linarith) W0
  have ρ0 : 0 < ρ := by linarith
  rw [two_mul, rpow_add two_pos, hρ, show ρ * W * (ρ * W) / W ^ 3 = ρ ^ 2 / W by field_simp, mul_div_cancel_right₀ _ W0.ne']
  by_contra! short
  have G : b * log 2 ≤ 0.01 * min (ρ ^ 2 / W) ρ := by
    linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (b.cast_nonneg (α := ℝ)), b.cast_nonneg (α := ℝ)]
  have hs := Nat.le_ceil (0.32 * ρ)
  have ht := Nat.le_ceil (0.11 * ρ)
  have hs' := Nat.ceil_lt_add_one (show 0 ≤ 0.32 * ρ by linarith)
  have ht' := Nat.ceil_lt_add_one (show 0 ≤ 0.11 * ρ by linarith)
  have attack := secure.agreement_le hW pos (Nat.ceil_pos.2 (show 0 < 0.32 * ρ by linarith))
    (Nat.ceil_pos.2 (show 0 < 0.11 * ρ by linarith))
  generalize ⌈0.32 * ρ⌉₊ = s, ⌈0.11 * ρ⌉₊ = t at *
  have queries : (s + t) * W / (2 : ℝ) ^ bits ≤ 0.4457 := by
    rw [hρ, mul_div_mul_right _ _ W0.ne', div_le_iff₀ ρ0]
    linarith
  have lies : 2 * √(2 * (b * log 2) * W) / (exp 1 * s) ≤ 0.3253 := by
    have : 100 * (b * log 2) * W ≤ ρ ^ 2 := (le_div_iff₀ W0).1 (by linarith [min_le_left (ρ ^ 2 / W) ρ])
    have root : √(2 * (b * log 2) * W) ≤ 0.14143 * ρ := sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg ρ]⟩
    have := mul_le_mul_of_nonneg_right exp_one_gt_d9.le (s.cast_nonneg (α := ℝ))
    rw [div_le_iff₀ (by linarith)]
    linarith
  have noticed : √(b * log 2 / (2 * t)) ≤ 0.2133 :=
    sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (by linarith)).2 (by linarith [min_le_right (ρ ^ 2 / W) ρ])⟩
  rw [KEM.failure] at correct
  linarith [inv_card_bitString_le hκ]

/-- With fewer than `4W` rehearsals, Eve comes within `1 / 2` of Alice. -/
theorem security_is_at_most_quadratic : SecurityIsAtMostQuadratic := by
  intro b κ W bits CT E pos hW secure correct hκ
  have level : (0 : ℝ) < 2 ^ bits := by positivity
  have key := inv_card_bitString_le hκ
  rw [KEM.failure] at correct
  have W0 : (0 : ℝ) < W := Nat.cast_pos.2 pos
  have : NeZero (4 * W) := ⟨by omega⟩
  obtain ⟨Eve, bounded, wins⟩ := attack_on_long_keys hW hW.gen (4 * W)
  have bound := wins.trans (secure _ Eve (Nat.mul_pos (by omega) pos) bounded)
  rw [show 2 * (W / (4 * W : ℕ) : ℝ) = 1 / 2 by push_cast; field_simp; norm_num] at bound
  have := (le_div_iff₀ level).1 (show 8 / 17 ≤ ((2 * (4 * W) * W : ℕ) : ℝ) / 2 ^ bits by linarith)
  push_cast at this
  linarith

end MerkleKeySize
