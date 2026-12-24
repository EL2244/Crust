import MerkleKeySize.Statements
import MerkleKeySize.Short.Security
import MerkleKeySize.Sanity
import Shared.LinearAlgebra.Logb

/-! # The choice of parameters: Lemma 6.2 and Theorem 3.6 -/

noncomputable section
namespace MerkleKeySize
open Real

namespace Short
variable {P : Short} {Key : Type} [AddCommGroup Key] [Fintype Key] {ε : ℝ}

/-- The conditions that Lemma 6.2 needs. The paper's parameters meet them, with the least possible `c` and `p`. -/
structure Suits (P : Short) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1 / 8
  cost : P.n ^ 3 ≤ P.D
  segments : P.N / ε ≤ 2 ^ P.c
  modulus : P.c * (P.n * P.D) ^ 2 / ε ≤ P.p

private theorem sizes (P : Short) : (32 : ℝ) ≤ P.root ∧ (1 : ℝ) ≤ P.c ∧ (1 : ℝ) ≤ P.D ∧ (P.n : ℝ) = P.root ^ 2 ∧
    (P.N : ℝ) = P.D * P.root ∧ (P.width : ℝ) = P.root ^ 6 :=
  ⟨by exact_mod_cast Nat.le_mul_of_pos_right 32 (NeZero.pos P.u), Nat.one_le_cast.2 (NeZero.pos P.c),
    Nat.one_le_cast.2 (NeZero.pos P.D), by simp [n], by simp [N], by simp [width, n, ← pow_mul]⟩

theorem Suits.N_le (h : P.Suits ε) : (P.N : ℝ) / 2 ^ P.c ≤ ε := (div_le_comm₀ h.pos (by positivity)).1 h.segments

theorem Suits.width_le (h : P.Suits ε) : P.width ≤ P.N := h.cost.trans (Nat.le_mul_of_pos_right _ (NeZero.pos P.root))

theorem Suits.width_lt (h : P.Suits ε) : P.width < 2 ^ P.c := h.width_le.trans_lt <| by
  exact_mod_cast (div_lt_one (by positivity)).1 (h.N_le.trans_lt (h.small.trans_lt (by norm_num)))

theorem Suits.card_counts_le (h : P.Suits ε) : Fintype.card P.Counts ≤ 2 ^ P.c ^ 2 := by
  simpa [sq, pow_mul] using Nat.pow_le_pow_left ((Nat.le_self_pow three_ne_zero P.n).trans_lt h.width_lt) P.c

/-- **Lemma 6.2.** Every attacker with at most `ε³ n^(3/2) D / c²` queries has advantage at most `8ε`. -/
theorem Suits.withstands (h : P.Suits ε) : (P.scheme Key).Withstands (ε ^ 3 * P.root ^ 3 * P.D / P.c ^ 2) (8 * ε) := by
  intro q D hq bounded
  obtain ⟨root, c1, D1, hn, hN, hw⟩ := sizes P
  have ε0 := h.pos
  have ε1 : ε ≤ 1 := h.small.trans (by norm_num)
  have root1 : (1 : ℝ) ≤ P.root := by linarith
  have c2 : (2 : ℝ) ≤ P.c := by
    have : 2 ^ 1 ≤ P.width := Nat.cast_le (α := ℝ).1 (by push_cast; linarith [le_self_pow₀ (n := 6) root1 (by simp)])
    exact_mod_cast (Nat.pow_lt_pow_iff_right one_lt_two).1 (this.trans_lt h.width_lt)
  have modulus : P.root ^ 3 * P.D ≤ ε * P.p :=
    calc (P.root ^ 3 * P.D : ℝ) = 1 * P.root ^ 3 * P.D ^ 1 := by ring
      _ ≤ P.c * P.root ^ 4 * P.D ^ 2 := by gcongr <;> simp
      _ ≤ _ := by linarith [(div_le_iff₀ ε0).1 (hn ▸ h.modulus)]
  have large : P.n < P.p := Nat.cast_lt (α := ℝ).1 <|
    calc (P.n : ℝ) < P.root ^ 3 := hn ▸ pow_lt_pow_right₀ (by linarith) (by simp)
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) D1).trans (modulus.trans (mul_le_of_le_one_left (by positivity) ε1))
  -- The attacker may open `r` edges and read `m` bits of Alice's row.
  have hr := Nat.floor_le (show 0 ≤ ε ^ 2 * P.root ^ 3 by positivity)
  have hr' := (Nat.lt_floor_add_one (ε ^ 2 * P.root ^ 3)).le
  have hm := Nat.floor_le (show 0 ≤ ε ^ 2 * P.root ^ 2 / P.c ^ 2 by positivity)
  have hm' := (Nat.lt_floor_add_one (ε ^ 2 * P.root ^ 2 / P.c ^ 2)).le
  generalize ⌊ε ^ 2 * P.root ^ 3⌋₊ = r, ⌊ε ^ 2 * P.root ^ 2 / P.c ^ 2⌋₊ = m at *
  have quarter : (m : ℝ) ≤ 1 ^ 2 * P.root ^ 2 / 2 ^ 2 := hm.trans (by gcongr)
  have mn : m < P.n := Nat.cast_lt (α := ℝ).1 (by linarith [one_le_pow₀ (n := 2) root1])
  have opensMany : 2 * q / P.D / (r + 1) ≤ ε :=
    calc _ ≤ 2 * (ε ^ 3 * P.root ^ 3 * P.D / P.c ^ 2) / P.D / (ε ^ 2 * P.root ^ 3) := by gcongr 2 * ?_ / _ / ?_
      _ = 2 * ε / P.c ^ 2 := by field_simp
      _ ≤ 2 * ε / 2 ^ 2 := by gcongr
      _ ≤ ε := by linarith
  have collide : (r : ℝ) ^ 2 / P.width ≤ ε :=
    calc _ ≤ (ε ^ 2 * P.root ^ 3) ^ 2 / P.width := by gcongr
      _ = ε ^ 4 := by rw [hw]; field_simp
      _ ≤ ε := pow_le_of_le_one ε0.le ε1 (by simp)
  have opensAlice : (r : ℝ) / P.N ≤ ε := by
    refine div_le_of_le_mul₀ (by positivity) ε0.le (hr.trans ?_)
    gcongr ?_ * ?_
    · exact pow_le_of_le_one ε0.le ε1 (by simp)
    · exact (pow_le_pow_right₀ root1 (by simp)).trans (hw ▸ Nat.cast_le.2 h.width_le)
  have readsAlice : (q : ℝ) / (m + 1) / P.N ≤ ε :=
    calc _ ≤ ε ^ 3 * P.root ^ 3 * P.D / P.c ^ 2 / (ε ^ 2 * P.root ^ 2 / P.c ^ 2) / P.N := by gcongr ?_ / ?_ / _
      _ = ε := by rw [hN]; field_simp
  have leak : P.leak m ≤ ε := by
    have nats : log (Fintype.card P.Counts) ≤ P.c ^ 2 := (log_natCast_le_log_natCast h.card_counts_le).trans <| by
      simpa using mul_le_of_le_one_right (sq_nonneg (P.c : ℝ)) log_two_lt_one.le
    have rest : (P.root ^ 2 / 2 : ℝ) ≤ (P.n - m : ℕ) := by rw [Nat.cast_sub mn.le]; linarith [sq_nonneg (P.root : ℝ)]
    have := log_natCast_nonneg (Fintype.card P.Counts)
    refine sqrt_le_iff.2 ⟨ε0.le, ?_⟩
    generalize log (Fintype.card P.Counts) = G at *
    calc _ ≤ ε ^ 2 * P.root ^ 2 / P.c ^ 2 / (P.root ^ 2 / 2) * P.c ^ 2 / 2 := by gcongr ?_ / ?_ * ?_ / 2
      _ = ε ^ 2 := by field_simp
  have passes : P.width * exp (-P.c) ≤ ε := by
    refine le_trans ?_ h.N_le
    rw [exp_neg, ← div_eq_mul_inv, ← exp_one_pow]
    gcongr
    exacts [h.width_le, exp_one_gt_two.le]
  have guesses : (q : ℝ) / P.p ≤ ε := by
    have : (q : ℝ) ≤ 1 ^ 3 * P.root ^ 3 * P.D / 1 ^ 2 := hq.trans (by gcongr)
    exact div_le_of_le_mul₀ (by positivity) ε0.le (by linarith)
  refine (advantage_le_risk large bounded r mn).trans ?_
  rw [risk, add_div]
  linarith [h.N_le]

/-- Key generation makes `a` queries, and the scheme withstands `ε³ W √a / (68 c^(7/2))`. This is the first term in the
cost of the attack, up to logarithmic factors. -/
theorem Suits.withstands_sqrt (h : P.Suits ε) : (P.scheme Key).GenQueriesAtMost P.a ∧
    (P.scheme Key).Withstands (ε ^ 3 * P.W * √P.a / (68 * √P.c ^ 7)) (8 * ε) := by
  refine ⟨fun O j => by simp, ?_⟩
  obtain ⟨root, c1, -, hn, -⟩ := sizes P
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ (P.c : ℝ) = r ^ 2 := ⟨√P.c, by positivity, (sq_sqrt (by positivity)).symm⟩
  convert h.withstands using 1
  simp only [W, a]
  push_cast
  rw [hn, hr, ← mul_pow, sqrt_sq (by positivity), sqrt_sq r0.le]
  field_simp

/-- The failure probability is at most `2ε / (nD)`. -/
theorem Suits.failure_le (h : P.Suits ε) : (P.scheme Key).failure ≤ 2 * ε / (P.n * P.D) := by
  obtain ⟨-, c1, D1, -⟩ := sizes P
  have n0 : (0 : ℝ) < P.n := Nat.cast_pos.2 (NeZero.pos _)
  have ε0 := h.pos
  have a1 : (P.a + 1 : ℝ) ≤ 2 * (P.c * P.n) := by exact_mod_cast show P.a + 1 ≤ 2 * P.a by linarith [NeZero.pos P.a]
  calc _ ≤ _ := scheme_failure
    _ ≤ 2 * (P.c * P.n) * P.D / (P.c * (P.n * P.D) ^ 2 / ε) := by gcongr ?_ * _ / ?_; exact h.modulus
    _ = _ := by field_simp

/-- The ciphertext has two residues and a node for each edge, and a key for each last node. -/
theorem Suits.card_ciphertext_le (h : P.Suits ε) {k : ℕ} (hp : P.p ≤ 2 ^ k) (κ : ℕ) :
    Fintype.card (P.Ciphertext (BitString κ)) ≤ 2 ^ ((k + (P.c + k) + κ) * P.W) := by
  have cost := bob_cost h.cost
  calc _ = (P.p * (P.width * P.p)) ^ Fintype.card P.Edge * (2 ^ κ) ^ P.width := by simp
    _ ≤ (2 ^ k * (2 ^ P.c * 2 ^ k)) ^ P.W * (2 ^ κ) ^ P.W :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.mul_le_mul hp (Nat.mul_le_mul h.width_lt.le hp)) _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))) (Nat.pow_le_pow_right (by positivity) (by omega))
    _ = _ := by simp only [← pow_add, ← mul_pow, pow_mul]

/-- With `√n = 2ʰ`, `D = n³` and `c = 8h`, the parties make `W = 68 c 2ᶜ` queries. -/
theorem exists_suits (pos : 0 < ε) (small : ε ≤ 1 / 8) {h : ℕ} (five : 5 ≤ h) (large : 1 / ε ≤ 2 ^ h) :
    ∃ P : Short, P.Suits ε ∧ P.c = 8 * h ∧ P.n * P.D = 2 ^ P.c ∧ P.root ^ 3 * P.D = 2 ^ (9 * h) ∧ P.p ≤ 2 ^ (4 * P.c + 1) := by
  obtain ⟨p, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (4 * (8 * h))) (by positivity)
  have : NeZero (8 * h) := ⟨by omega⟩
  have := Fact.mk prime
  let P : Short := { u := 2 ^ (h - 5), c := 8 * h, D := 2 ^ (6 * h), p }
  have hroot : P.root = 2 ^ h := (pow_add 2 5 _).symm.trans (by rw [Nat.add_sub_cancel' five])
  have hn : P.n = (2 ^ h) ^ 2 := congrArg (· ^ 2) hroot
  refine ⟨P, ⟨pos, small, by rw [hn]; exact le_of_eq (by simp only [P]; ring), ?_, ?_⟩, rfl, by rw [hn]; simp only [P]; ring,
    by rw [hroot]; simp only [P]; ring, upper.trans (pow_succ' ..).ge⟩
  · rw [N, hroot, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left large (by positivity)).trans_eq (by simp only [P]; push_cast; ring)
  · have c : (P.c : ℝ) ≤ 2 ^ P.c := by exact_mod_cast Nat.lt_two_pow_self.le
    have e : 1 / ε ≤ 2 ^ (8 * h) := large.trans (pow_le_pow_right₀ one_le_two (by omega))
    calc _ ≤ (2 : ℝ) ^ P.c * (P.n * P.D) ^ 2 * 2 ^ (8 * h) := by rw [div_eq_mul_one_div]; gcongr ?_ * _ * ?_
      _ = (2 ^ (4 * (8 * h)) : ℕ) := by rw [hn]; simp only [P]; push_cast; ring
      _ ≤ _ := Nat.cast_le.2 lower.le

end Short

theorem short_public_key : ShortPublicKey := by
  intro κ advantage positive
  obtain ⟨ε, ε0, small, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ε ≤ advantage / 8 :=
    ⟨min _ _, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨17 + κ, fun W₀ => ?_⟩
  obtain ⟨h, large⟩ := exists_nat_ge (max (max (5 : ℝ) W₀) (max (1 / ε) (68 ^ 9 / ε ^ 24)))
  simp only [max_le_iff, Nat.cast_le, Nat.ofNat_le_cast] at large
  obtain ⟨P, suits, hc, hnD, hq, hp⟩ := Short.exists_suits ε0 small large.1.1
    (large.2.1.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
  have hW : (P.W : ℝ) = 68 * P.c * 2 ^ P.c := by rw [Short.W, mul_assoc, hnD]; push_cast; rfl
  have c1 : (1 : ℝ) ≤ P.c := Nat.one_le_cast.2 (NeZero.pos P.c)
  have big : (2 : ℝ) ^ P.c ≤ P.W := hW ▸ le_mul_of_one_le_left (by positivity) (by linarith)
  have W0 : (0 : ℝ) < P.W := lt_of_lt_of_le (by positivity) big
  have lg : P.c ≤ logb 2 P.W := (le_logb_iff_pow_le one_lt_two W0).2 big
  have lg1 := c1.trans lg
  have κ0 := κ.cast_nonneg (α := ℝ)
  obtain ⟨E, good⟩ := (P.scheme (BitString κ)).exists_on_bitStrings suits.card_counts_le (suits.card_ciphertext_le hp κ)
  refine ⟨P.W, ?_, _, _, E, good.queries (Short.scheme_queries suits.cost), ?_, ?_, ?_, fun T D few bounded => ?_⟩
  · have : 2 ^ P.c ≤ P.W := by exact_mod_cast big
    have := Nat.lt_two_pow_self (n := P.c)
    omega
  · push_cast
    exact le_trans (by gcongr) (le_mul_of_one_le_left (sq_nonneg (logb 2 P.W)) (by linarith))
  · push_cast
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left lg1 κ0]) W0.le
  · calc E.failure ≤ 2 * ε / (P.n * P.D) := good.failure.trans_le suits.failure_le
      _ = 136 * ε * P.c / P.W := by rw [hW, ← Nat.cast_mul, hnD]; push_cast; field_simp; norm_num
      _ ≤ _ := by gcongr ?_ * ?_ / _; linarith
  · refine (good.withstands suits.withstands T D (few.trans ?_) bounded).trans (by linarith)
    have eighth : 68 ^ 9 ≤ ε ^ 24 * (P.c : ℝ) ^ 7 := (div_le_iff₀' (by positivity)).1
      (large.2.2.trans ((Nat.cast_le.2 (by omega)).trans (le_self_pow₀ c1 (by simp))))
    have power : (P.W : ℝ) ^ (9 / 8 : ℝ) ≤ ε ^ 3 * 2 ^ (9 * h) * P.c ^ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 8) (by simp) (by positivity) ?_
      calc _ = 68 ^ 9 * ((P.c : ℝ) * 2 ^ (8 * h)) ^ 9 := by rw [← rpow_mul_natCast W0.le, hW, ← hc]; norm_num; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right eighth (by positivity)).trans_eq (by ring)
    calc _ ≤ ε ^ 3 * 2 ^ (9 * h) * P.c ^ 2 / P.c ^ 4 := by gcongr ?_ / ?_ ^ 4
      _ = _ := by rw [mul_assoc _ (P.root ^ 3 : ℝ), show (P.root ^ 3 * P.D : ℝ) = 2 ^ (9 * h) by exact_mod_cast hq]; field_simp

/-- For large `W`, the short-key scheme withstands more than `C W lg² W` queries. -/
theorem first_term_is_needed : FirstTermIsNeeded := by
  intro C κ hκ
  obtain ⟨C₀, short⟩ := short_public_key κ (1 / 8) (by norm_num)
  obtain ⟨M, hM, M1⟩ : ∃ M : ℝ, C₀ + 1 ≤ M ∧ 1 ≤ M := ⟨max _ _, le_max_left .., le_max_right ..⟩
  have small := (isLittleO_log_rpow_rpow_atTop (6 : ℕ) (show (0 : ℝ) < 1 / 8 by norm_num)).def
    (show 0 < log 2 ^ 6 / ((C + 8) * M) by positivity)
  obtain ⟨W₀, hW₀⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually small)
  obtain ⟨W, large, b, l, E, queries, hb, -, correct, secure⟩ := short (max W₀ 2)
  have two : (2 : ℝ) ≤ W := by exact_mod_cast (le_max_right ..).trans large
  have W0 : (0 : ℝ) < W := by linarith
  have lg : 1 ≤ logb 2 W := (le_logb_iff_rpow_le one_lt_two W0).2 (by simpa using two)
  have root : (C + 8) * M * logb 2 W ^ 6 ≤ (W : ℝ) ^ (1 / 8 : ℝ) := by
    have := hW₀ W ((le_max_left ..).trans large)
    rw [rpow_natCast, norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)] at this
    rw [logb, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  generalize logb 2 W = L at *
  have C0 := C.cast_nonneg (α := ℝ)
  refine ⟨b, l, W, E, by exact_mod_cast one_le_two.trans two, queries, fun breaks => ?_⟩
  have few : ((C * W * (b + 1) : ℕ) : ℝ) ≤ (W : ℝ) ^ (9 / 8 : ℝ) / L ^ 4 := by
    have key : (b + 1 : ℝ) ≤ M * L ^ 2 := by nlinarith [one_le_pow₀ (n := 2) lg]
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, rpow_add W0, rpow_one, le_div_iff₀ (by positivity)]
    push_cast
    calc (C * W * (b + 1) * L ^ 4 : ℝ) ≤ (C + 8) * W * (M * L ^ 2) * L ^ 4 := by gcongr; linarith
      _ = W * ((C + 8) * M * L ^ 6) := by ring
      _ ≤ _ := by gcongr
  have rare : C₀ * L / W < 1 / 8 := by
    rw [div_lt_div_iff₀ W0 (by norm_num)]
    calc C₀ * L * 8 < 8 * M * L := by nlinarith
      _ ≤ (C + 8) * M * L ^ 6 := by gcongr; exacts [by linarith, le_self_pow₀ lg (by simp)]
      _ ≤ (W : ℝ) ^ (1 : ℝ) := root.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      _ = _ := by simp
  have guess : (1 : ℝ) / Fintype.card (BitString κ) ≤ 1 / 2 ^ 2 := by
    rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hκ)
  rw [KEM.failure] at correct
  linarith [secure.le_of_breakable few breaks]

end MerkleKeySize
