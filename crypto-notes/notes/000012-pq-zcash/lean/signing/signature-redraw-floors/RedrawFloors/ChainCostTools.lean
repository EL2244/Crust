import RedrawFloors.ChainCostStatement
import RedrawFloors.ChainInstance
import Mathlib.Analysis.SpecificLimits.Normed
/-! Parameters for the costs in Proposition 23. -/
open Real
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Chain
open Tree (Balanced)

theorem pageShape : PageShape := by
  intro b L h c r k' h1 L1 b1 hr hk hc
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  have a : b ≤ h * ⌈(b : ℝ) / h⌉₊ := by
    have := Nat.le_ceil ((b : ℝ) / h)
    rw [div_le_iff₀ h0, mul_comm] at this; exact_mod_cast this
  have r2 : 2 ≤ r := by rcases e : ⌈(b : ℝ) / h⌉₊ with _ | j <;> simp [e] at a hr <;> omega
  have r2' : (2 : ℝ) ≤ r := by exact_mod_cast r2
  refine ⟨le_trans ?_ (Nat.pow_le_pow_left hc _), ?_⟩
  · rw [← pow_mul, mul_comm 2 k', pow_mul, sq]
    refine Nat.mul_le_mul_right _ ?_
    have := Nat.le_ceil (b / logb 2 r)
    rw [← hk, div_le_iff₀ (logb_pos (by norm_num) (by linarith)), ← logb_pow,
      le_logb_iff_rpow_le (by norm_num) (by positivity), rpow_natCast] at this
    exact_mod_cast this
  · rw [← pow_mul, ← pow_mul, ← pow_add, hr]
    exact Nat.pow_le_pow_right two_pos (by rw [mul_add]; omega)

/-- The bottom key. -/
lemma bottom {n b L h C : ℕ} (h1 : 1 ≤ h) (L1 : 1 ≤ L) (n1 : 1 ≤ n) (b2 : b ≤ 2 * n) (LC : L ≤ C * n + 2)
    (big : (C + 5) * n ≤ 2 ^ b) : ∃ c k' r : ℕ, k' * (c + 1) ≤ 12 * n ∧ keyCost c k' ≤ 40 * (C + 5) ^ 2 * n ^ 3 ∧
    ∀ (w D : ℕ) (K : Type) [Fintype K] (enc : Word b → K → Fin (w + 1)), Anti enc → (∀ x, ∑ g, (enc x g : ℕ) ≤ D) →
      Shape (fun y : Triple b L h c k' => y.1) (fun y => y.2.1) (fun y => y.2.2) enc D r := by
  obtain ⟨r, hr⟩ : ∃ r, r = L + (b / h + 1) := ⟨_, rfl⟩
  have r1 : r ≤ (C + 5) * n := by have := Nat.div_le_self b h; rw [add_mul]; omega
  have r2 : 2 ≤ r := by have := Nat.zero_le (b / h); omega
  obtain ⟨p, hp⟩ : ∃ p, p = Nat.clog 2 r := ⟨_, rfl⟩
  have p1 : 1 ≤ p := hp ▸ Nat.clog_pos (by norm_num) r2
  have p2 : r ≤ 2 ^ p := hp ▸ Nat.le_pow_clog (by norm_num) r
  have p3 : p ≤ b := hp ▸ Nat.clog_le_of_le_pow (r1.trans big)
  have p4 : 2 ^ p ≤ 2 * r := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) r2
    rw [← hp] at this
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.pred_succ] at this; rw [pow_succ]; omega
  have k1 := Nat.mul_div_le b p
  have k2 : b < p * (b / p + 1) := Nat.lt_mul_div_succ b p1
  have k3 := Nat.div_le_self b p
  refine ⟨2 * p, b / p + 1, r, by nlinarith, ?_, fun w D K _ enc hA hD => ⟨bal_equiv (Equiv.refl _),
    bal_equiv (Equiv.prodComm _ _ |>.trans (Equiv.prodAssoc _ _ _)), ?_, hA, hD, L1, ?_, ?_⟩⟩
  · have a : 2 ^ (2 * p) ≤ (2 * ((C + 5) * n)) ^ 2 := by rw [mul_comm, pow_mul]; gcongr; omega
    have b : 1 ≤ (C + 5) ^ 2 * n ^ 3 := Nat.mul_pos (by positivity) (by positivity)
    calc _ ≤ 3 * (3 * n) * (2 * ((C + 5) * n)) ^ 2 + 1 := by unfold keyCost; gcongr; omega
      _ ≤ _ := by nlinarith
  · convert bal_equiv (Y := Triple b L h (2 * p) (b / p + 1))
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)) using 1
    rfl
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc _ ≤ 2 ^ (p * (b / p + 1)) * (2 ^ p) ^ (b / p + 1) := by gcongr
      _ = _ := by simp only [← pow_add, ← pow_mul]; congr 1; ring
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add, ← pow_mul]
    have := Nat.lt_mul_div_succ b h1
    exact Nat.pow_le_pow_right two_pos (by rw [hr, mul_add h L]; omega)

/-- The margin u = ⌈δ n⌉ absorbs every polynomial, and a factor 2 ^ (δ n / 2). -/
lemma margin {δ : ℝ} (d0 : 0 < δ) (P : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∃ u : ℕ, u ≤ 2 * δ * n ∧ 1 ≤ δ * n ∧
    ∀ w : ℕ, 1 ≤ w → logb 2 w ≤ δ * n / 2 → P * n ^ 2 * w ≤ 2 ^ u := by
  have r1 : (1 : ℝ) < 2 ^ (δ / 2) := one_lt_rpow (by norm_num) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_pow_const_div_const_pow_of_one_lt 2 r1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (P + 1) by positivity)))
  refine ⟨N + ⌈1 / δ⌉₊, fun n hn => ?_⟩
  have a : 1 ≤ δ * n := by
    have : 1 / δ ≤ n := Nat.ceil_le.1 (by omega)
    rwa [div_le_iff₀ d0, mul_comm] at this
  refine ⟨⌈δ * n⌉₊, by linarith [Nat.ceil_lt_add_one (show 0 ≤ δ * n by linarith)], a, fun w w1 hw => ?_⟩
  have b := (hN n (by omega)).le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← rpow_natCast (2 ^ (δ / 2)), ← rpow_mul (by norm_num)] at b
  have w0 : (0 : ℝ) < w := by exact_mod_cast w1
  rw [logb_le_iff_le_rpow (by norm_num) w0] at hw
  have : ((P : ℝ) * n ^ 2 * w) ≤ 2 ^ ⌈δ * n⌉₊ := by
    calc _ ≤ (2 : ℝ) ^ (δ / 2 * n) * 2 ^ (δ * n / 2) := by gcongr; nlinarith [sq_nonneg (n : ℝ)]
      _ = 2 ^ (δ * n) := by rw [← rpow_add (by norm_num)]; congr 1; ring
      _ ≤ _ := by rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  exact_mod_cast this

/-- The number of levels. -/
lemma levels_pick {qs h : ℕ} (h1 : 1 ≤ h) (X0 : 0 < logb 2 qs) : ∃ L : ℕ, 1 ≤ L ∧ L ≤ logb 2 qs / h + 2 ∧
    qs ≤ (2 ^ h) ^ (L - 1) := by
  have h0 : (0 : ℝ) < h := by exact_mod_cast h1
  refine ⟨⌈logb 2 qs / h⌉₊ + 1, by omega, ?_, ?_⟩
  · push_cast; linarith [Nat.ceil_lt_add_one (div_pos X0 h0).le]
  · have := Nat.le_ceil (logb 2 qs / h)
    have q0 : (0 : ℝ) < qs := by
      rcases qs with _ | q
      · simp at X0
      · positivity
    rw [div_le_iff₀ h0, logb_le_iff_le_rpow (by norm_num) q0, ← Nat.cast_mul, rpow_natCast] at this
    rw [Nat.add_sub_cancel, ← pow_mul, mul_comm]; exact_mod_cast this

/-- The number of chains for the encoding of (i). -/
lemma chains_pick {n u w : ℕ} (w2 : 2 ≤ w) (n1 : 1 ≤ n) (un : u ≤ n) (big : 5 * n ^ 2 * w ≤ 2 ^ u) :
    ∃ (k : ℕ) (enc : Word (n + u) → Fin k → Fin (w + 1)), k ≤ (n + 2 * u) / logb 2 w + 1 ∧ k ≤ 4 * n ∧ Anti enc ∧
      ∀ x, ∑ g, (enc x g : ℕ) ≤ k * w := by
  have w2' : (2 : ℝ) ≤ w := by exact_mod_cast w2
  have l1 : 1 ≤ logb 2 w := by rw [le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using w2'
  obtain ⟨k, hk⟩ : ∃ k, k = ⌈(n + 2 * u) / logb 2 w⌉₊ := ⟨_, rfl⟩
  have k1 : k ≤ (n + 2 * u) / logb 2 w + 1 := hk ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have k2 : k ≤ 4 * n := by
    have : (k : ℝ) ≤ n + 2 * u + 1 := k1.trans (by gcongr; exact div_le_self (by positivity) l1)
    have : k ≤ n + 2 * u + 1 := by exact_mod_cast this
    omega
  have k3 : 2 ^ (n + 2 * u) ≤ w ^ k := by
    have := Nat.le_ceil ((n + 2 * u) / logb 2 w)
    rw [← hk, div_le_iff₀ (by linarith), ← logb_pow, le_logb_iff_rpow_le (by norm_num) (by positivity),
      show (n + 2 * u : ℝ) = ((n + 2 * u : ℕ) : ℝ) by push_cast; ring, rpow_natCast] at this
    exact_mod_cast this
  obtain ⟨enc, _, hA, -⟩ := constSumExists w (Fin k) (Word (n + u)) (by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc _ ≤ 2 ^ (n + u) * 2 ^ u := Nat.mul_le_mul_left _ (le_trans (by
          have := Nat.mul_le_mul_right w k2
          have := Nat.mul_le_mul_right (n * w) n1
          have := Nat.mul_pos n1 (show 0 < w by omega)
          nlinarith) big)
      _ = 2 ^ (n + 2 * u) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := k3.trans (Nat.pow_le_pow_left (Nat.le_succ _) _))
  exact ⟨k, enc, k1, k2, hA, fun x => by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ w fun g _ => Nat.le_of_lt_succ (enc x g).2⟩
end Chain
end PlainSigFloors
