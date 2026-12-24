import ParityThreshold.Subcube.Candidates
import ParityThreshold.Subcube.FreeBits
import ParityThreshold.Subcube.Optimal

/-!
# The subcube theorem (Section 3)

The most profitable allocation of bits to dials gives an input at which half of the bits take small shares of every margin.
Some `k` of those use up no margin, and can be left free.
-/

namespace ParityThreshold

open Finset Function Real

variable {ι γ : Type} [Fintype ι] [Fintype γ] {k : ℕ}

/-- Theorem 1.2, for any finite sets of bits and of gates. -/
theorem exists_common_subcube (m_pos : 0 < Fintype.card γ) (k_large : logb 2 (32 * Fintype.card γ) ^ 2 ≤ k)
    (n_large : 10 ^ 5 * Fintype.card γ * k ≤ Fintype.card ι) {f : γ → (ι → Bool) → Bool} (hf : ∀ g, IsThreshold (f g)) :
    ∃ a S, #S = k ∧ ∀ g, ∀ x ∈ subcube a S, f g x = f g a := by
  classical
  obtain ⟨P, hn, hm, rfl⟩ : ∃ P : Parameters, Fintype.card ι = P.n ∧ Fintype.card γ = P.m ∧ P.k = k :=
    ⟨⟨_, _, k, m_pos, k_large, n_large⟩, rfl, rfl, rfl⟩
  have k_pos : (0 : ℝ) < P.k := by linarith [P.one_le_k]
  choose G hG using fun g => (hf g).exists_strictGate
  -- The input, and the candidates.
  obtain ⟨a, C, half, small⟩ := exists_candidates P G hn hm
  -- The free bits.
  obtain ⟨S, card, shares⟩ := exists_free_bits (k := P.k) (L := P.L) (fun g => (G g).share a) C
    (hk := (Nat.cast_lt (α := ℝ)).1 (by linarith [P.k_le]))
    (hL := by linarith [P.five_le_L])
    (gates := by rw [hm, Parameters.L, two_rpow_logb] <;> linarith [P.one_le_m])
    (nonneg := fun g => (G g).share_nonneg a)
    (each := fun g => (small g).each)
    (total := fun g => by linarith [(le_div_iff₀ (by linarith)).1 (small g).total])
  -- No gate changes sign on the subcube.
  exact ⟨a, S, card, fun g x hx => by rw [Bool.eq_iff_iff, hG, hG, (G g).same_sign a (shares g) hx]⟩

/-- **Theorem 1.2.** -/
theorem common_subcube : CommonSubcube := fun n m k hm hk hn f hf =>
  exists_common_subcube (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, Fintype.card_fin]) hf

/-- **The form in the abstract.** Take `k = ⌊n / (10⁵ m)⌋`, and use `log (32 m) ≤ 5 log (2 m)`. -/
theorem large_common_subcube : LargeCommonSubcube := by
  refine ⟨1 / (2 * 10 ^ 5), 26 * 10 ^ 5, by norm_num, fun n m hm large f hf => ?_⟩
  have one_le_m : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have one_le_log : 1 ≤ logb 2 (2 * m) := one_le_logb one_lt_two (by linarith)
  have le_square := le_self_pow₀ one_le_log two_ne_zero
  have logs : logb 2 (32 * m) = 4 + logb 2 (2 * m) := by
    rw [show (32 * m : ℝ) = 2 ^ 4 * (2 * m) by ring, logb_mul (by norm_num) (by linarith), logb_two_two_pow, Nat.cast_ofNat]
  obtain ⟨k, below, above⟩ : ∃ k : ℕ, k ≤ (n / m / 10 ^ 5 : ℝ) ∧ (n / m / 10 ^ 5 : ℝ) < k + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by linarith)] at below
  obtain ⟨a, S, rfl, constant⟩ := common_subcube n m k hm (by rw [logs]; linarith)
    (by exact_mod_cast (by linarith : (10 ^ 5 * m * k : ℝ) ≤ n)) f hf
  exact ⟨a, S, by linarith, constant⟩

/-- **Every exponent above one.** Ask for `⌈log² (32 m)⌉` times as many free bits, a factor that is `O(m ^ (r - 1))`. -/
theorem every_exponent_above_one : EveryExponentAboveOne := by
  intro r hr
  obtain ⟨δ, δ_pos, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = 1 + δ * 2 := ⟨(r - 1) / 2, by linarith, by ring⟩
  refine ⟨10 ^ 5 * ((2 * 32 ^ δ / δ) ^ 2 + 1), fun n m k hm large f hf => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | k_pos
  · exact ⟨fun _ => false, ∅, rfl, fun g x hx => congrArg (f g) (funext fun i => hx i (notMem_empty i))⟩
  have one_le_m : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have log_le : logb 2 (32 * m) ≤ 2 * 32 ^ δ / δ * m ^ δ := by
    have := log_le_rpow_div (x := 32 * m) (by positivity) δ_pos
    rw [mul_rpow (by norm_num) m_pos.le] at this
    rw [logb, div_le_iff₀ (log_pos one_lt_two)]
    calc _ ≤ 2 * 32 ^ δ / δ * m ^ δ * (1 / 2 : ℝ) := this.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)
  have factor : (⌈logb 2 (32 * m) ^ 2⌉₊ : ℝ) ≤ ((2 * 32 ^ δ / δ) ^ 2 + 1) * ((m : ℝ) ^ δ) ^ 2 := by
    have square := pow_le_pow_left₀ (logb_nonneg one_lt_two (by linarith)) log_le 2
    rw [mul_pow] at square
    linarith [Nat.ceil_lt_add_one (sq_nonneg (logb 2 (32 * m))), one_le_pow₀ (n := 2) (one_le_rpow one_le_m δ_pos.le)]
  have enough := Nat.le_ceil (logb 2 (32 * m) ^ 2)
  have K_pos : 0 < ⌈logb 2 (32 * m) ^ 2⌉₊ := Nat.ceil_pos.2 (pow_pos (logb_pos one_lt_two (by linarith)) 2)
  generalize ⌈logb 2 (32 * m) ^ 2⌉₊ = K at *
  rw [rpow_add m_pos, rpow_one, rpow_mul m_pos.le, rpow_two] at large
  obtain ⟨a, S, card, constant⟩ := common_subcube n m (K * k) hm
    (enough.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_right K k_pos)))
    (by exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left factor (by positivity : (0 : ℝ) ≤ 10 ^ 5 * m * k)] :
      (10 ^ 5 * m * (K * k) : ℝ) ≤ n)) f hf
  obtain ⟨T, sub, rfl⟩ := exists_subset_card_eq (s := S) (n := k) (card ▸ Nat.le_mul_of_pos_left k K_pos)
  exact ⟨a, T, rfl, fun g x hx => constant g x (subcube_subset self_mem_subcube sub hx)⟩

/-- Theorem 1.2, applied inside a subcube. -/
theorem exists_common_subcube_within (a : ι → Bool) {S : Finset ι} (m_pos : 0 < Fintype.card γ)
    (k_large : logb 2 (32 * Fintype.card γ) ^ 2 ≤ k) (n_large : 10 ^ 5 * Fintype.card γ * k ≤ #S)
    {f : γ → (ι → Bool) → Bool} (hf : ∀ g, IsThreshold (f g)) :
    ∃ b T, #T = k ∧ subcube b T ⊆ subcube a S ∧ ∀ g, ∀ x ∈ subcube b T, f g x = f g b := by
  classical
  obtain ⟨b, T, card, constant⟩ := exists_common_subcube m_pos k_large (by rwa [Fintype.card_coe])
    fun g => (hf g).restrict a S
  have sub : subcube (updateFinset a S b) (T.map (Embedding.subtype _)) ⊆ subcube a S :=
    subcube_subset (updateFinset_mem_subcube b) fun _ => property_of_mem_map_subtype T
  refine ⟨_, _, (card_map _).trans card, sub, fun g x hx => ?_⟩
  have eq : x = updateFinset a S fun i => x i := funext fun i => by
    rw [updateFinset]
    split_ifs with hi
    exacts [rfl, sub hx i hi]
  rw [eq]
  exact constant g _ fun i hi => (hx i fun h => hi ((mem_map' _).1 h)).trans (dite_eq_left i.2)

end ParityThreshold
