import PlantedClique.Protocol.Estimates
import PlantedClique.Protocol.Run
import PlantedClique.Parameters.Large

/-!
# The arithmetic of Section 11

These comparisons between the parameters are collected here, so that they do not interrupt the proofs that use them.
-/

noncomputable section

namespace PlantedClique.Params

open Finset

/-- For patterns of a fixed size, `m` is a fixed power of `n`. So a proof may use `p` to choose its constants before it
is given the parameters. -/
theorem exists_p (v : ℕ) : ∃ p, ∀ L : Params, L.v = v → p = L.p :=
  ⟨100 * (v + 1) ^ 2, fun L nodes => by rw [p, nodes]⟩

variable (L : Params) {t e : ℕ}

/-! ## The sizes of circuits -/

/-- One more factor `m` pays for a few more gates on every wire. -/
theorem size_le (C : ℕ) : 100 * (L.m ^ C + 1) ≤ L.m ^ (C + 1) := by
  have large := Nat.mul_le_mul_left (L.m ^ C) (L.le_ℓ.trans L.ℓ_le_m)
  have pos := Nat.pow_pos (n := C) L.m_pos
  rw [pow_succ]
  omega

/-- The size of one circuit that reads the outputs of another. -/
theorem composed_size_le (C c : ℕ) : (2 * L.m ^ C + 1) * (L.m ^ c + 1) ≤ L.m ^ (C + c + 2) := by
  have outer := L.size_le C
  have inner := L.size_le c
  calc _ ≤ L.m ^ (C + 1) * L.m ^ (c + 1) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

/-- An error that is the reciprocal of a large size is small. -/
theorem one_div_size_le {C : ℕ} (large : e ≤ C) : 1 / ((L.m ^ C : ℕ) : ℝ) ≤ 1 / (L.m : ℝ) ^ e := by
  have := L.one_le_m
  rw [Nat.cast_pow]
  gcongr

/-! ## Facts for the tactic `crude` -/

theorem abs_card_edges_le (H : Pattern L.v) : |(Fintype.card H.edges : ℝ)| ≤ L.p := by
  have := L.card_edges_le H
  rw [Nat.abs_cast, Fintype.card_coe, Nat.cast_le]
  omega

theorem abs_sqrt_le_m {N : ℕ} (le : N ≤ L.m ^ 2) : |√N| ≤ L.m :=
  (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_iff.2 ⟨L.m.cast_nonneg, by exact_mod_cast le⟩)

/-- The clipping error of Lemma 13.7. -/
theorem abs_exp_le_tiny : |Real.exp (-((L.ν : ℝ) ^ 2 / 100))| ≤ L.tiny := by
  rw [Real.abs_exp, tiny]
  gcongr
  exact L.ℓ_le_ν

/-! ## The hidden sets -/

theorem ν_le_s₀ : L.ν ≤ L.s₀ := (Nat.pow_le_pow_iff_left two_ne_zero).1 <|
  Nat.le_of_mul_le_mul_right (L.s₀_sq_mul ▸ L.ν_pow_le (e := 3) (by nlinarith only [L.le_p])) L.ν_pos

theorem s₀_dvd_n : L.s₀ ∣ L.n := Dvd.intro (L.s₀ * L.ν) (by rw [← L.s₀_sq_mul]; ring)

/-- The hidden sets are small enough for Lemma 10.4. -/
theorem s₀_le : (L.s₀ : ℝ) ≤ √L.n / Real.logb 2 L.n ^ 2 := by
  have log : Real.logb 2 L.n = L.ℓ := by simp [n, Real.logb_two_two_pow]
  rw [log, le_div_iff₀ (by positivity), ← L.s₀_sq_mul, ν]
  exact Real.le_sqrt_of_sq_le (le_of_eq (by push_cast; ring))

/-- But the size of a product of hidden sets is nearly the square root of the number of all tuples. -/
theorem sqrt_n_pow_le (j : ℕ) : √((L.n : ℝ) ^ j) ≤ (L.s₀ * L.ν) ^ j := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [pow_right_comm, mul_pow, ← L.s₀_sq_mul]
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _)) _

/-- So the length of its indicator is nearly the fourth root of that number. -/
theorem sqrt_dim_le (t : ℕ) : √(L.n ^ t : ℕ) ≤ √(L.s₀ ^ t : ℕ) * (√(√L.n) * L.ν ^ 2) ^ t := by
  have split : (L.n : ℝ) = L.s₀ * (L.s₀ * L.ν) := by rw [← L.s₀_sq_mul]; push_cast; ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, pow_right_comm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _),
    Nat.cast_pow, Nat.cast_pow, ← mul_pow, ← pow_mul]
  refine pow_le_pow_left₀ (by positivity) (split.trans_le ?_) t
  gcongr
  exacts [Real.le_sqrt_of_sq_le (by nlinarith only [split, L.one_le_ν]), le_self_pow₀ L.one_le_ν (by norm_num)]

/-- A reduction can afford to guess the length of a noisy copy. -/
theorem lengths_lt (ht : t ≤ L.R + 1) : Fintype.card (L.Dim t) * L.K' ^ 2 < L.n ^ (L.p * 4003) := by
  have larger {a b : ℕ} (lt : a < b) : L.m ^ a < L.m ^ b := Nat.pow_lt_pow_right (L.two_le_n.trans L.n_le_m) lt
  grw [pow_mul, ← m, Fintype.card_fin, L.n_pow_le ht]
  rw [K', ← pow_mul, ← pow_add]
  exact larger (by norm_num)

/-- The number of hidden sets for a party's first vector. -/
theorem secret_sets_lt (ht : t ≤ L.R + 1) : (t + 1) * (5000 * L.p) < 10 ^ 5 * L.p ^ 2 := by
  nlinarith only [ht, L.R_add_one, L.le_p]

/-- The number of hidden sets for such a vector on each edge, and for a signal. -/
theorem spike_sets_le (H : Pattern L.v) :
    Fintype.card H.edges * (10 ^ 5 * L.p ^ 2 + 1) + (L.v + 1) * (L.p + 1) ≤ 10 ^ 6 * L.p ^ 3 := by
  have edges : Fintype.card H.edges ≤ L.p := Nat.cast_le.1 (le_of_abs_le (L.abs_card_edges_le H))
  have nodes : L.v + 1 ≤ L.p := L.v_lt_p
  calc _ ≤ L.p * (10 ^ 5 * L.p ^ 2 + 1) + L.p * (L.p + 1) := by gcongr
    _ ≤ _ := by nlinarith only [L.le_p, Nat.mul_le_mul_left (L.p ^ 2) L.le_p]

/-! ## The norms of secret vectors and spikes -/

theorem ℓ_le_fourth_root : (L.ℓ : ℝ) ≤ √(√L.n) := Real.le_sqrt_of_sq_le <| Real.le_sqrt_of_sq_le <| by
  rw [← pow_mul, ← L.ν_eq]
  exact_mod_cast L.ν_le_n

theorem one_le_fourth_root : 1 ≤ √(√L.n) := (Nat.one_le_cast.2 L.ℓ_pos).trans L.ℓ_le_fourth_root

/-- A step back through the rounds raises `t` by 2, multiplies the norm by √n, and adds twice the norm of noise. This
preserves the bound (t + 2) n ^ ((t + 2) / 4) in dimension `n ^ t`. -/
theorem old_norm_le (t : ℕ) :
    √L.n * ((t + 2) * √(√L.n) ^ (t + 2)) + 2 * √(√L.n) ^ (t + 2) ≤ ((t + 2 : ℕ) + 2) * √(√L.n) ^ (t + 2 + 2) := by
  have longer := pow_le_pow_right₀ L.one_le_fourth_root ((t + 2).le_add_right 2)
  calc _ ≤ √(√L.n) ^ 2 * ((t + 2) * √(√L.n) ^ (t + 2)) + 2 * √(√L.n) ^ (t + 2 + 2) := by
        rw [Real.sq_sqrt (Real.sqrt_nonneg L.n)]
        linarith
    _ = _ := by push_cast; ring

/-- For a party's first vector, that bound is at most n √m. -/
theorem first_norm_le (ht : t ≤ L.R + 1) : (t + 2) * √(√L.n) ^ (t + 2) ≤ L.n * √L.m := by
  have few : (t + 2 : ℝ) ≤ √L.n := Real.le_sqrt_of_sq_le <| by
    have rounds : t + 2 ≤ L.p ^ 2 := by nlinarith only [ht, L.R_add_one, L.le_p]
    exact_mod_cast (Nat.pow_le_pow_left rounds 2).trans ((pow_mul _ _ _).ge.trans (L.p_pow_le.trans L.ℓ_le_n))
  have dimension : √(√L.n) ^ t ≤ √L.m := by
    refine Real.le_sqrt_of_sq_le (le_of_sq_le_sq ?_ L.m.cast_nonneg)
    rw [pow_right_comm _ t, pow_right_comm _ t, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt L.n.cast_nonneg]
    exact_mod_cast L.n_pow_le ht
  calc _ = (t + 2) * √L.n * √(√L.n) ^ t := by rw [pow_add, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
    _ ≤ √L.n * √L.n * √L.m := by gcongr
    _ = _ := by rw [Real.mul_self_sqrt L.n.cast_nonneg]

/-- So a spike has five factors `n` to spare. -/
theorem ρ_mul_norm : L.ρ * (L.n * √L.m) = 1 / L.n ^ 5 := by rw [ρ]; field_simp

theorem ρ_le : L.ρ ≤ 1 / L.n ^ 5 := L.ρ_mul_norm ▸
  le_mul_of_one_le_right L.ρ_pos.le (one_le_mul_of_one_le_of_one_le L.one_le_n (Real.one_le_sqrt.2 L.one_le_m))

/-! ## Null runs -/

/-- The filter has enough steps to remove the degrees up to 30 p. -/
theorem degree_le_ℓ : L.p * 30 ≤ L.ℓ := le_trans (by nlinarith only [L.le_p, Nat.pow_le_pow_left L.le_p 3]) L.p_pow_le

/-- The higher degrees come with this factor. -/
theorem remainder_le : (1 / (L.n : ℝ)) ^ (L.p * 30 + 1) ≤ 1 / L.m ^ 30 := by
  rw [m, Nat.cast_pow, ← pow_mul, ← one_div_pow]
  exact pow_le_pow_of_le_one (by positivity) L.one_div_n_le_one (Nat.le_succ _)

/-- The filter does not amplify the degree that it keeps. -/
theorem abs_filterGain_le {k : ℕ} : |filterGain k L.ℓ (1 / L.n)| ≤ 1 :=
  abs_filterGain_le_one _ _ (by positivity) L.one_div_n_le_one

/-- The factor in front of the signed count in Lemma 7.3(a) is at most 1. -/
theorem abs_signal_factor_le : |(L.s / √L.m) ^ (L.v + 1)| ≤ 1 := by
  have sparse : (L.s : ℝ) ≤ √L.m := Real.le_sqrt_of_sq_le (by exact_mod_cast L.s_sq_le_m)
  grw [abs_of_nonneg (by positivity), sparse, div_self_le_one, one_pow]

theorem four_div_n_sq_le : 4 / (L.n : ℝ) ^ 2 ≤ (L.ℓ : ℝ)⁻¹ := by
  have le : (L.ℓ : ℝ) ≤ L.n := Nat.cast_le.2 L.ℓ_le_n
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [le, L.ℓ_large]

/-- A negligible probability pays for a polynomial factor on each edge. -/
theorem eventually_tail_negligible (v e : ℕ) : ∀ᶠ L in large, L.v = v → ∀ H : Pattern L.v,
    ((L.m : ℝ) ^ e) ^ #H.edges * (#H.edges * L.m ^ 2 * (2 * Real.exp (-((L.ℓ : ℝ) ^ 2 / 2)))) ≤ 1 := by
  obtain ⟨p, hp⟩ := exists_p v
  filter_upwards [eventually_tiny_le (p * (e * p + 3))] with L negligible nodes H
  rw [hp L nodes, pow_mul, ← Nat.cast_pow, ← m] at negligible
  have large := L.one_le_m
  have few : #H.edges ≤ L.p := by linarith [L.card_edges_le H]
  generalize #H.edges = k at few
  have factors : ((L.m : ℝ) ^ e) ^ k ≤ (L.m ^ e) ^ L.p := pow_le_pow_right₀ (one_le_pow₀ large) few
  have edges : (k : ℝ) ≤ L.m := Nat.cast_le.2 (few.trans (L.p_le_ℓ.trans L.ℓ_le_m))
  have tail : 2 * Real.exp (-((L.ℓ : ℝ) ^ 2 / 2)) ≤ 1 / L.m ^ (e * L.p + 3) :=
    (L.two_mul_exp_le_tiny (by linarith [sq_nonneg (L.ℓ : ℝ)])).trans negligible
  calc _ ≤ ((L.m : ℝ) ^ e) ^ L.p * (L.m * L.m ^ 2 * (1 / L.m ^ (e * L.p + 3))) := by gcongr ?_ * (?_ * _ * ?_)
    _ = 1 := by rw [pow_add, pow_mul]; field_simp

end PlantedClique.Params
