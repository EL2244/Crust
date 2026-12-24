import RandomShortening.Fixed.Descent

/-!
# The theorem for a distribution of rows

We choose the parameters as in Section 4.1, and get one theorem of which all the paper's versions are special cases. A
second form of it is for pools that are drawn until dimension `k` is left.
-/

noncomputable section

namespace RandomShortening

open Filter Module Real

variable {n : ℕ}

/-! ## Large `n` -/

/-- The parameter `ℓ = 400 ⌈log n⌉`. -/
def ell (n : ℕ) : ℕ := 400 * Nat.clog 2 n

theorem eventually_large : ∀ᶠ n : ℕ in atTop, Large n :=
  ((tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _

theorem le_ell (n : ℕ) : 400 * logb 2 n ≤ ell n := by
  rw [ell, Nat.cast_mul, Nat.cast_ofNat]
  linarith [logb_le_clog_two n]

namespace Large

variable (hn : Large n)
include hn

theorem ell_le : (ell n : ℝ) ≤ 401 * logb 2 n := by
  rw [ell, Nat.cast_mul, Nat.cast_ofNat]
  linarith [clog_two_lt_logb_add_one n, show _ ≤ _ from hn]

theorem ell_large : 10 ^ 10 ≤ ell n := by
  have : ((10 ^ 10 : ℕ) : ℝ) ≤ ell n := by
    push_cast
    linarith [le_ell n, show _ ≤ _ from hn]
  exact Nat.cast_le.1 this

theorem ell_pow_le : ell n ^ 5 ≤ n := by
  have large := hn.ell_large
  have one_lt : 1 < n := Nat.lt_of_not_le fun le => by simp [ell, Nat.clog_of_right_le_one le] at large
  have below := Nat.pow_pred_clog_lt_self one_lt_two one_lt
  rw [ell] at large ⊢
  generalize Nat.clog 2 n = c at large below
  obtain ⟨s, lower, upper⟩ : ∃ s, s * 2 * 5 ≤ c.pred ∧ c ≤ 10 * (s + 1) :=
    ⟨c.pred / 10, by omega, by rw [Nat.pred_eq_sub_one]; omega⟩
  have square : 400 * c ≤ (s + 1) ^ 2 := by
    have := Nat.mul_le_mul_right (s + 1) (by omega : 4000 ≤ s + 1)
    rw [sq]
    omega
  calc (400 * c) ^ 5 ≤ ((2 ^ s) ^ 2) ^ 5 :=
        Nat.pow_le_pow_left (square.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)) 5
    _ ≤ 2 ^ c.pred := by rw [← pow_mul, ← pow_mul, ← mul_assoc]; exact Nat.pow_le_pow_right two_pos lower
    _ ≤ n := below.le

theorem le : 1000 ≤ n :=
  le_trans (by have := hn.ell_large; omega) ((Nat.le_self_pow (by decide) _).trans hn.ell_pow_le)

theorem mul_le_pow_four : 100 * n ≤ n ^ 4 :=
  (pow_succ n 3).ge.trans' (Nat.mul_le_mul_right n (le_trans (by have := hn.le; omega) (Nat.le_self_pow (by decide) n)))

theorem g_small : 100 * ((ell n ^ 8 + n) * ell n ^ 6) ≤ n ^ 4 := by
  have large := hn.ell_large
  have fifth := hn.ell_pow_le
  generalize ell n = ℓ at large fifth
  have h₁ : 100 * ℓ ^ 6 ≤ ℓ ^ 7 := by rw [pow_succ' ℓ 6]; exact Nat.mul_le_mul_right _ (by omega)
  have h₂ : ℓ ^ 8 * ℓ ^ 7 ≤ n ^ 3 := by
    rw [← pow_add, show 8 + 7 = 5 * 3 from rfl, pow_mul]
    exact Nat.pow_le_pow_left fifth 3
  have h₃ : n * ℓ ^ 7 ≤ n ^ 3 := by
    rw [pow_succ' n 2]
    refine Nat.mul_le_mul_left n ((Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 5 * 2)).trans ?_)
    rw [pow_mul]
    exact Nat.pow_le_pow_left fifth 2
  calc _ = (ℓ ^ 8 + n) * (100 * ℓ ^ 6) := by ring
    _ ≤ (ℓ ^ 8 + n) * ℓ ^ 7 := Nat.mul_le_mul_left _ h₁
    _ ≤ 2 * n ^ 3 := by rw [add_mul]; omega
    _ ≤ n ^ 4 := by rw [pow_succ' n 3]; exact Nat.mul_le_mul_right _ (by have := hn.le; omega)

omit hn in
theorem inv_pow_le {z : ℕ} (hz : 4 * Nat.clog 2 n ≤ z) (pos : 0 < n) : (2⁻¹ : ℝ) ^ z ≤ 1 / (n : ℝ) ^ 4 := by
  have : n ^ 4 ≤ 2 ^ z := (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 4).trans <| by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this)

theorem half_pow_le : (2⁻¹ : ℝ) ^ n ≤ 1 / (n : ℝ) ^ 4 :=
  inv_pow_le (le_trans (by rw [ell]; omega) ((Nat.le_self_pow (by decide) _).trans hn.ell_pow_le))
    (by have := hn.le; omega)

theorem div_pow_four_le : (100 * n) * (1 / (n : ℝ) ^ 4) ≤ 1 / (n : ℝ) ^ 2 := by
  have large : (1000 : ℝ) ≤ n := by exact_mod_cast hn.le
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (100 * n * n ^ 2 : ℝ) = 100 * n ^ 3 by ring, pow_succ' (n : ℝ) 3]
  gcongr
  linarith

end Large

/-! ## The theorem -/

/-- What the proof asks of a code of bias `2⁻ᵍ`, for `n` kept positions. This is condition (4.1). -/
structure Admissible {F : Type} [Field F] {k₀ : ℕ} (n : ℕ) (g : ℝ) (ν : Law (Fin k₀ → F)) : Prop where
  smallBias : SmallBias F (2 ^ (-g)) ν
  field : Nat.card F ≤ 2 ^ n
  dimension : (ell n : ℝ) ^ 8 ≤ logb 2 k₀
  bias : ((ell n : ℝ) ^ 8 + Nat.clog 2 (Nat.card F)) * ell n ^ 6 ≤ g
  /-- The bias is small enough for the first rows of the pool to be linearly independent. -/
  independent : logb 2 k₀ + 4 * logb 2 n ≤ g

variable {F : Type} [Field F] {k₀ : ℕ} {g : ℝ} {ν : Law (Fin k₀ → F)}

/-- For large `n`, the parameters of Section 4.1 suit any admissible code. -/
theorem Admissible.suitable (h : Admissible n g ν) (hn : Large n) [Fintype F] :
    ∃ p : Params F, p.N = n ^ 4 ∧ Suitable p (2 ^ (-g)) ν := by
  have N_small : (n ^ 4) ^ 100 ≤ 2 ^ ell n := by
    rw [show ell n = Nat.clog 2 n * 4 * 100 by rw [ell]; omega, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 4) 100
  have ℓ_large := hn.ell_large
  have k₀_pos : (0 : ℝ) < k₀ := Nat.cast_pos.2 <| Nat.pos_of_ne_zero fun zero => by
    have := h.dimension
    rw [zero, Nat.cast_zero, logb_zero] at this
    exact this.not_gt (pow_pos (Nat.cast_pos.2 (by omega)) _)
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by have := hn.le; omega)
  let p : Params F :=
    { N := n ^ 4, ℓ := ell n, κ := ell n ^ 8, a := Nat.clog 2 (Nat.card F)
      g := (ell n ^ 8 + Nat.clog 2 (Nat.card F)) * ell n ^ 6
      card_le := Nat.le_pow_clog one_lt_two _, ℓ_large, pow_le_κ := le_rfl, le_g := le_rfl, N_pow_le := N_small
      g_le_N := le_trans (by gcongr; exact Nat.clog_le_of_le_pow h.field) hn.g_small }
  refine ⟨p, rfl, h.smallBias, (rpow_pos_of_pos two_pos _).le, ?_, ?_, ?_⟩
  · rw [Params.β, inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    refine rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (le_of_eq_of_le ?_ h.bias))
    simp only [p, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
  · have : (k₀ * n ^ 4 : ℝ) ≤ 2 ^ g := (logb_le_iff_le_rpow one_lt_two (by positivity)).1 <| by
      rw [logb_mul k₀_pos.ne' (by positivity), logb_pow]
      exact_mod_cast h.independent
    rw [rpow_neg zero_le_two, ← div_eq_mul_inv, show (p.N : ℝ) = n ^ 4 from Nat.cast_pow n 4,
      div_le_div_iff₀ (rpow_pos_of_pos two_pos g) (by positivity)]
    linarith only [this]
  · have : (2 : ℝ) ^ ((ell n ^ 8 : ℕ) : ℝ) ≤ k₀ :=
      (le_logb_iff_rpow_le one_lt_two k₀_pos).1 (by push_cast; exact h.dimension)
    rw [rpow_natCast] at this
    exact_mod_cast this

variable [Finite F]

/-- **Shorten any admissible code and it becomes random.** -/
theorem Admissible.minorIsRandom (h : Admissible n g ν) (hn : Large n) {k n' : ℕ} (hk : k ≤ n) (hn' : n' ≤ n)
    {J : Fin n' → Fin k₀ → F} (independent : LinearIndependent F J) :
    Close (1 / (n : ℝ) ^ 2 + 2 / (Nat.card F : ℝ) ^ (k + 1)) ((ν.iid (Fin (k₀ - k))).map (minorOfRows J))
      (randomCode F n' k) := by
  have := Fintype.ofFinite F
  obtain ⟨p, hN, hp⟩ := h.suitable hn
  rw [funext (minorOfRows_eq J)]
  refine (hp.minor (hN ▸ le_trans (by omega) hn.mul_le_pow_four) hk hn' independent).mono ?_
  have large : (1000 : ℝ) ≤ n := by exact_mod_cast hn.le
  have : (18 * n + 5) * (1 / (n : ℝ) ^ 4) ≤ (100 * n) * (1 / (n : ℝ) ^ 4) := by gcongr; linarith
  rw [hN, Nat.cast_pow, div_eq_mul_one_div]
  linarith only [this, hn.half_pow_le, hn.div_pow_four_le]

/-- If every row of the pool is fresh, then dimension `k` is left, and the term `q⁻ᵏ⁻¹` is absent. -/
theorem Admissible.freshMinorIsRandom (h : Admissible n g ν) (hn : Large n) {k : ℕ} (hk : k ≤ n) :
    (∀ U ∈ (freshSpan F ν (k₀ - k)).support, finrank F U + k = k₀) ∧
    ∀ n' ≤ n, ∀ J : Fin n' → Fin k₀ → F, LinearIndependent F J →
      Close (1 / (n : ℝ) ^ 2) ((freshSpan F ν (k₀ - k)).map (minorOfSpan J)) (randomCode F n' k) := by
  have := Fintype.ofFinite F
  obtain ⟨p, hN, hp⟩ := h.suitable hn
  have room : 12 * n ≤ p.N := hN ▸ le_trans (by omega) hn.mul_le_pow_four
  have large : p.N ≤ k₀ := p.N_le_two_pow.trans hp.large
  refine ⟨fun U hU => ?_, fun n' hn' J independent => ?_⟩
  · have := hp.escapes.finrank_freshSpan (by simp) hU
    omega
  have ℓ_large := hn.ell_large
  have square : ell n * ell n ≤ n :=
    (sq (ell n)).ge.trans ((Nat.pow_le_pow_right (by omega) (by decide)).trans hn.ell_pow_le)
  refine (hp.minor_fresh room square hk hn' independent).mono ?_
  have tries : (11 / 20 : ℝ) ^ ell n ≤ 1 / (n : ℝ) ^ 4 :=
    calc _ ≤ (11 / 20 : ℝ) ^ (2 * (4 * Nat.clog 2 n)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [ell]; omega)
      _ ≤ 2⁻¹ ^ (4 * Nat.clog 2 n) := by rw [pow_mul]; gcongr; norm_num
      _ ≤ _ := Large.inv_pow_le le_rfl (by have := hn.le; omega)
  have few : (6 * ell n + 13 : ℝ) ≤ n := by
    have := Nat.mul_le_mul_right (ell n) (by omega : 7 ≤ ell n)
    exact_mod_cast (by omega : 6 * ell n + 13 ≤ n)
  have large : (1000 : ℝ) ≤ n := by exact_mod_cast hn.le
  have last : (6 * ell n + 13 : ℝ) * (11 / 20) ^ ell n ≤ n * (1 / (n : ℝ) ^ 4) := by gcongr
  have : (73 * n + 12) * (1 / (n : ℝ) ^ 4) ≤ (100 * n) * (1 / (n : ℝ) ^ 4) := by gcongr; linarith
  rw [hN, Nat.cast_pow, div_eq_mul_one_div]
  linarith only [this, last, hn.div_pow_four_le]

end RandomShortening
