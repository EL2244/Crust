import PlainMinRank.Uniform.TwoSided
import PlainMinRank.Uniform.Rows

/-!
# From powers of `q` to all sizes (Step 1 of Proposition 12.2)

Sizes are rounded up and the rank is rounded down. Only finitely many exponents occur, so one bound on the advantage serves
for all.
-/

namespace PlainMinRank.Uniform
open Filter

variable {l : Filter Scale} {X Δ T E q : ℕ}

/-- Finitely many claims hold at once. -/
theorem eventually_all_shapes (X : ℕ) {Q : ℕ → ℕ → ℕ → ℕ → Prop} {P : ℕ → ℕ → ℕ → ℕ → Scale → Prop}
    (h : ∀ p m b w, Q p m b w → ∀ᶠ s in l, P p m b w s) (bound : ∀ p m b w, Q p m b w → p < X ∧ m < X ∧ b < X ∧ w < X) :
    ∀ᶠ s in l, ∀ p m b w, Q p m b w → P p m b w s := by
  filter_upwards [eventually_all.2 fun x : {x : Fin X × Fin X × Fin X × Fin X // Q x.1 x.2.1 x.2.2.1 x.2.2.2} => h _ _ _ _ x.2]
    with s all p m b w hQ
  obtain ⟨hp, hm, hb, hw⟩ := bound p m b w hQ
  exact all ⟨(⟨p, hp⟩, ⟨m, hm⟩, ⟨b, hb⟩, ⟨w, hw⟩), hQ⟩

/-- The logarithm of `n`, rounded down. -/
theorem exists_exponent (hq : 1 < q) {n : ℕ} (h : n ≤ q ^ T) :
    ∃ i ≤ T, n < q ^ (i + 1) ∧ (0 < n ∨ 0 < i → q ^ i ≤ n) ∧ ∀ j, q ^ j ≤ n → j ≤ i := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact ⟨0, T.zero_le, Nat.pow_pos (by omega), by omega, fun j h => absurd (Nat.pow_pos (n := j) (by omega : 0 < q)) (by omega)⟩
  have below := Nat.pow_log_le_self q pos.ne'
  exact ⟨_, (Nat.pow_le_pow_iff_right hq).1 (below.trans h), Nat.lt_pow_succ_log_self hq n, fun _ => below,
    fun _ => Nat.le_log_of_pow_le hq⟩

theorem pow_le_of_le_mul {x y k K r : ℕ} (hq : 1 < q) (h : q ^ x ≤ K * r) (hr : r < q ^ y) (le : k + y ≤ x) : q ^ k ≤ K :=
  Nat.le_of_mul_le_mul_right (pow_add q k y ▸ ((Nat.pow_le_pow_right (by omega) le).trans h).trans (Nat.mul_le_mul_left K hr.le))
    (Nat.pow_pos (by omega))

variable [Regime l]

/-- **Proposition 18.3(a),** for powers of `q`. -/
theorem TwoSidedIsHard.supportLearning (h : TwoSidedIsHard l X Δ) (hΔ : 3 ≤ Δ) (p m b w : ℕ)
    (fits : p ≤ X ∧ m ≤ X ∧ b ≤ X ∧ Δ ≤ w ∧ w ≤ m ∧ Δ ≤ p ∧ b + Δ ≤ p + w) : ∀ᶠ s in l,
    s.tests.Near s.ε (supportLearning (s.q ^ m) (s.q ^ b) (s.q ^ (m - w + Δ + p)) (s.q ^ w) (s.q ^ (p - 1))) (unif _) := by
  refine Regime.absorb p ?_
  filter_upwards [h p m b w fits, Regime.large (l := l) 16, Regime.pos l, rarely l] with s h hq hε rare
  have spare (x y : ℕ) (h : x < y) := sixteen_mul_pow_le hq h
  have top := spare (p - 1) p (by omega)
  have rank := spare (p - 2) (p - 1) (by omega)
  refine (supportLearning_of_twoSided (t := s.q ^ (p - 1)) h (by omega) ?_ (by omega) (rare _ _ (by omega) (by omega))).mono ?_
  · have := spare (m - w + Δ + (p - 1)) (m - w + Δ + p) (by omega)
    have := spare (p - 1) (m - w + Δ + p) (by omega)
    rw [mul_add, ← pow_add]
    omega
  · have := Nat.pow_pos (n := p - 1) (by omega : 0 < s.q)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (2 * s.q ^ (p - 1) + 1) * 3 ≤ s.q ^ p)) hε.le

theorem supportLearning_zero (m b K r : ℕ) : PlainMinRank.supportLearning m b K r 0 = unif _ := by
  rw [supportLearning_eq, ← unif_prod_unif]
  exact (unif (Fin K → Mat m b)).bind_congr fun A => congrArg (·.map (A, ·))
    (Subsingleton.elim ((unif _).bind fun s : Fin 0 → _ => (Noise.left r).map fun E i => codeword A (s i) + E i) (unif _))

/-- Support learning is hard for all sizes up to `q ^ T`, with the margin `q ^ E`. -/
theorem TwoSidedIsHard.supportLearning_all_sizes (h : TwoSidedIsHard l X Δ) (fits : 3 ≤ Δ ∧ T + Δ + 1 ≤ X ∧ 2 * Δ + 4 ≤ E) :
    ∀ᶠ s in l, ∀ m b K r v, m ≤ s.q ^ T → b ≤ s.q ^ T → v ≤ s.q ^ T → s.q ^ E ≤ r → r ≤ m → s.q ^ E * m * v ≤ K * r →
      s.q ^ E * m * b ≤ K * r * r → s.tests.Near s.ε (PlainMinRank.supportLearning m b K r v) (unif _) := by
  filter_upwards [eventually_all_shapes (X + 1) (h.supportLearning fits.1) (by omega), Regime.large (l := l) 2, Regime.pos l]
    with s hard hq hε m b K r v hm hb hv rank le words columns
  rcases v.eq_zero_or_pos with rfl | pos
  · exact .of_eq hε.le (supportLearning_zero m b K r)
  have := Nat.pow_pos (n := E) (by omega : 0 < s.q)
  obtain ⟨m', _, m_lt, m_ge, m_max⟩ := exists_exponent hq hm
  obtain ⟨b', _, b_lt, b_ge, -⟩ := exists_exponent hq hb
  obtain ⟨v', _, v_lt, v_ge, -⟩ := exists_exponent hq hv
  obtain ⟨w, -, r_lt, r_ge, r_max⟩ := exists_exponent hq (le.trans hm)
  have := r_max E rank
  have := m_max w ((r_ge (by omega)).trans le)
  have product {n i} (h : s.q ^ i ≤ n) : s.q ^ (E + m' + i) ≤ s.q ^ E * m * n := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (m_ge (by omega))) h
  refine (hard (max v' (b' - w) + Δ + 1) (m' + 1) (b' + 1) w (by omega)).supportLearning_mono m_lt.le b_lt.le ?_ (r_ge (by omega))
    (v_lt.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  rcases le_or_gt (b' - w) v' with few | many
  · exact pow_le_of_le_mul hq ((product (v_ge (.inl pos))).trans words) r_lt (by omega)
  · exact pow_le_of_le_mul hq (pow_le_of_le_mul (k := E + m' + b' - (w + 1)) hq ((product (b_ge (by omega))).trans columns) r_lt
      (by omega)) r_lt (by omega)

/-- Two-sided MinRank is hard for all sizes up to `q ^ T`, with the margin `q ^ E`. -/
theorem TwoSidedIsHard.all_sizes (h : TwoSidedIsHard l X Δ) (fits : T + 1 ≤ X ∧ Δ + 2 ≤ E) :
    ∀ᶠ s in l, ∀ p m b K r, p ≤ s.q ^ T → m ≤ s.q ^ T → b ≤ s.q ^ T → s.q ^ E ≤ r → r ≤ m → s.q ^ E ≤ p → s.q ^ E * b ≤ p * r →
      s.q ^ E * m ≤ K * r → s.tests.Near s.ε (twoSidedMinRank p m b K (p / 32) r) (unif _) := by
  filter_upwards [eventually_all_shapes (X + 1) h (by omega), Regime.large (l := l) 32]
    with s hard large p m b K r hp hm hb rank le rows members enough
  have hq : 1 < s.q := by omega
  have := Nat.pow_pos (n := E) (by omega : 0 < s.q)
  obtain ⟨p', _, p_lt, p_ge, p_max⟩ := exists_exponent hq hp
  obtain ⟨m', _, m_lt, m_ge, m_max⟩ := exists_exponent hq hm
  obtain ⟨b', _, b_lt, b_ge, -⟩ := exists_exponent hq hb
  obtain ⟨w, -, r_lt, r_ge, r_max⟩ := exists_exponent hq (le.trans hm)
  have := r_max E rank
  have := p_max E rows
  have := m_max w ((r_ge (by omega)).trans le)
  have few : b' + Δ ≤ p' + w := by
    by_contra many
    have := p_max (p' + 1) (pow_le_of_le_mul hq
      ((pow_add _ E b').trans_le ((Nat.mul_le_mul_left _ (b_ge (by omega))).trans members)) r_lt (by omega))
    omega
  refine (hard (p' + 1) (m' + 1) (b' + 1) w (by omega)).twoSidedMinRank_mono p_lt.le m_lt.le b_lt.le
    (pow_le_of_le_mul hq ((pow_add _ E m').trans_le ((Nat.mul_le_mul_left _ (m_ge (by omega))).trans enough)) r_lt (by omega))
    ((Nat.le_div_iff_mul_le (by omega)).2 ?_) (r_ge (by omega))
  calc _ ≤ s.q ^ (p' + 1 - 2 + 1) := Nat.mul_le_mul_left _ large
    _ ≤ p := (Nat.pow_le_pow_right (by omega) (by omega)).trans (p_ge (by omega))

end PlainMinRank.Uniform
