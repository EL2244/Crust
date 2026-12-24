import PlainMinRank.Region.Thin

/-!
# Chains of instances (Lemma 16.4(a))

The left factor of the noise of an instance is replaced by a smaller instance, whose left factor is replaced in turn. The sides of
the instances form a geometric series. Their numbers of matrices multiply, and so do the factors by which they lower the rank, so
the result stays close to the line `K = (n / r)²`. But it has much smaller matrices than one instance with the same `K`.
-/

noncomputable section
namespace PlainMinRank

/-- The pads of `HasMatrixPad`, with a uniform left factor. -/
def HasLeftPad (l : Filter Scale) (p m k w : ℕ) : Prop := ∀ᶠ s in l, ∀ (R : Type) [Fintype R], Fintype.card R ≤ s.q ^ p →
  s.tests.HasUniformLeftPad s.ε R (Fin (s.q ^ w)) (Fin (s.q ^ m)) (s.q ^ k)

/-- Such pads, with a rank `q ^ Δ` times smaller than their width, exist at some width between `q ^ (c₁ Δ)` and `q ^ (c₃ ζ Δ)`, if
they are `q ^ (c₂ Δ)` times wider than tall. This takes the place of the inequalities (16.2). -/
def Fits (l : Filter Scale) (ε ζ c₁ c₂ c₃ : ℝ) : Prop := ∀ Δ : ℝ, 5 * ζ ≤ Δ → ∃ n : ℕ, c₁ * Δ ≤ n ∧ n ≤ c₃ * (ζ * Δ) + 1 ∧
  ∀ p k w : ℕ, p + c₂ * Δ + 2 ≤ n → (2 + ε) * Δ + 30 ≤ k → n + 12 ≤ w + Δ → HasLeftPad l p n k w

variable {l : Filter Scale} [Regime l] {y ε ζ : ℝ} {p k w n κ r : ℕ}

/-- **Lemma 16.3,** for a uniform left factor. -/
theorem HasLeftPad.nest (pad : HasLeftPad l p r k w) (hard : HasInstance l n κ r) (rank : r < n) (rows : p < n) :
    HasLeftPad l p n (k + (κ + 2)) (w + 2) := by
  refine Regime.absorb 1 ?_
  filter_upwards [pad, hard, Regime.pos l, Regime.small (l := l), Regime.large (l := l) 8] with s pad hard pos small hq R _ hR
  have := (pad R hR).nest (hard.minRank_on _ (_ ⊕ Fin s.q) (Fin (s.q ^ n)) (by power_bound hq) (by simp) (by simp))
  rw [Fintype.card_fin] at this
  exact this.mono (loss_le pos 3 (by power_bound hq)) (by power_bound hq) le_rfl (by power_bound hq)

namespace HighPoint
variable (point : HighPoint l y ε ζ)
include point

/-- **Lemma 16.4(a).** A chain of `j` instances lowers the exponent of the rank from `n` to `y ^ j * n`. -/
theorem chain (j : ℕ) (rows : y * (p + 1) ≤ y ^ j * n) (large : ζ * 2 ≤ y ^ j * n) (rank : y ^ j * n + 3 * j ≤ w)
    (many : (2 + ε) * (n - y ^ j * n) + 6 * j ≤ k) : HasLeftPad l p n k w := by
  have y_pos : 0 < y := by linarith [point.high]
  induction j generalizing n k w with
  | zero =>
    have : n ≤ w := by simpa using rank
    filter_upwards [Regime.pos l, Regime.large (l := l) 8] with s pos hq R _ _
    exact Tests.HasUniformLeftPad.trivial.mono (C := Fin (s.q ^ n)) pos.le (by power_bound hq) le_rfl le_rfl
  | succ j ih =>
    have power_pos := pow_pos y_pos j
    have power_le : y ^ j ≤ 1 := pow_le_one₀ y_pos.le point.lt_one.le
    rw [pow_succ, mul_assoc] at rows large rank many
    push_cast at rank many
    have yn : 0 ≤ y * n := by positivity
    have shrinks := mul_le_of_le_one_left yn power_le
    have yn_le := mul_le_of_le_one_left n.cast_nonneg point.lt_one.le
    have gain := (point.le_iff 2 n).1 (by linarith)
    have p_lt : p + 1 ≤ n := by exact_mod_cast le_of_mul_le_mul_left (rows.trans shrinks) y_pos
    have two : 0 ≤ 2 + ε := by linarith [point.nonneg]
    obtain ⟨r, le_r, r_le⟩ : ∃ r : ℕ, y * n ≤ r ∧ r < y * n + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one yn⟩
    obtain ⟨κ, le_κ, κ_le⟩ : ∃ κ : ℕ, (2 + ε) * ((1 - y) * n) ≤ κ ∧ κ < (2 + ε) * ((1 - y) * n) + 1 :=
      ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg two (by linarith))⟩
    have lower := mul_le_mul_of_nonneg_left le_r power_pos.le
    have upper := mul_le_mul_of_nonneg_left r_le.le power_pos.le
    have j_nonneg : (0 : ℝ) ≤ j := j.cast_nonneg
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ w by exact_mod_cast (by linarith [point.five_le] : (2 : ℝ) ≤ w))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show κ + 2 ≤ k by
      exact_mod_cast (by linarith [mul_le_mul_of_nonneg_left shrinks two] : (κ + 2 : ℝ) ≤ k))
    push_cast at rank many
    exact (ih (n := r) (by linarith) (by linarith) (by linarith) (by
      linarith [mul_le_mul_of_nonneg_left lower two, mul_le_mul_of_nonneg_left r_le.le two, point.small])).nest
      (point.hard n κ r (by omega) (by linarith) le_r) (by exact_mod_cast (by linarith : (r : ℝ) < n)) p_lt

/-- A chain of `j + 1` instances. The three constants bound geometric series in `y`. -/
theorem fits (j : ℕ) (short : j ≤ 3) {c₁ c₂ c₃ : ℝ} (h₁ : c₁ * (1 - y ^ (j + 1)) ≤ 1) (h₂ : 1 - y ^ j ≤ c₂ * (1 - y ^ (j + 1)))
    (h₃ : 1 - y ≤ c₃ * (1 - y ^ (j + 1))) : Fits l ε ζ c₁ c₂ c₃ := fun Δ large => by
  have five := point.five_le
  have y_pos : 0 < y := by linarith [point.high]
  have power_lt : y ^ (j + 1) < 1 := pow_lt_one₀ y_pos.le point.lt_one (by omega)
  have le_power : (4 / 5) ^ 4 ≤ y ^ (j + 1) :=
    (pow_le_pow_left₀ (by norm_num) point.high 4).trans (pow_le_pow_of_le_one y_pos.le point.lt_one.le (by omega))
  obtain ⟨N, N_pos, rfl⟩ : ∃ N, 0 ≤ N ∧ (1 - y ^ (j + 1)) * N = Δ :=
    ⟨Δ / _, div_nonneg (by linarith) (by linarith), mul_div_cancel₀ _ (sub_pos.2 power_lt).ne'⟩
  obtain ⟨n, le_n, n_le⟩ : ∃ n : ℕ, N ≤ n ∧ n ≤ N + 1 := ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one N_pos).le⟩
  have j_le : (j : ℝ) ≤ 3 := by exact_mod_cast short
  have lower := mul_le_mul_of_nonneg_left le_n (sub_pos.2 power_lt).le
  have upper := mul_le_mul_of_nonneg_left n_le (sub_pos.2 power_lt).le
  refine ⟨n, by linarith [mul_le_mul_of_nonneg_right h₁ N_pos], ?_, fun p k w rows many rank => point.chain (j + 1) ?_ ?_ ?_ ?_⟩
  · linarith [(point.ge_iff _ _).2 (mul_le_mul_of_nonneg_right h₃ N_pos)]
  · rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ y_pos.le
    linarith [mul_le_mul_of_nonneg_right h₂ N_pos, pow_pos y_pos j,
      mul_le_mul_of_nonneg_left n_le (sub_nonneg.2 (pow_le_one₀ y_pos.le point.lt_one.le : y ^ j ≤ 1))]
  · linarith [mul_le_mul_of_nonneg_right le_power n.cast_nonneg, mul_le_mul_of_nonneg_right le_power N_pos]
  · push_cast
    linarith
  · push_cast
    linarith [point.small, mul_le_mul_of_nonneg_left (show n - y ^ (j + 1) * n ≤ (1 - y ^ (j + 1)) * N + 1 by linarith)
      (show 0 ≤ 2 + ε by linarith [point.nonneg])]

/-- Three instances. The worst case is `y = 4 / 5`. -/
theorem fits_three : Fits l ε ζ 2 (74 / 100) (411 / 1000) := by
  have high := sub_nonneg.2 point.high
  have both := mul_nonneg high (sub_pos.2 point.lt_one).le
  exact point.fits 2 (by omega) (show _ * (1 - y ^ 3) ≤ 1 by linarith [pow_le_pow_left₀ (by norm_num) point.high 3])
    (by linarith [mul_nonneg high both, point.lt_one]) (by linarith [mul_nonneg high both, point.lt_one])

/-- Four instances. -/
theorem fits_four : Fits l ε ζ (169 / 100) (828 / 1000) (34 / 100) := by
  have high := sub_nonneg.2 point.high
  have both := mul_nonneg high (sub_pos.2 point.lt_one).le
  have cubic := mul_nonneg high both
  exact point.fits 3 le_rfl (by linarith [pow_le_pow_left₀ (by norm_num) point.high 4])
    (by linarith [mul_nonneg high cubic, point.lt_one]) (by linarith [mul_nonneg high cubic, point.lt_one])

end HighPoint

end PlainMinRank
