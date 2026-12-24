import WorstCaseLpn.Background.Scales
import WorstCaseLpn.HardMatrix.Minimax

/-! # A hard distribution of matrices (Section 5.4)

Every use of the assumption goes through this file. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

variable {P : SparseLPN} {a b : ℕ}

/-- **Lemma 5.6.** -/
theorem exists_hard_distribution {σ' : ℝ} (nonneg : 0 ≤ σ') (fewer : σ' < P.σ) :
    ∃ c : ℕ, ∀ᶠ u : ℕ in atTop, ∀ K : ℕ, P.Hard (2 ^ u) (2 ^ (K + c * u)) →
      ∃ 𝒜 : Law (Tuples (2 ^ u) ⌈(2 : ℝ) ^ (σ' * u)⌉₊ P.k),
        HardWith 𝒜 (bernoulliBits _ (P.rate (2 ^ u))) (2 ^ K) (1 / (u : ℝ) ^ 2) := by
  obtain ⟨d, above⟩ := exists_nat_gt σ'
  have hd : 0 < d := by exact_mod_cast nonneg.trans_lt above
  have taller : ∀ᶠ u : ℕ in atTop, 192 * (u : ℝ) ^ 4 ≤ 2 ^ ((P.σ - σ') * u) := by
    have gap : 0 < P.σ - σ' := by linarith
    generalize P.σ - σ' = slack at gap
    growth
  refine ⟨144 * d + 1, ?_⟩
  filter_upwards [taller, show ∀ᶠ u : ℕ in atTop, u ^ 2 ≤ 2 ^ u by growth, eventually_ge_atTop (P.k + 2)]
    with u taller square large K hard
  have : u < 2 ^ u := Nat.lt_two_pow_self
  have : 2 ^ u ≤ 2 ^ (d * u) := Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left u hd)
  have room : 96 * (u ^ 2) ^ 2 * ⌈(2 : ℝ) ^ (σ' * u)⌉₊ ≤ ⌊((2 ^ u : ℕ) : ℝ) ^ P.σ⌋₊ := Nat.le_floor <| by
    have one : (1 : ℝ) ≤ 2 ^ (σ' * u) := Real.one_le_rpow one_le_two (by positivity)
    have rounded : (⌈(2 : ℝ) ^ (σ' * u)⌉₊ : ℝ) ≤ 2 * 2 ^ (σ' * u) := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
    have split : ((2 : ℝ) ^ u) ^ P.σ = 2 ^ ((P.σ - σ') * u) * 2 ^ (σ' * u) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      exact congrArg _ (by ring)
    push_cast
    linarith [mul_le_mul taller rounded (Nat.cast_nonneg _) (by positivity)]
  have rows : ⌈(2 : ℝ) ^ (σ' * u)⌉₊ ≤ 2 ^ (d * u) := Nat.ceil_le.2 <| by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  rw [← Nat.cast_pow]
  refine (Minimax.hard_or_distinguisher (Nat.pow_pos (by omega)) room
    (by omega) (by omega) rows (by omega) (by omega)).resolve_right (hard.mono ?_)
  calc _ ≤ ((2 ^ (d * u)) ^ 9) ^ 16 * (2 ^ u * 2 ^ K) := Nat.mul_le_mul_left _ (by nlinarith [K.two_pow_pos])
    _ = _ := by ring

/-- There are hard matrices with `T ^ a` unknowns and `T ^ b` rows whenever `b < σ a`, for any bias that the noise allows. -/
theorem gives_hardMatrix (rows : b < P.σ * a) {β : ℕ → ℝ} (noisier : ∀ᶠ T in atTop, 0 ≤ β T ∧ P.rate (T ^ a) ≤ (1 - β T) / 2) :
    P.Gives fun T S => HardMatrix P.k (T ^ a) (Fin (T ^ b)) (β T) S (1 / (Nat.log 2 T : ℝ) ^ 2) := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun zero => b.cast_nonneg.not_gt (by simpa [zero] using rows)
  obtain ⟨c, minimax⟩ := exists_hard_distribution (P := P) (σ' := b / a) (by positivity) ((div_lt_iff₀ (by positivity)).2 rows)
  refine ⟨c * a + a, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' (f := fun z => z) ha).eventually minimax,
    tendsto_two_pow.eventually noisier, eventually_gt_atTop 0]
    with z minimax ⟨nonneg, noisier⟩ pos K hard S small
  have longer : z ≤ a * z := Nat.le_mul_of_pos_left z ha
  rw [add_mul, mul_assoc] at hard
  rw [← pow_mul'] at noisier ⊢
  obtain ⟨𝒜, hard⟩ := minimax K ((hard _ longer (by omega)).mono (Nat.pow_le_pow_right two_pos (by omega)))
  refine HardMatrix.mono ((hard.more_noise noisier (by linarith)).rows ?_) small ?_
  · rw [Fintype.card_fin, Fintype.card_fin, show (b / a * (a * z : ℕ) : ℝ) = (z * b : ℕ) by push_cast; field_simp,
      Real.rpow_natCast, ← pow_mul]
    exact_mod_cast Nat.le_ceil ((2 : ℝ) ^ (z * b))
  · rw [Nat.log_pow one_lt_two]
    gcongr

theorem SparseLPN.HasBias.gives_hardMatrix {β : ℝ} (bias : P.HasBias β) (rows : b < P.σ * a) :
    P.Gives fun T S => HardMatrix P.k (T ^ a) (Fin (T ^ b)) β S (1 / (Nat.log 2 T : ℝ) ^ 2) :=
  have ha : a ≠ 0 := fun zero => b.cast_nonneg.not_gt (by simpa [zero] using rows)
  WorstCaseLpn.gives_hardMatrix rows <| ((tendsto_pow_atTop ha).eventually bias.rate_le).mono fun _ le => ⟨bias.pos.le, le⟩

end WorstCaseLpn
