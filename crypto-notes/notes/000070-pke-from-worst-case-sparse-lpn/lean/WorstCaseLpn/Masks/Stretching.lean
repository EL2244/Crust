import WorstCaseLpn.Masks.Sums

/-! # The arrows of Figure 2

In that figure a heavy arrow is the chain, which takes votes, and a dashed arrow is a round of sums. Here all their lengths are
powers of the scale `T`. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

/-- A seed of `T ^ a₀` bits decrypts one of `T ^ a` bits, and sums of these give `T ^ b` masks. Each has the error
`o(T ^ -e)`, and with noise of bias `β` they look uniform up to `o(1)`. -/
def SparseLPN.Stretches (P : SparseLPN) (β : ℝ) (a₀ a b e : ℕ) : Prop :=
  ∀ ε > 0, P.Gives fun T S => HasMasks (T ^ a₀) (T ^ a) (T ^ (a₀ + 1)) (Fin (T ^ b)) β S ε (ε / (T : ℝ) ^ e)

variable {P : SparseLPN} {β ε : ℝ} {a₀ a b b' e : ℕ}

/-- **A heavy arrow.** The chain reaches any polynomial length, and `(log T) ^ 2` repetitions make its errors negligible. -/
theorem stretches_by_chain (bias : P.HasBias β) (start : (a₀ + 2 : ℕ) < P.σ * a₀) (long : a₀ ≤ a) (e : ℕ) :
    P.Stretches 1 a₀ a a e := fun ε pos => by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le long
  obtain ⟨p, q, hp, hq, chain⟩ := gives_chain bias start (fun T => Nat.log 2 T ^ 2) (by fun_prop) d
  have := bias.pos
  have large : ∀ᶠ T : ℕ in atTop, p T ≤ T ∧ d / (Nat.log 2 T : ℝ) ^ 2 ≤ ε ∧
      q T * Real.exp (-(β ^ 2 * (Nat.log 2 T ^ 2 : ℕ) / 2)) ≤ ε / (T : ℝ) ^ e := by growth
  exact chain.imp <| large.mono fun T ⟨size, advantage, error⟩ S chain =>
    (chain.mono (pow_succ' T a₀ ▸ Nat.mul_le_mul_right _ size) advantage error).masks

/-- **The last dashed arrow.** Bits that look uniform without further noise serve as the secret of a hard matrix. -/
theorem SparseLPN.Stretches.rightSides (secret : P.Stretches 1 a₀ a b e) {β : ℕ → ℝ}
    (hard : P.Gives fun T S => HardMatrix P.k (T ^ b) (Fin (T ^ b')) (β T) S (1 / (Nat.log 2 T : ℝ) ^ 2)) (pos : 0 < ε) :
    P.Gives fun T S => HasMasks (T ^ a₀) (T ^ a) (T ^ (a₀ + 1)) (Fin (T ^ b')) (β T) S ε (ε / (T : ℝ) ^ e) := by
  obtain ⟨η, η0, rfl⟩ : ∃ η > 0, ε = (P.k + 2) * η := ⟨ε / (P.k + 2), by positivity, by field_simp⟩
  refine ((secret η η0).and hard).pay (fun T => T ^ b' * (P.k * T ^ a) + lookupCost P.k (T ^ b) (T ^ b') (T ^ a)) ?_
    (by unfold lookupCost; fun_prop)
  filter_upwards [show ∀ᶠ T : ℕ in atTop, 1 / (Nat.log 2 T : ℝ) ^ 2 ≤ η by growth] with T advantage S ⟨masks, hard⟩
  have nonneg : 0 ≤ P.k * η := by positivity
  refine (masks.rightSides (S := S) hard (by rw [Fintype.card_fin])).mono (by linarith) ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **An earlier dashed arrow.** Noise that is rarer than the errors can be counted among them. The noisy right sides are
then ready to be the next secret. -/
theorem SparseLPN.Stretches.nextSecret (secret : P.Stretches 1 a₀ a b e) (rows : b' < P.σ * b)
    (low : ∀ᶠ T : ℕ in atTop, P.rate (T ^ b) ≤ 1 / (T : ℝ) ^ (e + 1)) : P.Stretches 1 a₀ a b' e := fun ε pos => by
  have rare : ∀ᶠ T : ℕ in atTop, 1 / (T : ℝ) ^ (e + 1) ≤ 1 / 2 ∧ 1 / (T : ℝ) ^ (e + 1) ≤ ε / 2 / (T : ℝ) ^ e := by growth
  have hard := gives_hardMatrix rows (β := fun T => 1 - 2 * (1 / (T : ℝ) ^ (e + 1))) <|
    (low.and rare).mono fun T ⟨low, half, _⟩ => ⟨by linarith, by linarith⟩
  refine (secret.rightSides hard (half_pos pos)).imp <| rare.mono fun T ⟨half, rare⟩ S masks => ?_
  have nonneg : 0 ≤ 1 / (T : ℝ) ^ (e + 1) := by positivity
  have halves : ε / (T : ℝ) ^ e = ε / 2 / (T : ℝ) ^ e + ε / 2 / (T : ℝ) ^ e := by ring
  exact (masks.absorb (by linarith) (by linarith)).mono (by linarith) (by linarith)

/-- Low noise is below any given power of the scale, once the secret is long enough. -/
theorem SparseLPN.LowNoise.rate_pow_le (low : P.LowNoise) (e : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ T : ℕ in atTop, P.rate (T ^ a) ≤ 1 / (T : ℝ) ^ e := by
  obtain ⟨-, ε, pos, low⟩ := low
  filter_upwards [show ∀ᶠ a : ℕ in atTop, (e : ℝ) ≤ ε * a by growth, eventually_gt_atTop 0] with a long nonzero
  filter_upwards [(tendsto_pow_atTop nonzero.ne').eventually low, eventually_ge_atTop 1] with T low one
  refine low.trans ?_
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul T.cast_nonneg, one_div, ← Real.rpow_natCast, ← Real.rpow_neg T.cast_nonneg]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) (by linarith)

end WorstCaseLpn
