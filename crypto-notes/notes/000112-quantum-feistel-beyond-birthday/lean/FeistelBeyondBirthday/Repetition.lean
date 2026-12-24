import FeistelBeyondBirthday.Networks
import FeistelBeyondBirthday.Degree
import FeistelBeyondBirthday.Degree.Independence
import Shared.LinearAlgebra.Sums

/-! # Each plaintext must contribute its own power of `1 / B` (Section 2)

The power may be small, because running subnetworks in a row multiplies their biases. With `N` blocks there are `N ^ 2` choices
of a plaintext and its ciphertext. Once the power beats these, the sum of the biases is at most a small geometric series. Both proofs
for balanced networks end in this way. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function

variable {V : Type} [Fintype V] {cipher : Law (Perm V)} {D δ β x : ℝ}

/-- Within statistical distance `δ` of `cipher` is one with `bias_t ≤ β t` for all `t ≤ D`. We always get it by discarding bad keys. -/
def HasBiases (cipher : Law (Perm V)) (D δ : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ μ, Close δ cipher μ ∧ ∀ t : ℕ, 1 ≤ t → t ≤ D → BiasAtMost μ t (β t)

/-- In a row of `m` subnetworks, the probabilities of the bad keys add and the biases multiply. -/
theorem HasBiases.repeated {b r : ℕ} {β : ℕ → ℝ} (h : HasBiases (balanced b r) D δ β) (hβ : ∀ t, 0 ≤ β t) (m : ℕ) :
    HasBiases (balanced b (m * r)) D (m * δ) (β · ^ m) := by
  obtain ⟨ν, close, bias⟩ := h
  induction m with
  | zero => exact ⟨_, (Close.refl _).mono (by simp), fun t _ _ => (biasAtMost_one _ t).mono (by simp)⟩
  | succ m ih =>
    obtain ⟨μ, close', bias'⟩ := ih
    rw [Nat.succ_mul, balanced_add]
    exact ⟨andThen μ ν, (close_andThen close' close).mono (by push_cast; linarith), fun t h1 ht =>
      ((bias' t h1 ht).andThen (bias t h1 ht) (pow_nonneg (hβ t) m)).mono (pow_succ _ _).ge⟩

/-- Further rounds do no harm. -/
theorem HasBiases.more_rounds {b r s : ℕ} {β : ℕ → ℝ} (h : HasBiases (balanced b r) D δ β) (hβ : ∀ t, 0 ≤ β t) (hs : r ≤ s) :
    HasBiases (balanced b s) D δ β := by
  obtain ⟨ν, close, bias⟩ := h
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [balanced_add]
  exact ⟨_, (close_andThen close (Close.refl _)).mono (add_zero _).le, fun t h1 ht =>
    ((bias t h1 ht).andThen (biasAtMost_one _ t) (hβ t)).mono (mul_one _).le⟩

/-- The case in which each of up to `D` plaintexts contributes a factor `β` to the bias. -/
def HasSmallBiases (cipher : Law (Perm V)) (D δ β : ℝ) : Prop := HasBiases cipher D δ (β ^ ·)

theorem HasSmallBiases.repeated {b r : ℕ} (h : HasSmallBiases (balanced b r) D δ β) (hβ : 0 ≤ β) (m : ℕ) :
    HasSmallBiases (balanced b (m * r)) D (m * δ) (β ^ m) := by
  simpa only [HasSmallBiases, pow_right_comm β m] using HasBiases.repeated h (pow_nonneg hβ) m

/-- The sum of the biases is at most a geometric series with ratio `x = N ^ 2 * β`. -/
theorem HasSmallBiases.sum_le (h : HasSmallBiases cipher D δ β) (hD : 0 ≤ D) (hβ : 0 ≤ β) (hx : Fintype.card V ^ 2 * β = x)
    (small : x ≤ 1 / 2) : ∃ μ, Close δ cipher μ ∧ BiasSumAtMost μ ⌊D⌋₊ (2 * x) := by
  obtain ⟨μ, close, bias⟩ := h
  refine ⟨μ, close, (β ^ ·), fun t ht => ⟨by positivity, bias t (mem_Icc.1 ht).1 ((Nat.le_floor_iff hD).1 (mem_Icc.1 ht).2)⟩, ?_⟩
  calc _ ≤ ∑ t ∈ Icc 1 ⌊D⌋₊, x ^ t := sum_le_sum fun t _ => by
        rw [← hx, sq, mul_pow, mul_pow]
        gcongr
        exact_mod_cast Nat.choose_le_pow _ t
    _ ≤ 2 * x := by
        simpa using Real.sum_pow_le_two_mul_pow (s := Icc 1 ⌊D⌋₊) (hx ▸ by positivity) small fun t ht => (mem_Icc.1 ht).1

/-- With twice the rounds, a cipher with small biases is close to an exactly independent one. -/
theorem HasSmallBiases.close_to_independent [DecidableEq V] (h : HasSmallBiases cipher D δ β) (hD : 0 ≤ D) (hβ : 0 ≤ β)
    (hx : Fintype.card V ^ 2 * β = x) (small : x ≤ 1 / 2) :
    ∃ ν, WiseIndependent ⌊D⌋₊ ν ∧ Close (δ + δ + 2 * x) (andThen cipher cipher) ν := by
  obtain ⟨μ, close, sum⟩ := h.sum_le hD hβ hx small
  obtain ⟨ν, independent, dominated⟩ := sum.exists_wiseIndependent sum
  exact ⟨ν, independent, (close_andThen close close).trans (close_of_mass_le dominated)⟩

end FeistelBeyondBirthday
