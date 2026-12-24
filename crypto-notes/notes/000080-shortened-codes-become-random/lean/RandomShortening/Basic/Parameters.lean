import Shared.LinearAlgebra.Logb

/-!
# The parameters of the proof

The proof uses only the orders of magnitude of five numbers. With `n` kept positions, `N` and `D = 2 ^ ℓ` are powers of
`n`, so `ℓ` is of order `log n`. Dimensions go up to `2 ^ κ`, a field element takes `a` bits, and the bias is `2⁻ᵍ`.
-/

noncomputable section

namespace RandomShortening

/-- Parameters that suit the field `F`. -/
structure Params (F : Type) where
  (N ℓ κ a g : ℕ)
  card_le : Nat.card F ≤ 2 ^ a
  ℓ_large : 10 ^ 10 ≤ ℓ
  /-- There is room for all the rounds. -/
  pow_le_κ : ℓ ^ 8 ≤ κ
  /-- A run loses a fraction of about `(κ + a) / g` of the entropy. This keeps the loss below the gain of a round. -/
  le_g : (κ + a) * ℓ ^ 6 ≤ g
  g_le_N : 100 * g ≤ N
  N_pow_le : N ^ 100 ≤ 2 ^ ℓ

namespace Params

variable {F : Type} (p : Params F)

/-- The observer's lists have at most `2 ^ D` entries. Every other polynomial bound is a power of `D`. -/
@[irreducible] def D : ℕ := 2 ^ p.ℓ

/-- The bias. -/
def β : ℝ := 2⁻¹ ^ p.g

/-- A small probability that is still far above the bias times the dimension. -/
def chance : ℝ := 2⁻¹ ^ (3 * p.κ)

theorem D_eq : p.D = 2 ^ p.ℓ := by rw [D]

theorem N_pow_le_D : p.N ^ 100 ≤ p.D := p.D_eq ▸ p.N_pow_le

theorem ℓ_le_κ : p.ℓ ≤ p.κ := (Nat.le_self_pow (by decide) _).trans p.pow_le_κ

theorem add_le_g : 10 ^ 10 * (p.κ + p.a) ≤ p.g := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (p.ℓ_large.trans (Nat.le_self_pow (by decide) _))).trans p.le_g

theorem N_le_D : p.N ≤ p.D := (Nat.le_self_pow (by decide) _).trans p.N_pow_le_D

/-- The parameters in increasing order. -/
theorem sizes : 10 ^ 10 ≤ p.ℓ ∧ p.ℓ ≤ p.κ ∧ 10 ^ 10 * (p.κ + p.a) ≤ p.g ∧ 100 * p.g ≤ p.N ∧ p.N ≤ p.D :=
  ⟨p.ℓ_large, p.ℓ_le_κ, p.add_le_g, p.g_le_N, p.N_le_D⟩

theorem sizes_real :
    (10 : ℝ) ^ 10 ≤ p.ℓ ∧ (p.ℓ : ℝ) ≤ p.κ ∧ (10 : ℝ) ^ 10 * (p.κ + p.a) ≤ p.g ∧ (100 : ℝ) * p.g ≤ p.N ∧ (p.N : ℝ) ≤ p.D := by
  exact_mod_cast p.sizes

theorem D_large : 10 ^ 10 ≤ p.D := by have := p.sizes; omega

theorem D_pos : 0 < p.D := by have := p.sizes; omega

theorem D_large_real : (10 : ℝ) ^ 10 ≤ p.D := by exact_mod_cast p.D_large

theorem D_pos_real : (0 : ℝ) < p.D := by exact_mod_cast p.D_pos

theorem β_pos : 0 < p.β := by unfold β; positivity

theorem chance_pos : 0 < p.chance := by unfold chance; positivity

/-- The bias is below every fixed power of `1 / D`. -/
theorem β_le_inv_pow {c : ℕ} (hc : c ≤ 10 ^ 10) : p.β ≤ (p.D : ℝ)⁻¹ ^ c := by
  have : p.ℓ * c ≤ p.g := (Nat.mul_le_mul_left _ hc).trans (by have := p.sizes; omega)
  rw [D_eq, Nat.cast_pow, ← inv_pow, ← pow_mul, Nat.cast_ofNat]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this

theorem β_le : p.β ≤ 1 / 100 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := p.sizes; omega : 7 ≤ p.g)).trans (by norm_num)

theorem chance_small : 2 ^ p.κ * p.chance ≤ 1 / 8 ∧ 4 * p.β ≤ p.chance := by
  have sizes := p.sizes
  constructor
  · calc 2 ^ p.κ * p.chance ≤ 2 ^ p.κ * 2⁻¹ ^ (p.κ + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
      _ = 1 / 8 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  · calc 4 * p.β ≤ 4 * 2⁻¹ ^ (3 * p.κ + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
      _ = p.chance := by rw [Params.chance, pow_add]; ring

end Params

end RandomShortening
