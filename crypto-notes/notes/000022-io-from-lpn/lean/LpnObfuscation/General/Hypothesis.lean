import LpnObfuscation.General.Hint
import LpnObfuscation.General.Pads
import LpnObfuscation.General.Shallow
import LpnObfuscation.ThreeXors.Theorems

/-! # The three objects give the hypothesis of the construction -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography
open Generic (Large Setting U)

/-- The paper's `27 c*`. The formal proof of Three XORs has `c* = 256`. -/
irreducible_def margin : ℕ := 27 * 256

variable {G : GateSet} {κ c₀ W j z L : ℕ}

/-- Every setting leaves room for the tree. -/
theorem tree_fits (large : Large κ c₀) (setting : Setting c₀ W j) :
    Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j := by
  obtain ⟨-, _, segments, exponent⟩ := large
  have := Nat.mul_le_mul_right j exponent
  calc _ ≤ c₀ * (c₀ * j + 2 * c₀) := Nat.mul_le_mul segments (by omega)
    _ = c₀ ^ 2 * (j + 2) := by ring
    _ ≤ 2 ^ j := setting.2.2.1

/-- **Proposition 8.1.** Matrices with low rank at two scales, one for each size of blocks, give pads. -/
theorem pads_of_two_scales (large : Large κ c₀) (setting : Setting c₀ W j) (hz : 0 < z) {τ Λ f₀ : ℕ}
    (hτ : 2 ^ margin * (τ + 2) ≤ 2 ^ j) (hΛ : Λ + margin ≤ 2 ^ j * z) (hf₀ : f₀ ≤ 2 ^ j * z)
    (matrix : ∀ f, f₀ ≤ f → f ≤ 2 * (U κ j * z) →
      HasTwoScaleMatrix G (U κ j * z) f (2 ^ (τ * f + 2 ^ j * z)) (2 ^ Λ) (L + 2 ^ j * z + 1)) :
    Quoted.Pads G κ (2 ^ j) z (U κ j * z) (2 ^ L) (Generic.inv L) := by
  have margin₁ : 256 * (Nat.log2 2 + 2) ^ 3 = margin := by rw [margin_def]; decide
  have margin₂ : 256 * (2 + 1) ^ 3 = margin := by rw [margin_def]; decide
  have room : Generic.Room κ j z (U κ j * z) 2 (τ + 1) Λ :=
    ⟨large.1, tree_fits large setting, hz, le_rfl, two_pos, by rwa [margin₁], by rwa [margin₂]⟩
  have loss : Generic.inv L = (2 ^ (2 ^ j * z) : ℕ) * Generic.inv (L + 2 ^ j * z) := by
    simp only [Generic.inv, Nat.cast_pow, pow_add, Nat.cast_mul]
    field_simp
  rw [loss]
  refine Quoted.identity_gives_pads G _ _ _ _ 2 τ Λ f₀ _ _ room hf₀ fun f lower upper => ?_
  generalize U κ j * z = n at *
  obtain ⟨θ, uniform, low⟩ := matrix f lower upper
  obtain ⟨r, draw, possible, uniform⟩ := uniform.exists_coins (f := fun M => M)
  refine ⟨r, fun k a o x => draw k (a, o) x, uniform.flat (L.le_add_right _), fun k p distinct a => ?_⟩
  obtain ⟨e, identity⟩ := (low _ (possible k)).identity ⟨p, distinct⟩ a
  refine ⟨fun c x _ => e c x, fun o => ?_⟩
  obtain ⟨V, h, blind, sums⟩ := identity o
  refine ⟨V, h, fun ι i x _ _ same => blind ι i x same, fun x y => (sums x y).trans ?_⟩
  simp only [← Quoted.prod_eq]
  exact congrArg₂ (· + ·) (Quoted.sum_eq ..).symm (Quoted.sum_eq ..).symm

/-- A shallow cipher gives a shallow generalized weak PRF (Definition 8.2), once its key is hidden by a one-time pad. -/
theorem weakPrf_of_shallow_cipher {n w : ℕ} (h : HasShallowCipher G (2 ^ (4 * n + 3)) (2 ^ (w - 2)) W (L + 2))
    (hw : 2 ≤ w) : Quoted.ShallowWeakPrf G n w W L :=
  h.weakPrf ((pow_add 2 2 (w - 2)).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))

/-- The hint problem (Definition 8.4) is at least as hard as any generalized hint problem of its size. -/
theorem hint_of_circular_security {y : ℕ} (h : HasCircularSecurity G (2 ^ y) ((2 ^ y) ^ 3) L) :
    Quoted.HintIsHard G y L := fun solved => by
  obtain ⟨R, _, _, _, v, T, φ, few, circuit, small, hard⟩ := h
  obtain ⟨e, he⟩ := exists_isRenaming R
  exact hard (.of_onStrings he (Quoted.hint_is_universal G _ _ _ T _ _ _
    ((Bridges.hasCircuit_iff _).2 (hasCirc_onStrings circuit he)) few small solved))

end LpnObfuscation
