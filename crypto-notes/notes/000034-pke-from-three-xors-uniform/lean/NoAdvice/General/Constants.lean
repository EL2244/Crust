import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale

/-! # The constants

All sizes are fixed multiples of the *scale* z, as in Three XORs. A table has n = Uz coordinates, a chunk has u = ωz
bits, the weak pseudorandom function has depth D and size 2^(Wz), and the hint problem has size 2^((W + 1)z). The noisy
tables have the bias 2^(-Pz) and save the factor 2^(Λz). Since ω = 2^j grows faster than W and D, which are linear in j,
the ratio Λ/P can be made as large as we like. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Filter Pke Pke.Schemes Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif

/-- Constants that fit together. The numbers m and c are absolute constants of the set systems and the noise system. -/
structure Constants (m c : ℕ) : Type where
  (ω U g W D P Λ z₀ : ℕ)
  two_le : 2 ≤ g
  wide : 2 * m + 2 ≤ ω
  circuits : 64 * (W + 1) * (c * (2 * (D + 11) + 1) + 1) ≤ ω
  bias : 30 * (ω * (c * (2 * (D + 11) + 1)) + 1) ≤ P
  saving : P + Λ ≤ ω * ω
  large : Sig.R + 4 * D + 54 + (enc (ω, g, W, D, P)).size ≤ z₀
  few : ∀ z ≥ z₀, U * z ≤ 2 ^ z
  /-- The tree fits on Uz coordinates. -/
  fits : ∀ z ≥ z₀, ∀ (gpos : 0 < g) (zpos : 0 < z), (sizedShape Sig.ka ω m 3 ω gpos zpos).Fits (n := U * z)
    (sizedFloor Sig.ka ω m 3 ω gpos zpos) Sig.ka ω m 0 g (ω * z)

/-- For large j there are constants with ω = 2^j, U = ω^E and W = x(j + 1), and with any ratio Λ/P. -/
theorem exists_constants (m c : ℕ) : ∃ E, 0 < E ∧ ∀ κ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∀ D ≤ x * (j + 1), ∃ K : Constants m c,
      K.ω = 2 ^ j ∧ K.U = 2 ^ (E * j) ∧ K.g = g ∧ K.W = x * (j + 1) ∧ K.D = D ∧ κ * (K.P + 1) ≤ K.Λ := by
  obtain ⟨E, j₀, Epos, fits⟩ := fits_gen Sig.ka m 3
  refine ⟨E, Epos, fun κ x => ?_⟩
  obtain ⟨j₁, grows⟩ := eventually_atTop.1 (show ∀ᶠ j : ℕ in atTop,
    64 * (x * (j + 1) + 1) * (c * (2 * (x * (j + 1) + 11) + 1) + 1) +
      (κ + 1) * (30 * (c * (2 * (x * (j + 1) + 11) + 1)) + 31) + (2 * m + 2) ≤ 2 ^ j by growth)
  refine ⟨j₀ + j₁, fun j large g two le D deep => ?_⟩
  have room : 64 * (x * (j + 1) + 1) * (c * (2 * (D + 11) + 1) + 1) +
      (κ + 1) * (30 * (c * (2 * (D + 11) + 1)) + 31) + (2 * m + 2) ≤ 2 ^ j :=
    le_trans (by gcongr) (grows j (by omega))
  obtain ⟨P, bias⟩ : ∃ P, 30 * (2 ^ j * (c * (2 * (D + 11) + 1)) + 1) = P := ⟨_, rfl⟩
  have saving : P + κ * (P + 1) ≤ 2 ^ j * 2 ^ j :=
    calc P + κ * (P + 1)
      _ ≤ (κ + 1) * (P + 1) := by rw [add_mul]; omega
      _ ≤ (κ + 1) * (2 ^ j * (30 * (c * (2 * (D + 11) + 1)) + 31)) :=
        Nat.mul_le_mul_left _ (by rw [mul_add (2 ^ j), mul_left_comm (2 ^ j)]; omega)
      _ = 2 ^ j * ((κ + 1) * (30 * (c * (2 * (D + 11) + 1)) + 31)) := mul_left_comm ..
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨z₁, fits⟩ := fits j (by omega) g (by omega) le
  obtain ⟨z₂, few⟩ := eventually_atTop.1 (show ∀ᶠ z : ℕ in atTop, 2 ^ (E * j) * z ≤ 2 ^ z by
    generalize 2 ^ (E * j) = U
    growth)
  exact ⟨{ ω := 2 ^ j, U := 2 ^ (E * j), g, W := x * (j + 1), D, P, Λ := κ * (P + 1)
           z₀ := z₁ + z₂ + (Sig.R + 4 * D + 54 + (enc (2 ^ j, g, x * (j + 1), D, P)).size)
           two_le := two, wide := by omega, circuits := by omega, bias := bias.le, saving, large := Nat.le_add_left ..
           few := fun z _ => few z (by omega), fits := fun z _ _ => fits z (by omega) },
    rfl, rfl, rfl, rfl, rfl, le_rfl⟩

/-! ## The inequalities at the scale z -/

namespace Constants
variable {m c z : ℕ} (K : Constants m c) (large : K.z₀ ≤ z)

/-- The tree at the scale z. -/
def base : Base Sig.ka m :=
  have := K.two_le
  have := K.wide
  have := K.large
  ⟨K.ω, K.g, z, K.U * z, by omega, by omega, K.two_le, by omega, K.fits z large _ _⟩

/-- The garbled circuits have width 2^(32y), where 2^y is the size of the hint problem. -/
abbrev width (z : ℕ) : ℕ := 32 * ((K.W + 1) * z)

theorem circuits_fit (z : ℕ) : 2 * K.width z * (c * (2 * (K.D + 11) + 1)) + 2 * K.width z ≤ K.ω * z :=
  le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right z K.circuits)

theorem saving_le (z : ℕ) : K.P * z + K.Λ * z ≤ K.ω * (K.ω * z) := by
  rw [← add_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right z K.saving

theorem width_le_chunk (z : ℕ) : K.width z ≤ K.ω * z := by
  have := K.circuits_fit z
  omega

theorem scale_le_width (z : ℕ) : z ≤ K.width z := by
  rw [width, add_mul K.W]
  omega

include large

theorem pos : 0 < z := (K.base large).zp

theorem width_le : K.width z ≤ K.U * z := (K.width_le_chunk z).trans (K.base large).u_le

theorem scale_le : z ≤ K.U * z := (K.scale_le_width z).trans (K.width_le large)

theorem depth_le : c * (2 * (K.D + 11) + 1) ≤ K.ω * z :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos ((K.pos large).trans_le (K.scale_le_width z)))).trans
    (Nat.le_of_add_right_le (K.circuits_fit z))

theorem keys_fit : K.W * z + (Sig.R + 2 + 6) ≤ (K.W + 1) * z := by
  have := K.large
  rw [add_mul]
  omega

theorem keys_le_width : K.W * z + (Sig.R + 2 + 6) ≤ K.width z :=
  (K.keys_fit large).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem levels_fit : 4 * (K.D + 11) + 10 ≤ 2 ^ K.width z := by
  have := K.large
  exact le_trans (by omega) ((K.scale_le_width z).trans Nat.lt_two_pow_self.le)

theorem le_chunk {N : ℕ} (le : N ≤ K.ω) : N ≤ K.ω * z := le.trans (Nat.le_mul_of_pos_right _ (K.pos large))

theorem bias_le : 30 * (c * (K.ω * z) * (2 * (K.D + 11) + 1) + 1) ≤ K.P * z := by
  have := K.pos large
  linarith [Nat.mul_le_mul_right z K.bias]

theorem bias_le_coordinates : K.P * z ≤ K.U * z := by
  have short := (K.fits z large (K.base large).gp (K.pos large)).short
  have := K.saving_le z
  omega

theorem coordinates_le : K.U * z ≤ 2 ^ (K.P * z) :=
  (K.few z large).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by have := K.bias; omega)))

end Constants
end NoAdvice
