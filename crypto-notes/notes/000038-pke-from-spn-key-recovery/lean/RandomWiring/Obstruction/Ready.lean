import RandomWiring.GoodNetworks
import RandomWiring.Obstruction.Defs
import RandomWiring.Obstruction.LargeBlocks
import RandomWiring.Recovery

/-! # The two fault attacks on a large good network -/

namespace RandomWiring

variable {F : Type} [Words F] {a h : ℕ}

/-- All that the fault attacks need apart from the recovery procedures. -/
structure Network.Ready (N : Network F a h) (r : ℕ) (f : ℕ → State F a h → State F a h) (Z₀ C : ℕ) (P : Windows) :
    Prop where
  admissible : Admissible N.S N.M
  good : N.Good C P
  C_pos : 1 ≤ C
  cipher : N.Evaluable r f Z₀
  size : Z₀ ≤ 2 ^ a ^ P.H₂
  ordered : P.Ordered r
  large : P.Large F a h

variable {N : Network F a h} {r Z₀ C e₁ e₂ : ℕ} {f : ℕ → State F a h → State F a h} {P : Windows} {δ : ℝ}

/-- A procedure whose switch fits into a gadget comes with a fault for that switch. -/
theorem Notices.exists_faults {n e d Z H ℓ : ℕ} {U : Bottom a h}
    (notices : Notices F δ n e d Z) (gadget : N.CarriesFaults C H U) (three_le : 3 ≤ a) (C_pos : 1 ≤ C)
    (fits : (C * e : ℝ) ≤ H) (le : ℓ + H ≤ r) :
    ∃ μ, μ ≤ a ^ H ∧ Nonempty (Faults N r ℓ H μ e U) ∧ HasRecoveryProcedure F n μ e d Z δ := by
  obtain ⟨μ, μ_pos, e_pos, μ_le, procedure⟩ := notices
  have fits : C * e ≤ H := by exact_mod_cast fits
  refine ⟨μ, ?_, gadget r ℓ μ e μ_pos e_pos μ_le fits le, procedure⟩
  calc μ ≤ a ^ e := μ_le.trans (Nat.pow_le_pow_left (by omega) e)
    _ ≤ a ^ H := Nat.pow_le_pow_right (by omega) ((Nat.le_mul_of_pos_left e C_pos).trans fits)

theorem Network.Ready.attack_of_two_gadgets (ready : N.Ready r f Z₀ C P) (J_eq : P.J = 10 * P.H₁) (δ_nonneg : 0 ≤ δ)
    (lower : Notices F δ (blockLength F a h) e₁ (cipherDepth F a r) (2 ^ a ^ (20 * P.H₂)))
    (upper : Notices F δ (blockLength F a h) e₂ (cipherDepth F a r) (3 * Z₀))
    (fits₁ : (C * e₁ : ℝ) ≤ P.H₁) (fits₂ : (C * e₂ : ℝ) ≤ P.H₂) :
    Nonempty (FaultAttack N r f P.ends (2 ^ a ^ (24 * P.H₁)) (δ + δ)) := by
  obtain ⟨adm, ⟨U₁, U₂, controls, gadget₁, gadget₂⟩, C_pos, cipher, size, ordered, large⟩ := ready
  have inside : P.ℓ₁ + P.H₁ ≤ r := ordered.lower_lt.le.trans (Nat.le_of_add_right_le ordered.upper_le)
  obtain ⟨μ₁, μ₁_le, ⟨faults₁⟩, lower⟩ := lower.exists_faults gadget₁ adm.three_le C_pos fits₁ inside
  obtain ⟨μ₂, μ₂_le, ⟨faults₂⟩, upper⟩ := upper.exists_faults gadget₂ adm.three_le C_pos fits₂ ordered.upper_le
  exact faultAttack_of_two_gadgets adm cipher size controls ordered large J_eq faults₁ μ₁_le faults₂ μ₂_le δ_nonneg
    lower upper

theorem Network.Ready.attack_of_one_gadget (ready : N.Ready r f Z₀ C P) (halfway : P.ℓ₂ ≤ 2 * P.J + P.H₁)
    (upper : Notices F δ (blockLength F a h) e₂ (cipherDepth F a r) (3 * Z₀)) (fits : (C * e₂ : ℝ) ≤ P.H₂) :
    Nonempty (FaultAttack N r f {P.ℓ₂, P.ℓ₂ + P.H₂} (2 ^ a ^ (P.J + 6 * P.H₁)) δ) := by
  obtain ⟨adm, ⟨U₁, U₂, controls, -, gadget⟩, C_pos, cipher, size, ordered, large⟩ := ready
  obtain ⟨μ, μ_le, ⟨faults⟩, upper⟩ := upper.exists_faults gadget adm.three_le C_pos fits ordered.upper_le
  exact faultAttack_of_one_gadget adm cipher size controls ordered large halfway faults μ_le upper

end RandomWiring
