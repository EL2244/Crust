import Foundations.Notions.Encryption
import Foundations.Notions.TwoModuli

/-! # Chosen-ciphertext security at all large parameters

Encryption secure at size `2 ^ (log t) ^ β`, above every polynomial for `β > 1`, from a pseudorandom function in
a class, alone or with worst-case hardness of counting satisfying assignments modulo 2. -/

noncomputable section
namespace Notions
open Filter

/-- Hardness of parity-SAT for formulas of polynomial size. There is a `d` such that, for all large `v`, no
circuit with `2 ^ v ^ σ` gates always computes the parity of the number of satisfying assignments from the
code of a De Morgan formula on `v` variables of depth `d log v` (a full binary tree with negations at the
leaves). -/
def ParitySatHard (σ : ℝ) : Prop :=
  ∃ d, ∀ᶠ v : ℕ in atTop, ¬∃ (L : ℕ) (A : Bits (Fin L) → Bits Unit), HasCircuit A (2 ^ ⌊(v : ℝ) ^ σ⌋₊) ∧
    ∀ φ : Threshold (Fin v) 2 (d * v.log2), A (φ.code.getD · 0) () = ∑ x, φ.val x

/-- There is a single efficient scheme encrypting bits such that, for all large `t` and
`S = 2 ^ (log t) ^ β`, it is correct outside a fraction `1 / S` of the keys and has chosen-ciphertext
security at size `S`. -/
def EncryptionAtLevel (Eff : Efficiency) (β : ℝ) : Prop :=
  ∃ E : StringEncryption 1, (Eff E.key ∧ Eff E.enc ∧ Eff E.dec) ∧
    ∀ᶠ t : ℕ in atTop, E.CCAAt t (2 ^ ⌈Real.logb 2 t ^ β⌉₊)

/-- A subexponentially secure PRF in the class together with hardness of parity-SAT at size `2 ^ v ^ σ`,
`σ > 1 / 2`, gives encryption at every level `β < 2 σ`. -/
def EncryptionFromParitySat (Class : Family → Prop) (Eff : Efficiency) : Prop :=
  ∀ (F : Family) (σ : ℝ), 1 / 2 < σ → Class F → SubexponentiallySecure F → ParitySatHard σ →
    ∀ β < 2 * σ, EncryptionAtLevel Eff β

/-- A PRF in the class that is secure at size `2 ^ n ^ δ` with `δ > 1 / 2` gives, with no further assumption,
encryption at every level `β < 2 δ`. -/
def EncryptionFromPRF (Class : Family → Prop) (Eff : Efficiency) : Prop :=
  ∀ (F : Family) (δ : ℝ), 1 / 2 < δ → Class F → F.Secure δ → ∀ β < 2 * δ, EncryptionAtLevel Eff β

end Notions
