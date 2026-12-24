import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.Scheme.Requirements
import BlockCiphers.SchemeSecurity.PseudorandomTables.NoPropertyAgainstForms
import Foundations.Circuit.OnBits
import Foundations.Prob.Characters
import Foundations.Prob.Pairwise

/-! The scheme of note 000018 needs only a hard hint problem and that no natural property rejects all short sums of products. This
file gives its security in that form, with fractions as exponents. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers
open Pke Pke.WeakPrfs Filter ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat'

/-- A hard hint problem and a pseudorandom short sum of products give encryption. -/
theorem encryption_of_sums_of_products {u v p q : ℕ} (v0 : 0 < v) (vu : v < u) (q0 : 0 < q) (le : p * v < u * q)
    (H : HardAt ((u : ℝ) / v)) (T : ThreeXors.NoPropertyAgainstSums (u + 1) 1) : ThreeXors.Encryption p q := by
  have one := one_lt (a := u) v0 vu
  have lt := frac_lt (a := u) (b := v) v0 q0 le
  have more : u * 1 < (u + 1) * v := by rw [Nat.mul_one]; exact Nat.le_mul_of_pos_right (u + 1) v0
  obtain ⟨_, ⟨_, hα, hw⟩, hT⟩ := tableAt'_of_noNatural one_pos one (frac_lt (a := u + 1) (b := 1) one_pos v0 more) T
  exact encryption q0 (encryption_of_table hT hw hα H one lt one lt)

end BlockCiphers
