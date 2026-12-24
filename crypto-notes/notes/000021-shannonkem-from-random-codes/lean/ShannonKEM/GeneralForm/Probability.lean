import ShannonKEM.Definitions.Bits
/-!
# Rational means

The failure bound and the theorem on classical attackers are proved in a more general form than the
one in which they are stated. The files of this folder define that form, and the folders `Correctness`,
`Bridge` and `ManyKeys` derive the statements from it. So none of this has to be trusted.

Every random choice is uniform on a finite type, and every probability is a rational number, so that
the kernel can evaluate the final bounds.
-/
noncomputable section
namespace ShannonKEM
open Classical
variable {α : Type}

/-- The mean of `f` under the uniform distribution. It is Mathlib's `𝔼 a, f a`, but does not mention an
enumeration of `α`. This matters for types as large as that of all hash functions. -/
def avg (f : α → ℚ) : ℚ := (∑ᶠ a, f a) / Nat.card α

/-- The indicator of `p`. -/
def ind (p : Prop) : ℚ := if p then 1 else 0

/-- The probability of `E` under the uniform distribution. -/
def Pr (E : α → Prop) : ℚ := avg fun a => ind (E a)

/-- The vectors with exactly `t` ones. -/
def OfWeight (κ : Type) (t : ℕ) : Type := {e : κ → Bit // Nat.card {j // e j = 1} = t}

instance {κ : Type} [Finite κ] {t : ℕ} : Fintype (OfWeight κ t) := @Fintype.ofFinite _ Subtype.finite

end ShannonKEM
