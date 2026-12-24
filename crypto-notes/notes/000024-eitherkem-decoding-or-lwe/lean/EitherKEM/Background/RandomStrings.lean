import EitherKEM.Definitions.LWEComponent
import Shared.Probability.Basic
import Shared.Probability.Part
/-!
# Strings as numbers, and the parts of a random string
-/
noncomputable section
namespace EitherKEM.LWE
open Function ShannonKEM.KEM
open Complexity (binEquiv num num_bin)
open ShannonKEM (Bit Bits)
open OneInstance (Zq)
variable {ι α β : Type} {k : ℕ}

@[simp] theorem unpack_pack (y : ι → Zq) : unpack (pack y) = y := funext fun i =>
  (congrArg Nat.cast (num_bin (b := 13) ((y i).val_lt.trans (by decide)))).trans (ZMod.natCast_zmod_val _)

/-- The chance of guessing a random string. -/
theorem pr_bits_eq [Fintype α] (x : Bits α) : (unif (Bits α)).pr (· = x) = 1 / 2 ^ Fintype.card α := by
  classical
  simp [pr_unif_eq]

variable [Finite ι] [Finite α] [Finite β]

/-- Random strings are random numbers. -/
theorem law_numbers {γ : Type} (f : (ι → ℕ) → γ) :
    law (fun r : ι → Bits (Fin k) => f (num ∘ r)) = law fun r : ι → Fin (2 ^ k) => f fun i => r i :=
  law_equiv (.piCongrRight fun _ => (binEquiv k).symm) fun r : ι → Fin (2 ^ k) => f fun i => r i

/-- The two parts of a random string are independent. -/
theorem ex_append (φ : Bits (α ⊕ β) → ℝ) :
    (unif _).ex φ = (unif (Bits α)).ex fun a => (unif (Bits β)).ex fun b => φ (a ⧺ b) := by
  rw [← ex_unif_equiv (Equiv.sumArrowEquivProdArrow α β Bit).symm, ex_unif_pair]
  rfl

/-- So are the parts of many random strings. -/
theorem ex_append_family (φ : (ι → Bits (α ⊕ β)) → ℝ) :
    (unif _).ex φ = (unif (ι → Bits α)).ex fun a => (unif (ι → Bits β)).ex fun b => φ fun i => a i ⧺ b i :=
  (ex_unif_equiv ((Equiv.piCongrRight fun _ : ι => Equiv.sumArrowEquivProdArrow α β Bit).trans
    (Equiv.arrowProdEquivProdArrow ..)).symm φ).symm.trans (ex_unif_pair _)

/-- Distinct bits of a random string form a random table. -/
theorem law_table {place : ι × α → β} (distinct : Injective place) :
    law (fun (x : Bits β) i a => x (place (i, a))) = unif (ι → Bits α) :=
  (law_comp (law_restrict (Ω := Bit) distinct) (Equiv.curry ι α Bit)).trans (law_bijective (Equiv.bijective _))

end EitherKEM.LWE
