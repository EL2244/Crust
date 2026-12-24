import Vrf.Lattice.Proof.Rate.Plain.Laws
import Vrf.Lattice.Proof.Tables
/-! # The premises of `Plain` as finite sums that the kernel evaluates -/
noncomputable section
namespace Vrf.Lattice.Rate
open Finset Real Numeric

theorem band_eq (C : ℕ) (f : ℤ → ℝ) : band C f = ∑ i ∈ range (2 * C + 1), f (i - C) := by
  rw [band, Int.Icc_eq_finset_map, sum_map, show ((C : ℤ) + 1 - -C).toNat = 2 * C + 1 by omega]
  exact sum_congr rfl fun i _ => congrArg f (neg_add_eq_sub ..)
variable {e : Ex} {P : Params} {a : ℤ}
instance {C f} [Reads (∑ i ∈ range (2 * C + 1), f (i - C)) e] : Reads (band C f) e := .via (band_eq C f)
instance {c} [h : Reads (exp (-(c * a ^ 2))) e] : Reads (bell c a) e := h
instance [h : Reads (bell (1 / (2 * P.var)) a) e] : Reads (zWeight P a) e := h
instance [h : Reads (bell (1 / (2 * (P.var / P.κ))) a * if a % 2 = 0 then 1 else (1 + 2⁻¹ ^ P.logμ)⁻¹) e] : Reads (cWeight P a) e := h
instance {f : Table} {s} [h : Reads (logb 2 (2 ^ 16 / f.getD s 0)) e] : Reads (f.cost s) e := h
theorem ratio_le {a b lo m : ℝ} (h0 : 0 < lo) (hb : lo ≤ b) (hm : 0 ≤ m) (h : a ≤ m * lo) : a / b ≤ m :=
  (div_le_iff₀ (h0.trans_le hb)).2 (h.trans (mul_le_mul_of_nonneg_left hb hm))
end Vrf.Lattice.Rate
