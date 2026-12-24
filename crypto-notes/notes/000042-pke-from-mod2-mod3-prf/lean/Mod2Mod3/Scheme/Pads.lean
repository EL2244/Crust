import Mod2Mod3.Scheme.GeneralConstruction
import Mod2Mod3.Scheme.Pads.FromLookups

/-! # (Pads), from lookup matrices

A product may have N^(1/11) factors, and the pointers may be almost as long as the N bits of an address. The scale z is then
so close to N that the ratio U = N/z hardly counts, and (K U)^10 stays below z. -/

namespace Mod2Mod3
open Pke Filter Pke.GeneralProof
open Pke.IndependentFactors (Sig.ka)

theorem padsExist_of_lookupMatrices {K b : ℕ → ℕ} {α γ : ℝ} (few : UpExp K (1 / 11)) (short : UpExp b α) (α_lt : α < 1)
    (matrices : ∀ᶠ N : ℕ in atTop, LookupMatrix N (K N) (b N) (⌊(N : ℝ) ^ γ⌋₊ + N)) : PadsExist γ := by
  obtain ⟨α', above, below⟩ := exists_between (max_lt α_lt (show (120 / 121 : ℝ) < 1 by norm_num))
  rw [max_lt_iff] at above
  have scale := lowExp_floor_rpow (show 0 ≤ α' by linarith [above.2])
  refine ⟨α', below, fun q => ?_⟩
  obtain ⟨j₀, pads⟩ := eventually_atTop.1 (pads_of_lookupMatrix (κ := Sig.ka) (by unfold Sig.ka; omega) q)
  filter_upwards [matrices, eventually_gt_atTop ((2 ^ j₀) ^ q), short.eventually_le scale above.1,
    few.eventually_lt LowExp.id (by norm_num),
    (((few.add_const (by norm_num) 1).mul (UpExp.id.div scale)).pow 10).eventually_le scale (by push_cast; linarith [above.2]),
    scale.eventually_pos] with N matrix large short few room scale_pos j z eq wide scale_le
  have j_ge : j₀ ≤ j := not_lt.1 fun lt =>
    not_le.2 large (wide.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos lt.le) q))
  have ratio : U j ≤ N / ⌊(N : ℝ) ^ α'⌋₊ := (Nat.le_div_iff_mul_le scale_pos).2 ((Nat.mul_le_mul_left _ scale_le).trans eq.le)
  have pads := pads j j_ge (L := ⌊(N : ℝ) ^ γ⌋₊) (few.trans_le wide)
    (((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ratio) 10).trans room).trans scale_le)
  rw [show Generic.U Sig.ka j * z = N from eq] at pads
  exact pads (matrix.mono (short.trans scale_le) le_rfl)

end Mod2Mod3
