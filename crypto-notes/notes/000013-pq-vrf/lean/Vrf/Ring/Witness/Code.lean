import Vrf.Ring.Statement.Code
import Vrf.Vole.Gadget.Main
/-! # The parameters of the code are those of the page -/
namespace Vrf.Ring.Code
open Polynomial Vrf.Vole Vrf.Math

theorem fits : Crt.fits (fun _ => 11) moduli := by decide +kernel
theorem fit : Crt.Fit 121 (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places := by
  have := Crt.fit_of_fits fits
  rwa [show ∑ _ : Fin 11, 11 = 121 by simp] at this
theorem exact : G.Exact := fit.exact
theorem basis : LinearIndependent (ZMod 2) fun n : Fin 128 => (Gf.ofWord (2 ^ n.val) : Gf 128) := by
  refine Fintype.linearIndependent_iff.2 fun y h t => ?_
  have : (Gf.ev (Crt.ofBits 128 y) : Gf 128) = 0 := by
    simpa only [Crt.ofBits_apply, map_sum, map_smul, ← Gf.ev_poly, poly_two_pow] using h
  rw [← Crt.coeff_ofBits y t, ← Gf.rep_ev_of_lt (Crt.degree_ofBits y), this, map_zero, coeff_zero]
theorem card_bits (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n :=
  (Fintype.card_congr (BitVec.equivFin (m := n)).toEquiv).trans (Fintype.card_fin _)
theorem card_chal [Fintype G.Chal] : Fintype.card G.Chal = 2 ^ 121 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  exact congrArg _ (by convert fit.card_lead)
/-- **The setup of the code meets the premise of the lemmas.** -/
theorem small : setup.Small where
  exact := exact
  basis := basis
  field := Gf.card
  work := by
    have : ∀ I, @Fintype.card setup.G.Chal I = 2 ^ 121 := @card_chal
    rw [this]; show 9 * 2 ^ 7 * 2 ^ 128 ≤ 3 * 2 ^ 121 * 2 ^ 16; norm_num
  seed := card_bits 128
  sent := by convert card_bits 128
  salt := by convert card_bits 256
  digest := by convert card_bits 256
  com := card_bits 256
  groups := show 0 < 11 by omega
end Vrf.Ring.Code
