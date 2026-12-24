import Join.ClosedForms
import Join.LaidSystemInstance
/-! The formulas for parts and weights; the premises of the closed forms can be met. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
namespace Lay
variable {B L D I S J Je G0 Gp Wc Qc : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype D]
  [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (r : ∀ σ, Y.gates.Rs σ) (θ : Coin2 L S J Je)
/-- La_u = Σ θ_s L_u(r_s) -/
noncomputable def La (g : G0 ⊕ Gp) : L := ∑ σ, θ.1.1 σ * lag Y.p g (r σ : L)
/-- The weight of a cell in W. -/
noncomputable def cw (c : Wc ⊕ (Cl Je J × Gp) ⊕ Qc) : L := ∑ p, Y.dl θ p * Y.a r p (Y.cell.symm c).1 (Y.cell.symm c).2
theorem cw_eq (c) : Y.cw r θ c = ∑ q, θ.1.2 q * (Y.τ.ψ (Y.tw q)).symm (∑ σ, θ.1.1 σ * Y.wgt (r σ) q c) := by
  simp only [cw, dl, dstruct, a, Fintype.sum_prod_type, Equiv.refl_apply, Prod.mk.eta, Equiv.apply_symm_apply, map_sum, map_mul,
    mul_sum, mul_assoc]
theorem cw_wire (a) : Y.cw r θ (.inl a) = ∑ q, θ.1.2 q * (Y.τ.ψ (Y.tw q)).symm
    (∑ g, algebraMap B L (Y.co q g a) * Y.La r θ (.inl g) + ∑ σ, θ.1.1 σ * Y.ex (r σ) q a) := by
  rw [cw_eq]
  refine sum_congr rfl fun q _ => congrArg _ (congrArg _ ?_)
  simp only [wgt, La, Sum.elim_inl, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]
end Lay

namespace Forms
variable {E B L D I S J Gc Gs Gp V Wc Qc Tm : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra B L] [Algebra E B]
  [Algebra E L] [Fintype E] [Fintype B] [Fintype L] [Fintype D] [Fintype I] [Fintype S] [Fintype J] [Fintype Gc]
  [Fintype Gs] [Fintype Gp] [Fintype V] [Fintype Wc] [Fintype Qc] [Fintype Tm]
  (F : Forms E B L J V Wc Tm m) (Z : Circ E L V Gc m) (Y : Lay B L D I S J (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m)
/-- The lift of a form: E-linear on the lifts of wires, a constant a to θ a. -/
def up (w : Wc → B) (f0 : E) (f : V → E) : B := F.θ * algebraMap E B f0 + ∑ v, algebraMap E B (f v) * (F.mu v * w (F.cel v))
/-- What gate u gives to the part of class q. -/
noncomputable def term (w : Wc → B) (u : Gc) : Cl (Fin 2) J → B :=
  Sum.elim (fun j => F.c * Y.τ.φ (Y.je j) (F.up w (Z.x0 u) (Z.xa u))) (Sum.elim
    (fun j => F.al (F.n j % 8) * Y.τ.φ j (F.mu (Z.out u) * w (F.cel (Z.out u))))
    fun j => F.ga (F.n j % 8) * Y.τ.φ j (F.mu (Z.out u) * w (F.cel (Z.out u))) + F.two 7 j * Y.τ.φ j (F.up w (Z.x0 u) (Z.xa u)))
end Forms

/-- On Frobenius classes the premises hold for any circuit, lifts and ports, with β = c Tr and any θ of trace 1/c. -/
theorem exists_forms {E B L D I S Gc Gs Gp V Wc Qc : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B]
    [Algebra (ZMod 2) L] [Algebra B L] [IsScalarTower (ZMod 2) B L] [Algebra E B] [Algebra E L] [Fintype E] [Fintype B]
    [Fintype L] [Fintype V] (hE : Fintype.card E = 256) (hB : Fintype.card B = 2 ^ 16) (Z : Circ E L V Gc m)
    (Y : Lay B L D I S (Fin (finrank (ZMod 2) B)) (Fin 2) (Gc ⊕ Gs) Gp Wc Qc m) (hτ : Y.τ = frob (ZMod 2) B L)
    (hj : ∀ j, (Y.je j).1 = 8 * j) {c : E} {θ : B} (ca : c * Algebra.trace E B θ = 1) (cel : V → Wc) (mu : V → B)
    (port : Fin m → L) : ∃ F : Forms E B L (Fin (finrank (ZMod 2) B)) V Wc (Option V) m,
      F.OK Z Y (c • Algebra.trace E B) ∧ F.θ = θ ∧ F.cel = cel ∧ F.mu = mu ∧ F.port = port := by
  have f16 : finrank (ZMod 2) B = 16 := Nat.pow_right_injective le_rfl (by
    simpa [hB] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := B)).symm)
  have h2 : finrank E B = 2 := Nat.pow_right_injective (show 2 ≤ 256 by omega) (by
    simpa [hB, hE] using (Module.card_eq_pow_finrank (K := E) (V := B)).symm)
  have : CharP B 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) B).injective 2
  have : CharP E 2 := (algebraMap E B).charP (algebraMap E B).injective 2
  let _ : Algebra (ZMod 2) E := ZMod.algebra E 2
  have f8 : finrank (ZMod 2) E = 8 := Nat.pow_right_injective le_rfl (by
    simpa [hE] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := E)).symm)
  obtain ⟨la, hla⟩ := frob_span (K := ZMod 2) (L := E) (Z.Lin.symm.toAddMonoidHom.toZModLinearMap 2)
  have p : ∀ j t, (frob (ZMod 2) B L).φ j t = t ^ 2 ^ j.1 := fun j t => (frob_pow (ZMod 2) B j t).trans (by rw [ZMod.card])
  refine ⟨⟨finCongr f16, algebraMap E B c, θ, fun j => if h : j < finrank (ZMod 2) E then la ⟨j, h⟩ else 0, cel, mu,
    fun i o => o.elim (Z.c0 i + port i) (Z.ca i), fun o => o.elim 1 0, fun o v => if o = some v then 1 else 0, port⟩,
    ⟨hτ ▸ p, hj, fun t => ?_, ca, fun v => ((hla v).1).trans ?_, fun i => by simp, fun i v => by simp⟩, rfl, rfl, rfl, rfl⟩
  · rw [beta_trace (L := L) hE h2 Y.je hj, Fin.sum_univ_two, p, p, hj, hj, mul_add]
    norm_num
  · rw [← f8, sum_range]
    exact sum_congr rfl fun j _ => congrArg₂ _ (by simp) ((frob_pow (ZMod 2) E j v).trans (by rw [ZMod.card]))
end LoggedLedger.ApprovalProof
