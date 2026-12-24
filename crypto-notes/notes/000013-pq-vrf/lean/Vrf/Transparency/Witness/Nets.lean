import Vrf.Transparency.Main.AsconNets
import Vrf.Transparency.Main.AesNet
import Vrf.Transparency.Main.Labels
/-! # Witnesses for the circuits -/
noncomputable section
namespace Vrf.Transparency.Witness
open Nets Vrf.Math Function

/-- The Ascon circuit accepts the labels of two inputs exactly when the inputs are equal. -/
theorem ascon_rows {long} (o e : Gen (KeyBit long → ZMod 2) F320) (ho : o.odd = true) (he : e.odd = false) (u u' : F320) :
    (Net.circuit _ _ rotation_layered (gamma o e, delta o e)).Accepts (uncurry (cond · e.k o.k))
      (spell ![label E o u, label E e u']) ↔ u = u' :=
  (rotation_accepts _ _ _ _).trans ((row_iff E o e ho he _ _).trans (by
    simp [(label_bijective E o).1.eq_iff, (label_bijective E e).1.eq_iff]))
/-- So does the AES circuit. -/
theorem aes_rows (g g' : BlockGen (BitVec 128) Block) (u u' : Block) :
    (Net.circuit _ _ aes_layered (g.β + g'.β)).Accepts (fun j => roundBits (cond j.1 g'.k g.k) j.2)
      (uncurry (cond · (blockLabel aesPerm g' u') (blockLabel aesPerm g u))) ↔ u = u' :=
  (aes_accepts _ (cond · g'.k g.k) _).trans (((exact_block CharTwo.add_self_eq_zero aesPerm g g').2.2 _ _).trans (by
    simp [(blockLabel_bijective aesPerm g).1.eq_iff, (blockLabel_bijective aesPerm g').1.eq_iff]))
/-- Each key, name and points give exactly one anchor that passes. -/
theorem anchor_rows {Key F Sh S : Type} [Field F] [AddCommGroup Sh] (C : Anchored.Cipher Key F Sh) (p : Alternating.Pub S F) (k)
    (c h₀ h₁ h₂ : F) : ∃! a : F × F, C.anchorOk p k ⟨a.1, a.2, c, h₀, h₁, h₂⟩ :=
  ⟨(C.E k (p.α * (c + C.E (C.r k h₀) h₂) + p.β), C.E (C.r k h₀) h₁), ⟨rfl, rfl⟩, fun _ h => Prod.ext h.2.symm h.1.symm⟩

end Vrf.Transparency.Witness
