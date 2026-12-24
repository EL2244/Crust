import TypedPointsForm
/-! Type check: ls_P applies to the instance of inst_P (fast set, abs in round 1). -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv pack16 wL frob unpack wd evF tblS pack om xin fcl fL' fB fC
example (e : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2) (Q) (A : Alg PP OUT Q) (key : ℕ → B) (ws : List K) (J : Fin 20 ↪ Fin 1024)
    (hk : ∀ i < 32, pk key i = unpack (ws.getD (4 + i / 8 % 4) 0) ⟨i % 8, by omega⟩) : True := by
  obtain ⟨xc, fc, sx, sf, hx, hf⟩ := coef_ex
  obtain ⟨cf, ly, sA, sB, sC, sL, h⟩ := inst_P (N := 1024) (l := 20) (by omega) e xc fc sx sf hx hf
  have _s := ls_P (fun e => 116 < lenP 27 e) 6 10 0 9 rfl (.inr rfl) (fun i => Nc i 0 i) cantor_deg _ ly _ (fun ws => (h ws 0).2.1) Q A
  trivial
example : ∀ e < 19, (116 < lenP 27 e ↔ e = 1) ∧ ¬ 116 < lenP 22 e := by decide
end AesProofSig
