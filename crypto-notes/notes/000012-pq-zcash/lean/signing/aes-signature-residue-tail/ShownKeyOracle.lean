import RandomOracleLayer
import MultiplierTestProtocol
/-! Fair coin readers exist. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes

/-- A coin set whose size divides the number of outputs has a fair reader. -/
theorem fair_reader {Out C : Type} [Fintype Out] [Nonempty Out] [Fintype C] (h : Fintype.card C ∣ Fintype.card Out) :
    ∃ f : Out → C, ∀ P, pr (fun o => P (f o)) = pr P := by
  obtain ⟨k, hk⟩ := h
  have k0 : (k : ℚ) ≠ 0 := by
    have := Fintype.card_ne_zero (α := Out)
    exact_mod_cast fun z : k = 0 => this (by rw [hk, z, mul_zero])
  let e : Out ≃ Fin k × C := Fintype.equivOfCardEq (by simp [hk, mul_comm])
  refine ⟨fun o => (e o).2, fun P => ?_⟩
  rw [pr_equiv e fun p => P p.2, pr_prod fun (_ : Fin k) c => P c]; simp [k0]

end AesProofSig
#print axioms AesProofSig.fair_reader
