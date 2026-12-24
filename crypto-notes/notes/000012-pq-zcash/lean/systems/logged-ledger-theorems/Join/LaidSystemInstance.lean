import Join.CircuitToLayout
/-! The byte map as c times the trace, packing of two bytes a cell onto every assignment, and the field tower E, B, L of sizes 2^8, 2^16, 2^128. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

section
variable {E B L : Type} [Field E] [Field B] [Field L] [Algebra (ZMod 2) B] [Algebra (ZMod 2) L] [Algebra B L]
  [IsScalarTower (ZMod 2) B L] [Algebra E B] [Fintype E] [Fintype B] [Fintype L]
/-- The byte map is c times the trace to E, on the classes 0 and 8. -/
theorem beta_trace (hE : Fintype.card E = 256) (h2 : finrank E B = 2) (je : Fin 2 → Fin (finrank (ZMod 2) B))
    (hj : ∀ j, (je j).1 = 8 * j) (c : E) (t : B) :
    algebraMap E B ((c • Algebra.trace E B) t) = ∑ j, algebraMap E B c * (frob (ZMod 2) B L).φ (je j) t := by
  have p : ∀ j, (frob (ZMod 2) B L).φ j t = t ^ 2 ^ j.1 := fun j => (frob_pow (ZMod 2) B j t).trans (by rw [ZMod.card])
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul, FiniteField.algebraMap_trace_eq_sum_pow, h2, Nat.card_eq_fintype_card, hE]
  simp [p, hj, sum_range_succ, mul_add]
/-- With a = Tr θ and c a = 1, two bytes a cell reach every assignment, whatever the spare cells. -/
theorem pack_onto (h2 : finrank E B = 2) {Cs Sp : Type} {θ : B} {c : E}
    (ca : c * Algebra.trace E B θ = 1) (v : Cs × Bool → E) (sp : Sp → B) :
    bytes (c • Algebra.trace E B) (fun z => Sum.inl z.1) (fun z => if z.2 then 1 else θ + algebraMap E B (Algebra.trace E B θ))
      (Sum.elim (fun i => algebraMap E B (v (i, false)) + algebraMap E B (v (i, true)) * θ) sp) = v := by
  have : CharP B 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) B).injective 2
  have tr : ∀ t, algebraMap E B (Algebra.trace E B t) = t + FiniteField.frobeniusAlgEquivOfAlgebraic E B t := fun t => by
    rw [FiniteField.algebraMap_trace_eq_sum_pow, h2]; simp [sum_range_succ]
  exact bytes_onto (FiniteField.frobeniusAlgEquivOfAlgebraic E B).toRingEquiv (AlgEquiv.commutes _)
    (by rw [tr, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]; rfl) ca _
    (fun t => by rw [LinearMap.smul_apply, smul_eq_mul, map_mul, tr]; rfl) v sp
end
/-- The field tower E, B, L exists. -/
theorem tower : ∃ (E B L : Type) (_ : Field E) (_ : Field B) (_ : Field L) (_ : Algebra (ZMod 2) B) (_ : Algebra (ZMod 2) L)
    (_ : Algebra B L) (_ : IsScalarTower (ZMod 2) B L) (_ : Algebra E B) (_ : Algebra E L) (_ : Fintype E) (_ : Fintype B)
    (_ : Fintype L), Fintype.card E = 256 ∧ Fintype.card B = 2 ^ 16 ∧ Fintype.card L = 2 ^ 128 := by
  let E := GaloisField 2 8
  let B := FiniteField.Extension E 2 2
  have : CharP B 2 := charP_of_injective_algebraMap (algebraMap E B).injective 2
  let L := FiniteField.Extension B 2 8
  have e : Nat.card E = 256 := GaloisField.card 2 8 (by omega)
  have b : Nat.card B = 2 ^ 16 := (FiniteField.natCard_extension E 2 2).trans (by rw [e]; norm_num)
  have l : Nat.card L = 2 ^ 128 := (FiniteField.natCard_extension B 2 8).trans (by rw [b]; norm_num)
  exact ⟨E, B, L, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ((algebraMap B L).comp (algebraMap E B)).toAlgebra, .ofFinite _, .ofFinite _, .ofFinite _,
    Fintype.card_eq_nat_card.trans e, Fintype.card_eq_nat_card.trans b, Fintype.card_eq_nat_card.trans l⟩
end LoggedLedger.ApprovalProof
