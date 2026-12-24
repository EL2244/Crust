import Join.ApprovalRow
import Join.CircuitRelation
import Join.ShortLink
/-! End to end: the approval's relation c = P(k) + M F(z) under the approval's IOP. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

variable {E B L H D U I S J Je G0 Gp Wc Qc St Pt Ω V Gc K K' O : Type} {m : ℕ} [Field E] [Field B] [Field L] [Algebra B L]
  [Algebra E L] [Fintype B] [Fintype L] [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J]
  [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc] [Fintype St] [Fintype Pt] [Fintype Ω] [Fintype V]
  [Fintype Gc] [Fintype O] [Nonempty (G0 ⊕ Gp)] {Y : Lay B L D I S J Je G0 Gp Wc Qc m} {Z : Circ E L V Gc m}
  {rk : Gc → ℕ} (o : Z.Ord rk) (P : Z.Block K (Fin m)) (F : Z.Block K' O) (Mx : (O → L) →ₗ[L] Fin m → L) (c : Fin m → L)
  {c0 : Fin m → L} {ca : Fin m → V → L} (cl : ∀ v i, c0 i + ∑ a, v a • ca i a = P.form v i + Mx (F.form v) i - c i)
  /- by', hY: from lay_of_circ -/
  (by' : (Wc → B) → V → E) (hY : ∀ w, Y.Rel w ↔ Circ.Holds { Z with c0 := c0, ca := ca } (by' w))
include o cl hY
/-- Every opening (k, z) is laid: the prover has wires in the relation (then Lay.complete, Lay.hides apply). -/
theorem Lay.laid (onto : Function.Surjective by') (dj : Disjoint P.A F.A) (k : K → E) (z : K' → E)
    (h : c = P.fn k + Mx (F.fn z)) : ∃ w, Y.Rel w ∧ by' w ∘ P.key = k ∧ by' w ∘ F.key = z := by
  obtain ⟨v, hv, e⟩ := Circ.rows_of o P F Mx c cl dj k z h
  obtain ⟨w, rfl⟩ := onto v
  exact ⟨w, (hY w).2 hv, e⟩
end LoggedLedger.ApprovalProof
