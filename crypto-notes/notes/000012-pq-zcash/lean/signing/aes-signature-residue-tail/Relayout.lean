import ByteFormatPoints
open Finset Polynomial
namespace AesProofSig
open AesBytes
/-- Any layout can be given another graded basis and another projection. -/
theorem relay {S L P ι X Y Rw Ks α Q Q' : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype Y] [Fintype Rw] [Fintype Ks] [DecidableEq Ks]
    [Fintype α] [AddCommGroup Q] [AddCommGroup Q'] {a m q l : ℕ} (pb : PubR S L P ι X Y Rw Ks α a m q) (z : pb.LayR l Q)
    (N : Fin (pb.d + 1) → S[X]) (hN : ∀ t, (N t).degree = t.1) (pj : (Ks → Fin (pb.d + 1) → S) →+ Q')
    (st : Function.Bijective fun W : Ks → Fin (pb.d + 1) → S => (TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * ∑ c, W i c • N c), pj W)) :
    ∃ z' : pb.LayR l Q', z'.tbl = z.tbl ∧ (∀ c, z'.mk' c = ∑ t, c t • N t) ∧ z'.pj = pj ∧ z'.fp = z.fp ∧ z'.Dt = z.Dt := by
  obtain ⟨b1, b2⟩ := basis_ok N hN
  obtain ⟨mk, hm, mi⟩ : ∃ mk : (Fin (pb.d + 1) → S) →ₗ[S] S[X], (∀ c, mk c = ∑ t, c t • N t) ∧ Function.Injective mk :=
    ⟨Fintype.linearCombination S N, Fintype.linearCombination_apply S N, b1.fintypeLinearCombination_injective⟩
  simp only [← hm] at st
  have md : ∀ c, (mk c).natDegree ≤ pb.d := fun c => hm c ▸ natDegree_sum_le_of_forall_le _ _ fun t _ =>
    (natDegree_smul_le _ _).trans (Nat.le_of_lt_succ (b2 t))
  have ij : Function.Injective (z.co.comp mk) := fun c c' h => mi (by
    rw [← z.mk_co _ (md c), ← z.mk_co _ (md c')]; exact congrArg _ h)
  obtain ⟨E, hE⟩ : ∃ E : (Fin (pb.d + 1) → S) ≃ₗ[S] (Fin (pb.d + 1) → S), ∀ c, E c = z.co (mk c) :=
    ⟨LinearEquiv.ofBijective _ (Finite.injective_iff_bijective.1 ij), fun _ => rfl⟩
  refine ⟨⟨z.tbl, z.Wc, z.fix, z.sA, z.sB, z.sC, z.sL, z.hq, z.hz, z.ha, z.k1, z.k2, z.hPi, z.r1, z.r2, z.Dt, z.fp, z.Dt_val, z.Dt_deg, z.fp_val,
    z.fp_ne, z.fp_deg, pj, mk, E.symm.toLinearMap.comp z.co, fun c => ?_, md, fun W h => ?_, st⟩, rfl, hm, rfl, rfl, rfl⟩
  · show E.symm (z.co (mk c)) = c
    rw [← hE, E.symm_apply_apply]
  · show mk (E.symm (z.co W)) = W
    rw [← z.mk_co _ (md _), ← hE, E.apply_symm_apply, z.mk_co _ h]
end AesProofSig
#print axioms AesProofSig.relay
