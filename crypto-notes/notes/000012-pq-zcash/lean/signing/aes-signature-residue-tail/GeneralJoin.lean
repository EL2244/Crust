import ResidueFormHiding
open Finset Polynomial
namespace AesProofSig
variable {S L P ι X Y Rw Ks α G Λ Q : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks]
  [Fintype α] [Fintype Λ] [AddCommGroup Λ] [Fintype Q] [AddCommGroup Q] {a m q l : ℕ} (pb : PubR S L P ι X Y Rw Ks α a m q)
namespace PubR
variable {pb} (z : pb.LayR l Q)
namespace LayR
/-- join for any coin space of J, test, passing set and event; and W is the only list of degree at most d with the sent part and the stated side condition. -/
theorem joinAny (k : CoinsR L P X G a m pb.n1 pb.n2 l) (hR : G → (Rw ⊕ Ks → S[X]) → Λ) (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (T : pb.TapeR l Λ) (rel : pb.Rel (z.tbl T.1.1.1.2)) :
    (∀ W' : Ks → S[X], (∀ i, (W' i).natDegree ≤ pb.d) → (z.pj fun i => z.co (W' i)) = (z.sent k hR T).2.2.1.2 →
      TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * W' i) = pb.Yv k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 -
        ∑ r, pb.wt k (z.sent k hR T).1.1.2 (.inr r) * pb.pubv r → W' = z.W k T) ∧
    ∀ {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good : Cj → Prop) (c : Cj) (Us : Finset P) (E : Prop), good c → J c ⊆ Us → E →
    Acc (pb.mid (pb.tail J good id (fun p w => (z.rows T w).eval (pb.x p)) Us E) k.τ)
      (pb.trans k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 [mc (z.W k T) c]) := by
  have dr : ∀ s, (z.row T.1.1 s).natDegree + pb.e ≤ pb.d := fun s => by
    have a := z.Dt_deg (z.tbl T.1.1.1.2) s
    have b := z.fp_deg
    have : (z.row T.1.1 s).natDegree ≤ pb.d - pb.e := (natDegree_add_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans ((add_le_add le_rfl ((natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _)
        (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (pow_basis.2 i).le)))).trans (by omega))))
    omega
  have dW : ∀ i, (z.W k T i).natDegree ≤ pb.d := fun i => (natDegree_add_le _ _).trans (max_le (z.mk_deg _)
    (natDegree_sum_le_of_forall_le _ _ fun s _ => natDegree_mul_le.trans
      ((add_le_add (pb.cut_deg _ _ _) le_rfl).trans (by have := dr s; omega))))
  have dg : TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * z.W k T i) = pb.Yv k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 -
        ∑ r, pb.wt k (z.sent k hR T).1.1.2 (.inr r) * pb.pubv r := by
    have := pb.star k _ inj hq rel (TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * z.mk' (T.1.2 i)))
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr] at this
    simp only [W, row]
    rw [TailVanishing.check_eq pb.z pb.ka z.fp z.fp_val]
    simp only [pb.cut_val, z.Dt_val]
    exact eq_sub_of_add_eq ((add_right_comm _ _ _).trans this)
  refine ⟨fun W' h1 h2 h3 => ?_, fun J good c Us E g hU e => pb.mid_acc k _ _ _ _ (.round (.done ⟨⟨fun i => (dW i).trans (by omega), dg⟩, g,
    fun p hp => ⟨p, hU hp, rfl, fun i => ?_⟩, e⟩))⟩
  · have := z.star.1 (a₁ := fun i => z.co (W' i)) (a₂ := fun i => z.co (z.W k T i)) (Prod.ext (by
      simp only [z.mk_co _ (h1 _), z.mk_co _ (dW _)]; rw [h3, dg]) h2)
    funext i; rw [← z.mk_co _ (h1 i), ← z.mk_co _ (dW i), congrFun this i]
  · simp only [W, rows, eval_add, eval_finsetSum, eval_mul, Sum.elim_inl, Sum.elim_inr, id]; rfl

noncomputable def hM (r : ℕ) (Bm : Fin (r + 1) → S[X]) (ex : (Rw ⊕ Ks) × Fin (r + 1) → ℕ) (f : Fin (r + 1) → L × L) (F : Rw ⊕ Ks → S[X]) : L[X] :=
  ∑ k : (Rw ⊕ Ks) × Fin (r+1), Polynomial.C (∑ t, (f t).1 * (f t).2 ^ ex k) * (Bm k.2 * F k.1).map (algebraMap S L)
/-- The whole verifier of the multiplier test accepts sim's prover; mkL, coL are coefficients up to degree d + r. -/
theorem joinM (r : ℕ) (Bm : Fin (r + 1) → S[X]) (hd : ∀ j, (Bm j).natDegree ≤ r) (ex) (mkL : Λ →+ L[X]) (coL : L[X] → Λ)
    (md : ∀ c, (mkL c).natDegree ≤ pb.d + r) (mc' : ∀ R : L[X], R.natDegree ≤ pb.d + r → mkL (coL R) = R)
    (k : CoinsR L P X (Fin (r + 1) → L × L) a m pb.n1 pb.n2 l) (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (T : pb.TapeR l Λ) (rel : pb.Rel (z.tbl T.1.1.1.2)) {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good : Cj → Prop) (c : Cj) (Dom : Finset P)
    (E) (g : good c) (hU : J c ⊆ Dom) (v) (hv : v = z.sent k (fun f F => coL (hM r Bm ex f F)) T) (e : E k.g (mkL v.2.2.2)) :
    Acc (pb.protoM J good id (fun p w => (z.rows T w).eval (pb.x p)) r Bm ex Dom (fun p => (mkL T.2).eval (algebraMap S L (pb.x p))) E)
      (mc () k.g :: mc (⟨mkL v.2.2.2, md _⟩ : {R : L[X] // R.natDegree ≤ pb.d + r}) k.τ :: pb.trans k v.1 v.2.2.1.1 [mc (z.W k T) c]) := by
  subst hv
  refine .round (.round ((z.joinAny k _ inj hq T rel).2 J good c _ _ g (fun p hp => (@mem_filter _ _ (_) _ _).2 ⟨hU hp, ?_⟩) e))
  have dr := (z.join k (fun f F => coL (hM r Bm ex f F)) inj hq T rel univ mem_univ).1
  simp only [sent, map_add]
  rw [mc', MultiplierTest.Passes, eval_add, add_comm, hM, eval_finsetSum]
  · congr 1
    exact sum_congr rfl (fun k _ => by rw [eval_mul, eval_C, eval_map_apply, eval_mul]; rfl)
  · refine natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_C_mul_le _ _).trans ?_)
    rw [natDegree_map]
    exact natDegree_mul_le.trans (by have := hd k.2; have := dr k.1; omega)
/-- The same for the test with masks in the coefficients mk'. -/
theorem joinP {n η : ℕ} (σ : Rw ⊕ Ks ≃ Fin n) (k : CoinsR L P X (Fin (η + n - 1) → S) a m pb.n1 pb.n2 l) (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (T : pb.TapeR l (Fin η → Fin (pb.d + 1) → S)) (rel : pb.Rel (z.tbl T.1.1.1.2)) {Cj : Type} [Fintype Cj] (J : Cj → Finset P) (good : Cj → Prop) (c : Cj) (Dom : Finset P)
    (E) (g : good c) (hU : J c ⊆ Dom) (v)
    (hv : v = z.sent k (fun g F (i : Fin η) => z.co (∑ j : Fin n, Polynomial.C (g ⟨i + j, by omega⟩) * F (σ.symm j))) T) (e : E k.g fun i => z.mk' (v.2.2.2 i)) :
    Acc (pb.protoP J good σ Dom (fun p j => (z.rows T (σ.symm j)).eval (pb.x p)) (fun p i => (z.mk' (T.2 i)).eval (pb.x p)) E)
      (mc () k.g :: mc (⟨fun i => z.mk' (v.2.2.2 i), fun _ => z.mk_deg _⟩ : {R : Fin η → S[X] // ∀ i, (R i).natDegree ≤ pb.d}) k.τ ::
        pb.trans k v.1 v.2.2.1.1 [mc (z.W k T) c]) := by
  subst hv
  refine .round (.round ?_)
  simp only [Equiv.symm_apply_apply]
  refine (z.joinAny k _ inj hq T rel).2 J good c _ _ g (fun p hp => (@mem_filter _ _ (_) _ _).2 ⟨hU hp, fun i => ?_⟩) e
  have dr := (z.join k (fun _ _ => (0 : Fin η → Fin (pb.d + 1) → S)) inj hq T rel univ mem_univ).1
  simp only [sent, map_add, Pi.add_apply]
  rw [z.mk_co _ (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (dr _))]
  simp [hank, eval_finsetSum, add_comm]
end LayR
end PubR
end AesProofSig
#print axioms AesProofSig.PubR.LayR.joinAny
#print axioms AesProofSig.PubR.LayR.joinM
#print axioms AesProofSig.PubR.LayR.joinP
