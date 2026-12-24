import ResidueFormHiding
/-! The verifier's weights and claim in closed form on Pub, and honest messages. -/
open Finset Polynomial
namespace AesProofSig
variable {S L P ι X Y G : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] {n κ a m q l : ℕ} (pb : Pub S L P ι X Y n κ a m q)
namespace Pub
variable (k : CoinsR L P X G a m pb.n1 pb.n2 l) (t : Fin n → S[X])
noncomputable def fd (A : Cube m → ι → Form L ((Fin n ⊕ Y) × Cube κ)) := ∑ b, eqv k.c b • atr pb.hp k.r (A b)
noncomputable def q0 (i : Fin q) : L := (Phi pb.hp (eqv k.τ.2) k.τ.1 (fun i b h => pb.ew t (pb.A i b h))
  (fun i b h => pb.ev t (pb.B i b h)) (fun i b h => pb.ev t (pb.C i b h)) /ₘ Lagrange.nodal univ pb.hp).coeff i
noncomputable def z0 : Fin m → L × L := zcM (eqv k.τ.2) m k.τ.1 k.c (fun i b => atr pb.hp k.r fun h => pb.ew t (pb.A i b h))
  (fun i b => atr pb.hp k.r fun h => pb.ev t (pb.B i b h)) fun i b => atr pb.hp k.r fun h => pb.ev t (pb.C i b h)
noncomputable def pw := (Lagrange.nodal univ pb.hp).eval k.r • ∑ i, k.r ^ i.1 • pb.ζq i +
  ∑ i, ((k.c i - k.τ.1 i) • (pb.ζ i).1 + (k.c i ^ 2 - k.τ.1 i) • (pb.ζ i).2)
noncomputable def Gf (i : Cube a) := (k.χ * eqv k.τ.2 i) • pb.fd k (pb.A i) + pb.pa i
noncomputable def f0 (ε : Cube a → L) :=
  ∑ i, ε i • pb.fd k (pb.B i) + k.χ • (pb.pw k - ∑ i, eqv k.τ.2 i • pb.fd k (pb.C i)) + pb.Pi
noncomputable def f1 (ε : Cube a → L) := dC (pb.n1 + 1) pb.φ k.δ1 (pb.f0 k ε).1 +
  ∑ y, k.θ y • Sum.elim (fun i => (pb.Gf k i).1) (fun x => (pb.Lin x).1) y
noncomputable def wt (ε : Cube a → L) (u : (Fin n ⊕ Y) × Cube κ) : L := dC pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k ε) u 0
noncomputable def eps (i : Cube a) : L := pb.ew t (pb.Gf k i)
/-- mbar, eps, o. -/
noncomputable def msgs : FrontR L a m q pb.n1 pb.n2 :=
  (((fun i => pb.q0 k t i + pb.ev t (pb.ζq i), fun i => pb.z0 k t i + (pb.ev t (pb.ζ i).1, pb.ev t (pb.ζ i).2)), pb.eps k t),
   (dM (pb.sym t) pb.n2 (pb.n1 + 1) pb.φ k.δ1 (pb.f0 k (pb.eps k t)).1,
    dM (pb.sym t) 0 pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k (pb.eps k t))))
noncomputable def c0 : L := ∑ i, pb.ew t (pb.pa i) * pb.ev t (pb.fd k (pb.B i)) + pb.ev t pb.Pi
noncomputable def Yv (s : FrontR L a m q pb.n1 pb.n2) (c' : L) : L :=
  dY pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 s.2.2 (dY (pb.n1 + 1) pb.φ k.δ1 s.2.1
    (c' + k.χ * ((Lagrange.nodal univ pb.hp).eval k.r * ∑ i, s.1.1.1 i * k.r ^ i.1 +
      ∑ i, ((k.c i - k.τ.1 i) * (s.1.1.2 i).1 + (k.c i ^ 2 - k.τ.1 i) * (s.1.1.2 i).2)) - (pb.f0 k s.1.2).2) +
    ∑ y, k.θ y * Sum.elim (fun i => s.1.2 i - (pb.Gf k i).2) (fun x => -(pb.Lin x).2) y)
def trans (s : FrontR L a m q pb.n1 pb.n2) (c' : L) (tl : List (Any × Any)) : List (Any × Any) :=
  mc s.1.1.1 k.r :: (List.ofFn (fun i => mc (s.1.1.2 i) (k.c i)) ++ mc c' k.χ :: mc s.1.2 () ::
    (List.ofFn (fun i : Fin pb.n1 => mc (s.2.1 i.castSucc) (k.δ1 i.castSucc)) ++
      mc (s.2.1 (Fin.last _)) (k.δ1 (Fin.last _), k.θ) :: (List.ofFn (fun i => mc (s.2.2 i) (k.δ2 i)) ++ tl)))
lemma cl_acc (fn s c' tl) (ρ : Fin κ → L) (g : Fin κ → L × L)
    (h : Acc (fn (fun r => mle ρ fun j => pb.wt k s.1.2 (r, j)) ρ (last κ ρ (pb.Yv k s c') g)) tl) :
    Acc (pb.mid fn k.τ) (pb.trans k s c' (List.ofFn (fun i => mc (g i) (ρ i)) ++ tl)) :=
  .round (zc_acc _ _ _ _ _ _ _ _ _ _ _ _ (.round (.round (joint_acc _ _ _ _ _ _ _ _ _ _ _ (desc_acc _ _ _ _ _ _ _ _
    (cs_acc _ _ _ _ _ _ _ h))))))
lemma dY_add (T : L) : ∀ (n : ℕ) ψ (δ o : Fin n → L) y, dY n ψ δ o (y + T) = dY n ψ δ o y + T
  | 0, _, _, _, _ => rfl
  | n + 1, ψ, δ, o, y => by rw [dY, dY, ← dY_add T n]; congr 1; ring
theorem star (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (rel : pb.Rel t) (T : L) :
    ∑ u, pb.wt k (pb.eps k t) u * pb.sym t u + T = pb.Yv k (pb.msgs k t) (pb.c0 k t + T) := by
  set Φ := Phi pb.hp (eqv k.τ.2) k.τ.1 (fun i b h => pb.ew t (pb.A i b h)) (fun i b h => pb.ev t (pb.B i b h))
    (fun i b h => pb.ev t (pb.C i b h)) with hΦ
  have at' : ∀ f : ι → L, (Lagrange.interpolate univ pb.hp f).eval k.r = atr pb.hp k.r f := fun f =>
    (ev_atr pb.hp LinearMap.id k.r f).symm
  have dI : ∀ f : ι → L, (Lagrange.interpolate univ pb.hp f).natDegree ≤ q := fun f => by
    have := Lagrange.degree_interpolate_le (s := univ) f inj.injOn
    rw [card_univ, hq] at this
    exact natDegree_le_of_degree_le (by simpa using this)
  have d : Φ.natDegree ≤ 2 * q := by
    refine natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ((dI _).trans (by omega)))
    rw [two_mul]; exact add_le_add (dI _) (dI _)
  obtain ⟨Qp, hQ⟩ : Lagrange.nodal univ pb.hp ∣ Φ := by
    rw [Lagrange.nodal_eq]
    refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun h => dvd_iff_isRoot.2 ?_
    simp only [IsRoot.def, hΦ, Phi, eval_finsetSum, eval_mul, eval_C, eval_sub,
      Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ h), rel.1, sub_self, mul_zero, sum_const_zero]
  have hq0 : ∀ i, pb.q0 k t i = Qp.coeff i := fun i => by
    rw [q0, ← hΦ, hQ, mul_divByMonic_cancel_left _ Lagrange.nodal_monic]
  have hQe : Qp.eval k.r = ∑ i : Fin q, Qp.coeff i * k.r ^ i.1 := by
    by_cases h : Qp = 0
    · simp [h]
    rw [hQ, natDegree_mul Lagrange.nodal_ne_zero h, Lagrange.natDegree_nodal, card_univ, hq] at d
    rw [eval_eq_sum_range' (n := q) (by omega), Finset.sum_range]
  have h1 := congrArg (eval k.r) hQ
  rw [eval_mul, hQe] at h1
  simp only [hΦ, Phi, eval_finsetSum, eval_mul, eval_C, eval_sub, at'] at h1
  have h2 := zc_ok (eqv k.τ.2) m k.τ.1 k.c (fun i b => atr pb.hp k.r fun h => pb.ew t (pb.A i b h))
    (fun i b => atr pb.hp k.r fun h => pb.ev t (pb.B i b h)) fun i b => atr pb.hp k.r fun h => pb.ev t (pb.C i b h)
  have fdv : ∀ (f : Form L ((Fin n ⊕ Y) × Cube κ) →ₗ[L] L) A,
      mle k.c (fun b => atr pb.hp k.r fun h => f (A b h)) = f (pb.fd k A) := fun f A => by simp [mle, fd, atr]
  simp only [fdv] at h2
  rw [h1] at h2
  have h4 : pb.ev t (pb.f0 k (pb.eps k t)) = _ := os_id (pb.ev t) (pb.ew t) (eqv k.τ.2) pb.pa pb.Pi
    (fun i => pb.fd k (pb.A i)) (fun i => pb.fd k (pb.B i)) (fun i => pb.fd k (pb.C i)) (pb.pw k) k.χ
  rw [← h2] at h4
  have h5 : lin (pb.sym t) pb.φ (pb.n2 + (pb.n1 + 1)) (pb.f0 k (pb.eps k t)).1 =
      pb.ev t (pb.f0 k (pb.eps k t)) - (pb.f0 k (pb.eps k t)).2 := by
    rw [show pb.n2 + (pb.n1 + 1) = pb.n2 + 1 + pb.n1 by ring]; exact eq_sub_iff_add_eq.2 rfl
  have h6 : ∀ f, lin (pb.sym t) ((pb.φ ^ 2 ^ pb.n1) ^ 2) pb.n2 f.1 = pb.ew t f - f.2 := fun f => eq_sub_iff_add_eq.2 rfl
  have h7 := dY_ok (pb.sym t) 0 pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k (pb.eps k t))
  have h8 := dY_ok (pb.sym t) pb.n2 (pb.n1 + 1) pb.φ k.δ1 (pb.f0 k (pb.eps k t)).1
  rw [pow_succ 2, pow_mul] at h8
  rw [show ∑ u, pb.wt k (pb.eps k t) u * pb.sym t u = _ from Eq.trans (by
    simp only [lin, wt, pow_zero, range_one, sum_singleton, RingAut.one_apply]) h7.symm, ← dY_add, Yv, zero_add]
  refine congrArg _ ?_
  rw [f1, lin_add, lin_sum, ← h8, add_right_comm, ← dY_add, h5, h4]
  refine congrArg₂ _ (congrArg _ ?_) (sum_congr rfl fun y _ => congrArg _ ?_)
  · simp only [c0, msgs, pw, map_add, map_smul, map_sum, smul_eq_mul, hq0, z0, Prod.fst_add, Prod.snd_add, add_mul, mul_add,
      sum_add_distrib, mul_comm (k.r ^ _)]
    ring
  · rcases y with i | x
    · exact h6 _
    · exact (h6 _).trans (by rw [rel.2, zero_sub]; rfl)

end Pub
end AesProofSig
#print axioms AesProofSig.Pub.cl_acc
#print axioms AesProofSig.Pub.star
