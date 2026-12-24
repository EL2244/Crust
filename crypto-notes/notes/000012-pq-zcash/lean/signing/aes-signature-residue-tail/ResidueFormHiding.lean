import ResidueTailSoundness
/-! Hiding for the second form: its prover, on the same public data as the soundness theorems for that form. -/
open Finset Polynomial
namespace AesProofSig
structure CoinsR (L P X G : Type) (a m n1 n2 l : ℕ) where
  g : G
  τ : (Fin m → L) × (Fin a → L)
  r : L
  c : Fin m → L
  χ : L
  δ1 : Fin (n1 + 1) → L
  θ : Cube a ⊕ X → L
  δ2 : Fin n2 → L
  J : Fin l ↪ P
abbrev FrontR (L : Type) (a m q n1 n2 : ℕ) :=
  (((Fin q → L) × (Fin m → L × L)) × (Cube a → L)) × ((Fin (n1 + 1) → L) × (Fin n2 → L))

variable {S L P ι X Y Rw Ks α G Λ Q : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype P] [DecidableEq P]
  [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Rw] [DecidableEq Rw] [Fintype Ks] [DecidableEq Ks]
  [Fintype α] [Fintype Λ] [AddCommGroup Λ] [Fintype Q] [AddCommGroup Q] {a m q l : ℕ} (pb : PubR S L P ι X Y Rw Ks α a m q)
namespace PubR
variable (k : CoinsR L P X G a m pb.n1 pb.n2 l) (t : Rw × α → L)
noncomputable def fd (A : Cube m → ι → Form L (Rw × α ⊕ Y)) := ∑ b, eqv k.c b • atr pb.hp k.r (A b)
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
noncomputable def wt (ε : Cube a → L) (u : Rw × α ⊕ Y) : L := dC pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k ε) u 0
noncomputable def eps (i : Cube a) : L := pb.ew t (pb.Gf k i)
/-- mbar, eps, o. -/
noncomputable def msgs : FrontR L a m q pb.n1 pb.n2 :=
  (((fun i => pb.q0 k t i + pb.ev t (pb.ζq i), fun i => pb.z0 k t i + (pb.ev t (pb.ζ i).1, pb.ev t (pb.ζ i).2)), pb.eps k t),
   (dM (Sum.elim t pb.pubv) pb.n2 (pb.n1 + 1) pb.φ k.δ1 (pb.f0 k (pb.eps k t)).1,
    dM (Sum.elim t pb.pubv) 0 pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k (pb.eps k t))))
/-- c' less the S-term. -/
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
lemma mid_acc (fn s c' tl) (h : Acc (fn (pb.wt k s.1.2) (pb.Yv k s c')) tl) : Acc (pb.mid fn k.τ) (pb.trans k s c' tl) :=
  .round (zc_acc _ _ _ _ _ _ _ _ _ _ _ _ (.round (.round (joint_acc _ _ _ _ _ _ _ _ _ _ _ (desc_acc _ _ _ _ _ _ _ _ h)))))
lemma dY_add (T : L) : ∀ (n : ℕ) ψ (δ o : Fin n → L) y, dY n ψ δ o (y + T) = dY n ψ δ o y + T
  | 0, _, _, _, _ => rfl
  | n + 1, ψ, δ, o, y => by rw [dY, dY, ← dY_add T n]; congr 1; ring
theorem star (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (rel : pb.Rel t) (T : L) :
    ∑ u, pb.wt k (pb.eps k t) u * Sum.elim t pb.pubv u + T = pb.Yv k (pb.msgs k t) (pb.c0 k t + T) := by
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
  have fdv : ∀ (f : Form L (Rw × α ⊕ Y) →ₗ[L] L) A,
      mle k.c (fun b => atr pb.hp k.r fun h => f (A b h)) = f (pb.fd k A) := fun f A => by simp [mle, fd, atr]
  simp only [fdv] at h2
  rw [h1] at h2
  have h4 : pb.ev t (pb.f0 k (pb.eps k t)) = _ := os_id (pb.ev t) (pb.ew t) (eqv k.τ.2) pb.pa pb.Pi
    (fun i => pb.fd k (pb.A i)) (fun i => pb.fd k (pb.B i)) (fun i => pb.fd k (pb.C i)) (pb.pw k) k.χ
  rw [← h2] at h4
  have h5 : lin (Sum.elim t pb.pubv) pb.φ (pb.n2 + (pb.n1 + 1)) (pb.f0 k (pb.eps k t)).1 =
      pb.ev t (pb.f0 k (pb.eps k t)) - (pb.f0 k (pb.eps k t)).2 := by
    rw [show pb.n2 + (pb.n1 + 1) = pb.n2 + 1 + pb.n1 by ring]; exact eq_sub_iff_add_eq.2 rfl
  have h6 : ∀ f, lin (Sum.elim t pb.pubv) ((pb.φ ^ 2 ^ pb.n1) ^ 2) pb.n2 f.1 = pb.ew t f - f.2 := fun f => eq_sub_iff_add_eq.2 rfl
  have h7 := dY_ok (Sum.elim t pb.pubv) 0 pb.n2 ((pb.φ ^ 2 ^ pb.n1) ^ 2) k.δ2 (pb.f1 k (pb.eps k t))
  have h8 := dY_ok (Sum.elim t pb.pubv) pb.n2 (pb.n1 + 1) pb.φ k.δ1 (pb.f0 k (pb.eps k t)).1
  rw [pow_succ 2, pow_mul] at h8
  rw [show ∑ u, pb.wt k (pb.eps k t) u * Sum.elim t pb.pubv u = _ from Eq.trans (by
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

/-- Layout: forms of the circuit read cells in Wc, where tbl is fixed; each pad is a linear form at index 0
(phi^(2^s) of it in Pi) that reads its entry of the front tape. Dt lifts elements to rows; fp vanishes at the
points z b and at no place. mk, co are coefficients; pj drops the omitted symbols. -/
structure LayR (l : ℕ) (Q : Type) [AddCommGroup Q] where
  tbl : FrontR L a m q pb.n1 pb.n2 → Rw × α → L
  Wc : Set (Rw × α ⊕ Y)
  fix : ∀ u, Sum.inl u ∈ Wc → ∀ f f', tbl f u = tbl f' u
  sA : ∀ i b h, (pb.A i b h).1 ∈ supp Wc
  sB : ∀ i b h, (pb.B i b h).1 ∈ supp Wc
  sC : ∀ i b h, (pb.C i b h).1 ∈ supp Wc
  sL : ∀ x, (pb.Lin x).1 ∈ supp Wc
  hq : ∀ i, (pb.ζq i).1 ∈ LinearMap.range pad0 ∧ ∀ f, pb.ev (tbl f) (pb.ζq i) = f.1.1.1 i
  hz : ∀ i, (pb.ζ i).1.1 ∈ LinearMap.range pad0 ∧ (pb.ζ i).2.1 ∈ LinearMap.range pad0 ∧
    ∀ f, (pb.ev (tbl f) (pb.ζ i).1, pb.ev (tbl f) (pb.ζ i).2) = f.1.1.2 i
  ha : ∀ i, (pb.pa i).1 ∈ LinearMap.range pad0 ∧ ∀ f, pb.ew (tbl f) (pb.pa i) = f.1.2 i
  k1 : Fin (pb.n1 + 1) → Rw × α ⊕ Y → L
  k2 : Fin pb.n2 → Rw × α ⊕ Y → L
  hPi : pb.Pi.1 = ∑ s, padAt pb.φ s.1 (k1 s) + ∑ s, padAt pb.φ (s.1 + (pb.n1 + 1)) (k2 s)
  r1 : ∀ f s, ∑ u, k1 s u * Sum.elim (tbl f) pb.pubv u = f.2.1 s
  r2 : ∀ f s, ∑ u, k2 s u * Sum.elim (tbl f) pb.pubv u = f.2.2 s
  Dt : (Rw × α → L) → Rw → S[X]
  fp : S[X]
  Dt_val : ∀ t s b, aeval (pb.z b) (Dt t s) = t (s, b)
  Dt_deg : ∀ t s, (Dt t s).natDegree + pb.e ≤ pb.d
  fp_val : ∀ b, aeval (pb.z b) fp = 0
  fp_ne : ∀ p, fp.eval (pb.x p) ≠ 0
  fp_deg : fp.natDegree + l + pb.e ≤ pb.d
  pj : (Ks → Fin (pb.d + 1) → S) →+ Q
  mk' : (Fin (pb.d + 1) → S) →ₗ[S] S[X]
  co : S[X] →ₗ[S] (Fin (pb.d + 1) → S)
  co_mk : ∀ c, co (mk' c) = c
  mk_deg : ∀ c, (mk' c).natDegree ≤ pb.d
  mk_co : ∀ W : S[X], W.natDegree ≤ pb.d → mk' (co W) = W
  star : Function.Bijective fun W => (TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * mk' (W i)), pj W)

/-- tau, pads, low parts, the S_i, masks. -/
abbrev TapeR (l : ℕ) (Λ : Type) := ((((Rw → S) × FrontR L a m q pb.n1 pb.n2) × (Rw → Fin l → S)) × (Ks → Fin (pb.d + 1) → S)) × Λ
/-- (mbar, eps, o), rows at J, (c', W less the omitted symbols), R. -/
abbrev SentR (l : ℕ) (Q Λ : Type) := FrontR L a m q pb.n1 pb.n2 × (Rw → Fin l → S) × (L × Q) × Λ
variable {pb} (z : pb.LayR l Q) (hR : G → (Rw ⊕ Ks → S[X]) → Λ)
namespace LayR
noncomputable def row (T : ((Rw → S) × FrontR L a m q pb.n1 pb.n2) × (Rw → Fin l → S)) (s : Rw) : S[X] :=
  z.Dt (z.tbl T.1.2) s + z.fp * (monomial l (T.1.1 s) + ∑ i, T.2 s i • Polynomial.X ^ i.1)
noncomputable def rows (T : pb.TapeR l Λ) : Rw ⊕ Ks → S[X] := Sum.elim (z.row T.1.1) fun i => z.mk' (T.1.2 i)
noncomputable def W (T : pb.TapeR l Λ) (i : Ks) : S[X] :=
  z.mk' (T.1.2 i) + ∑ s, pb.cut (fun r => pb.wt k (pb.eps k (z.tbl T.1.1.1.2)) (.inl r)) i s * z.row T.1.1 s
noncomputable def sent (T : pb.TapeR l Λ) : pb.SentR l Q Λ :=
  (pb.msgs k (z.tbl T.1.1.1.2), fun s i => (z.row T.1.1 s).eval (pb.x (k.J i)),
    (pb.c0 k (z.tbl T.1.1.1.2) + TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * z.mk' (T.1.2 i)), z.pj fun i => z.co (z.W k T i)),
    hR k.g (z.rows T) + T.2)

lemma msgs_inj : Function.Injective fun f => pb.msgs k (z.tbl f) := fun f f' h => by
  have fx : ∀ u ∈ z.Wc, Sum.elim (z.tbl f) pb.pubv u = Sum.elim (z.tbl f') pb.pubv u := by
    rintro (u | y) h; exacts [z.fix u h _ _, rfl]
  have sf : ∀ {A : Cube m → ι → Form L (Rw × α ⊕ Y)}, (∀ b i, (A b i).1 ∈ supp z.Wc) → (pb.fd k A).1 ∈ supp z.Wc := fun h => by
    simp only [fd, atr, Prod.fst_sum, Prod.smul_fst]
    exact sum_mem fun b _ => Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (h b i))
  have a : ∀ i b h, pb.ew (z.tbl f) (pb.A i b h) = pb.ew (z.tbl f') (pb.A i b h) := fun i b h => evF_supp fx _ _ (z.sA i b h)
  have b : ∀ i b h, pb.ev (z.tbl f) (pb.B i b h) = pb.ev (z.tbl f') (pb.B i b h) := fun i b h => evF_supp fx _ _ (z.sB i b h)
  have c : ∀ i b h, pb.ev (z.tbl f) (pb.C i b h) = pb.ev (z.tbl f') (pb.C i b h) := fun i b h => evF_supp fx _ _ (z.sC i b h)
  simp only [msgs, Prod.mk.injEq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  rw [h3] at h4 h5
  set ε := pb.eps k (z.tbl f')
  obtain ⟨kp, hkp⟩ : (pb.pw k).1 ∈ LinearMap.range pad0 := by
    simp only [pw, Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
    exact add_mem (Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (z.hq i).1))
      (sum_mem fun i _ => add_mem (Submodule.smul_mem _ _ (z.hz i).1) (Submodule.smul_mem _ _ (z.hz i).2.1))
  choose ka hka using fun i => (z.ha i).1
  obtain ⟨w0, s0, e0⟩ : ∃ w ∈ supp z.Wc, (pb.f0 k ε).1 = w + pad0 (k.χ • kp) + ∑ s, padAt pb.φ s.1 (z.k1 s) +
      ∑ s, padAt pb.φ (s.1 + (pb.n1 + 1)) (z.k2 s) :=
    ⟨_, sub_mem (sum_mem (t := univ) fun i _ => Submodule.smul_mem _ (ε i) (sf (z.sB i))) (Submodule.smul_mem _ k.χ
      (sum_mem (t := univ) fun i _ => Submodule.smul_mem _ (eqv k.τ.2 i) (sf (z.sC i)))), by
      simp only [f0, Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, z.hPi, map_smul, hkp, smul_sub]; abel⟩
  obtain ⟨w1, s1, k', e1⟩ : ∃ w ∈ supp z.Wc, ∃ k', pb.f1 k ε = w + pad0 k' + ∑ s, padAt ((pb.φ ^ 2 ^ pb.n1) ^ 2) s.1 (z.k2 s) +
      ∑ s : Fin 0, padAt ((pb.φ ^ 2 ^ pb.n1) ^ 2) (s.1 + pb.n2) 0 :=
    ⟨_, add_mem (dC_supp _ pb.φ k.δ1 s0) (add_mem (sum_mem (t := univ) fun i _ => Submodule.smul_mem _ (k.θ (.inl i))
      (Submodule.smul_mem _ (k.χ * eqv k.τ.2 i) (sf (z.sA i)))) (sum_mem (t := univ) fun x _ => Submodule.smul_mem _ (k.θ (.inr x)) (z.sL x))),
      k.χ • kp + ∑ s, k.δ1 s • z.k1 s + ∑ i, k.θ (.inl i) • ka i, by
      rw [f1, e0, (desc_pads 0 0 _ _ _ _ _ _ _ _).2, pow_succ 2, pow_mul]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Gf, Prod.fst_add, Prod.smul_fst, map_add, map_smul, map_sum,
        hka, smul_add, sum_add_distrib, Finset.univ_eq_empty, sum_empty]
      abel⟩
  rw [e0, (desc_pads _ _ _ _ _ _ _ _ _ _).1, (desc_pads _ _ _ _ _ _ _ _ _ _).1, dM_supp fx _ _ _ _ s0, add_right_inj] at h4
  rw [e1, (desc_pads _ _ _ (fun _ => 0) _ _ _ _ _ _).1, (desc_pads _ _ _ (fun _ => 0) _ _ _ _ _ _).1, dM_supp fx _ _ _ _ s1,
    add_right_inj] at h5
  simp only [z.r1, z.r2] at h4 h5
  refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)) (Prod.ext h4 h5)
  · simpa only [q0, a, b, c, (z.hq i).2, add_right_inj] using congrFun h1 i
  · simpa only [z0, a, b, c, (z.hz i).2.2, add_right_inj] using congrFun h2 i
  · have e : pb.ew (z.tbl f) (pb.fd k (pb.A i)) = pb.ew (z.tbl f') (pb.fd k (pb.A i)) := evF_supp fx _ _ (sf (z.sA i))
    simpa only [ε, eps, Gf, map_add, map_smul, (z.ha i).2, e, add_right_inj] using congrFun h3 i

lemma pow_basis : LinearIndependent S (fun i : Fin l => (Polynomial.X : S[X]) ^ i.1) ∧
    ∀ i : Fin l, ((Polynomial.X : S[X]) ^ i.1).natDegree < l := basis_ok _ fun i => degree_X_pow i.1
theorem fixed (hx : Function.Injective pb.x) : Unif fun T => (z.sent k hR T, T.1.1.1.1) := by
  have u0 : Unif fun s : Rw → S => s := Unif.bij Function.bijective_id
  have u1 := u0.tri fun _ => Unif.bij (Finite.injective_iff_bijective.1 (z.msgs_inj k))
  have v2 : ∀ F, Unif fun (u : Rw → Fin l → S) s i => (z.row (F, u) s).eval (pb.x (k.J i)) := fun F =>
    Unif.bij (Finite.injective_iff_bijective.1 fun u u' h => funext fun s =>
      (open_bij pb.x hx k.J _ pow_basis.1 pow_basis.2 (monomial l (F.1 s))).1 (funext fun i => by
        have := congrFun (congrFun h s) i
        simp only [row, eval_add (p := z.Dt _ _), eval_mul, add_right_inj] at this
        exact mul_left_cancel₀ (z.fp_ne _) this))
  have v3 : ∀ F, Unif fun Sx => (z.sent k hR ((F, Sx), 0)).2.2.1 := fun F => by
    have := (Unif.bij z.star).comp (Equiv.addLeft (pb.c0 k (z.tbl F.1.2), z.pj fun i => z.co (∑ s,
      pb.cut (fun r => pb.wt k (pb.eps k (z.tbl F.1.2)) (.inl r)) i s * z.row F s)))
    convert this using 2 with Sx
    refine Prod.ext rfl ?_
    show z.pj _ = z.pj _ + z.pj Sx
    rw [← map_add]; congr 1; funext i
    simp only [W, map_add, z.co_mk, Pi.add_apply, add_comm]
  have := (((u1.tri v2).tri v3).tri fun T => Unif.pad (hR k.g (z.rows (Λ := Λ) (T, 0)))).comp
    (⟨fun t => ((t.1.1.1.2, t.1.1.2, t.1.2, t.2), t.1.1.1.1), fun t => ((((t.2, t.1.1), t.1.2.1), t.1.2.2.1), t.1.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ : _ ≃ pb.SentR l Q Λ × (Rw → S))
  exact this

/-- Hiding. For ANY coins as functions of what is sent, run the transcript honest for its own coins.
What is sent is uniform, and jointly with it the data rows at a place outside J take any value with
at most |S|^(-rows). -/
theorem sim (hx : Function.Injective pb.x) (coins : pb.SentR l Q Λ → CoinsR L P X G a m pb.n1 pb.n2 l) (run)
    (fx : ∀ T, z.sent (coins (run T)) hR T = run T) :
    Unif run ∧ ∀ v p, (∀ i, (coins v).J i ≠ p) → ∀ c : Rw → S,
      pr (fun T => run T = v ∧ (fun s => (z.row T.1.1 s).eval (pb.x p)) = c) ≤
        1 / Fintype.card (pb.SentR l Q Λ) / (Fintype.card S : ℚ) ^ Fintype.card Rw := by
  have U := fun v => z.fixed (coins v) hR hx
  have : Nonempty (pb.TapeR l Λ) := ⟨((((0, (((0, 0), 0), (0, 0))), 0), 0), 0)⟩
  constructor
  · refine Unif.adaptive (fun v => z.sent (coins v) hR) id run (fun v y => ?_) fx
    classical
    have : Nonempty (pb.SentR l Q Λ) := ⟨v⟩
    have le : ∀ y ∈ univ, pr (fun T => z.sent (coins v) hR T = y) ≤ 1 / Fintype.card (pb.SentR l Q Λ) := fun y _ => by
      refine (pr_mono fun T e => ⟨_, mem_univ _, Prod.ext e rfl⟩).trans
        ((pr_union (univ : Finset (Rw → S)) _ fun s _ => (U v (y, s)).le).trans (le_of_eq ?_))
      have hc : (Fintype.card (Rw → S) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [card_univ, Fintype.card_prod (pb.SentR l Q Λ), Nat.cast_mul]; field_simp
    have hc : (Fintype.card (pb.SentR l Q Λ) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact (sum_eq_sum_iff_of_le le).1 (by rw [pr_total, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hc]) y (mem_univ y)
  intro v p hp c
  have := cond_bound _ _ (fun T s => (z.row T.1.1 s).eval (pb.x p)) (U v) (fun T T' e1 e2 => funext fun s => ?_) v c
  · rw [Fintype.card_fun, Nat.cast_pow] at this
    exact (pr_mono fun T h => ⟨by rw [← h.1]; exact fx T, h.2⟩).trans this
  have f : T.1.1.1.2 = T'.1.1.1.2 := z.msgs_inj (coins v) (congrArg (·.1) e1)
  have cn : ∀ y, (z.row T.1.1 s).eval (pb.x y) = (z.row T'.1.1 s).eval (pb.x y) → _ := fun y h => by
    simp only [row, f, eval_add (p := z.Dt _ _), eval_mul, add_right_inj] at h
    exact mul_left_cancel₀ (z.fp_ne _) h
  have dg : ∀ (c : S) (u : Fin l → S), (monomial l c + ∑ i, u i • Polynomial.X ^ i.1).natDegree ≤ l := fun c u =>
    (natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _) (natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_smul_le _ _).trans (pow_basis.2 i).le))
  have e := extra_symbol_fixed pb.x hx (coins v).J p hp _ _ ((natDegree_sub_le _ _).trans (max_le (dg _ _) (dg _ _)))
    (fun i => cn _ (congrArg (·.2.1 s i) e1)) (cn _ (congrFun e2 s))
  have := congrArg (coeff · l) e
  simpa only [coeff_add, coeff_monomial, if_true, finsetSum_coeff, coeff_smul, coeff_eq_zero_of_natDegree_lt (pow_basis.2 _),
    smul_zero, sum_const_zero, add_zero] using this

/-- With a true witness all rows have degree at most d, W has degree at most d (so co cuts nothing and
what is sent fixes W), and the later steps of the verifier of the second form accept. -/
theorem join (inj : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1) (T : pb.TapeR l Λ) (rel : pb.Rel (z.tbl T.1.1.1.2))
    (Us : Finset P) (hU : ∀ p, p ∈ Us) :
    (∀ w, (z.rows T w).natDegree ≤ pb.d) ∧ (∀ i, z.mk' (z.co (z.W k T i)) = z.W k T i) ∧
    Acc (pb.mid (pb.tail (fun J : Fin l ↪ P => univ.map J) (fun _ => True) id (fun p w => (z.rows T w).eval (pb.x p)) Us True) k.τ)
      (pb.trans k (z.sent k hR T).1 (z.sent k hR T).2.2.1.1 [mc (z.W k T) k.J]) := by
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
  refine ⟨?_, fun i => z.mk_co _ (dW i), pb.mid_acc k _ _ _ _ (.round (.done ⟨⟨fun i => (dW i).trans (by omega), ?_⟩, trivial,
    fun p _ => ⟨p, hU p, rfl, fun i => ?_⟩, trivial⟩))⟩
  · rintro (s | i)
    exacts [(Nat.le_add_right _ _).trans (dr s), z.mk_deg _]
  · have := pb.star k _ inj hq rel (TailVanishing.ev pb.z pb.ka (∑ i, pb.xs i * z.mk' (T.1.2 i)))
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr] at this
    simp only [W, row]
    rw [TailVanishing.check_eq pb.z pb.ka z.fp z.fp_val]
    simp only [pb.cut_val, z.Dt_val]
    exact eq_sub_of_add_eq ((add_right_comm _ _ _).trans this)
  · simp only [W, rows, eval_add, eval_finsetSum, eval_mul, Sum.elim_inl, Sum.elim_inr, id]; rfl
end LayR
end PubR
end AesProofSig
#print axioms AesProofSig.PubR.star
#print axioms AesProofSig.PubR.LayR.sim
#print axioms AesProofSig.PubR.LayR.join
