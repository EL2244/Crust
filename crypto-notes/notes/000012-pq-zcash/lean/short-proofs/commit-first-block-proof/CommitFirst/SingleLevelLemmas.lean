import CommitFirst.OracleLevelTree
import MaskingLemmaPolynomials

/-! Lemmas on one level: coins of the projection, fold, arrays, the merged residue. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial Finset Module
namespace CommitFirst
open SampledLists PinProtocolCounts PinRoundKnowledge Pt Fold
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {F0 F K U R J J0 ι : Type} [Field F0] [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F0 K]
  [Algebra F K] [Fintype U] [DecidableEq U] [Fintype R] [Fintype J] [DecidableEq J] [Fintype J0] [Fintype ι]
  [DecidableEq ι] {b n l : ℕ} (L : Lv F0 F K U b n l)

lemma prj_add (u a c : K) : prj F u (a + c) = prj F u a + prj F u c := by simp [prj, mul_add]
lemma prj_smul (u : K) (r : F) (a : K) : prj F u (algebraMap F K r * a) = r * prj F u a := by
  rw [prj, mul_left_comm, ← Algebra.smul_def, map_smul]; rfl
lemma prj_poly (u : K) (P : K[X]) : ∃ g : F[X], g.degree ≤ P.degree ∧
    ∀ x, g.eval x = prj F u (P.eval (algebraMap F K x)) := by
  refine ⟨∑ k ∈ P.support, monomial k (prj F u (P.coeff k)), (degree_sum_le _ _).trans (Finset.sup_le fun k h =>
    (degree_monomial_le _ _).trans (le_degree_of_mem_supp _ h)), fun x => ?_⟩
  rw [eval_eq_sum (p := P), Polynomial.sum, eval_finsetSum, prj, mul_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_monomial, ← map_pow, mul_comm (P.coeff k), mul_comm _ (x ^ k), ← prj_smul]; rfl

section
variable {B : Type} [CommRing B] [Algebra F B] [Finite B] {ξ y : J → K} {φ : J → R → K} {θ y' : B} {ψ : R → B}
lemma fit_pair {π : PG F R} (h : Fit (ξ, θ) (fun i => (fun j => φ j i, ψ i)) (y, y') π) :
    (∀ j, Fit (ξ j) (φ j) (y j) π) ∧ Fit θ ψ y' π :=
  ⟨fun j => fit_map ((Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J → K) B)) h,
    fit_map (AlgHom.snd F (J → K) B) h⟩
lemma quo_pair (g : Gen F (ξ, θ) 2) (a : F) (w) : quo (ξ, θ) (fun i => (fun j => φ j i, ψ i)) (y, y') a w =
    (fun j => (∑ r, w r • φ j r - y j) / (algebraMap F K a - ξ j), quo θ ψ y' a w) :=
  Prod.ext (funext fun j => (quo_map ((Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J → K) B)) g _ _).trans
    (by rw [quo, Ring.inverse_eq_inv', ← div_eq_mul_inv]; rfl)) (quo_map (AlgHom.snd F (J → K) B) g _ _)
end
namespace Lv
lemma el_bij (ζ : K) : Function.Bijective (L.el ζ) := by
  have := (L.hT.mon' ζ).finite_adjoinRoot
  let f := Fintype.linearCombination K fun c => aeval (th L.T ζ) (L.Xc c)
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun d h => funext fun c => by
    have := congrArg (fun r => Fold.co L.hT ζ (b - 1) (aeval (th L.T ζ) (L.Xs c) * r)) h
    simpa [f, Fintype.linearCombination_apply, mul_sum, L.hS K ζ] using this
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [(AdjoinRoot.powerBasis' (L.hT.mon' ζ)).finrank]; simp [L.hT.deg])).1 inj⟩

variable {x : ι → F} {v : ι → R → F} {κ a D t : ℕ} {ε : ℚ} {π : PG F R} {ξ y : J → K} {φ : J → R → K} {ζ u : K}
noncomputable def fj (ζ : K) (j : J) : ((J → K) × Rt L.T ζ) →ₐ[F] K :=
  (Pi.evalAlgHom F (fun _ => K) j).comp (AlgHom.fst F (J → K) _)
lemma gen_pair (hξ : ∀ j, Gen F (ξ j) D) (hζ : Gen F ζ D) : Gen F (ξ, th L.T ζ) D := fun f f0 fd =>
  Prod.isUnit_iff.2 ⟨(congrArg IsUnit (aeval_algHom_apply (AlgHom.fst F (J → K) _) (ξ, th L.T ζ) f)).mp (gen_pi hξ f f0 fd),
    (congrArg IsUnit (aeval_algHom_apply (AlgHom.snd F (J → K) _) (ξ, th L.T ζ) f)).mp (gen_th _ hζ f f0 fd)⟩

theorem coin {η : ℕ} {ξ0 y0 : J0 → K} {φ0 : J0 → R → K} (H : Named (Fin η → F) ξ0 φ0 y0 x v κ a D t ε π)
    (e : J0 → J) (he : ∀ j, ξ (e j) = ξ0 j ∧ φ (e j) = φ0 j ∧ y (e j) = y0 j) (hξ : ∀ j, Gen F (ξ j) D)
    (hζ : Gen F ζ D) (hD : 2 ≤ D) (hu : u ≠ 0) (ψ : R → Rt L.T ζ) (y' : Rt L.T ζ) :
    Pr (fun c : Fin η → (J → K) × (Fin b → K) => ∃ (z : Fin η → F[X]) (E : Finset ι),
      (∀ k, (z k).degree < κ) ∧ Tr x E ∧ E.card = a ∧
      (∀ s ∈ E, ∀ k, (z k).eval (x s) = prj F u (L.Tv ξ φ y ζ ψ y' (c k) (x s) (v s))) ∧
      ¬ ((∀ j, Fit (ξ j) (φ j) (y j) π) ∧ Fit (th L.T ζ) ψ y' π ∧ nrm κ π + (E \ Ag x v π).card ≤ t ∧
        Ker x v κ (L.Wv x v ξ φ y ζ ψ y') E π)) ≤ ε := by
  have g := L.gen_pair hξ hζ
  have g2 : Gen F (ξ, th L.T ζ) 2 := fun p a b => g p a (by omega)
  have h := H _ (ξ, th L.T ζ) (fun i => (fun j => φ j i, ψ i)) (y, y') (fun j => L.fj ζ (e j))
    (fun j => ⟨(he j).1, congrFun (he j).2.1, (he j).2.2⟩) g
  have s1 : ∀ {A : Type} [AddCommGroup A] [Module K A], Function.Bijective fun c : A => u • c := fun {A} _ _ =>
    (MulAction.bijective (Units.mk0 u hu))
  have b1 : Function.Bijective fun c : J → K => trc F (u • c) := trc_bij.comp s1
  have b2 : Function.Bijective fun c : Fin b → K => resF L.hT ζ (u • L.el ζ c) :=
    (resF_bij L.hT ζ).comp (s1.comp (L.el_bij ζ))
  refine le_trans (Pr_mono ?_) ((Pr_bij (bij_pi (H := Fin η) (bij_prod b1 b2)) _).le.trans h)
  rintro c ⟨z, E, a0, a1, a2, a3, a4⟩
  refine ⟨fun d k => (z k).coeff d, E, a1, a2, fun s hs => ?_, fun k => a4 ⟨(fit_pair k.1).1, (fit_pair k.1).2, k.2⟩⟩
  funext k
  have z1 : ∑ d : Fin κ, x s ^ (d : ℕ) * (z k).coeff d = (z k).eval (x s) := by
    rw [eval_eq_sum_degreeLTEquiv (mem_degreeLT.2 (a0 k))]
    exact sum_congr rfl fun d _ => mul_comm _ _
  simp only [LinearMap.pi_apply, LinearMap.coprod_apply, trc_apply, resF_apply, Wq, quo_pair g2,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z1, a3 s hs, smul_mul_assoc, map_smul,
    res_quo L.hT ζ ((gen_th _ hζ).unit hD _), prj, Tv, ev, mul_add, mul_sum, map_add, map_sum, mul_assoc]

lemma rd {ε : ℚ} (h1 : 1 / (Fintype.card K : ℚ) ≤ ε) (W : Pl R b n → U → K) (om) :
    Rd (L.B.rounds ε) (fun _ => True) (L.tv W om) fun x => ∑ p, L.B.wt x (W p) * om p := by
  simpa [tv] using L.B.rd h1 W om 0 0

/-- deg Ψ -/
def dz (κ σ0 : ℕ) : ℕ := max L.dh ((L.db + 1) * n - 1 + κ / b) + σ0
lemma la_BF (Bw : Pl R b n → K) (w) : L.la0 (∑ i, ∑ c, aeval L.t0 (L.BF Bw i c) * w i c) = ∑ p, Bw p * L.sym w p := by
  simp only [BF, map_sum, map_mul, aeval_cmp, L.hbr, sum_mul, smul_mul_assoc, ← Algebra.smul_def, map_smul,
    smul_eq_mul, Fintype.sum_prod_type, sym]
lemma BF_deg (Bw : Pl R b n → K) (i c) : (L.BF Bw i c).natDegree ≤ (L.db + 1) * n - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans (by
    rw [natDegree_comp, L.hsg.deg]
    have := Nat.mul_le_mul_right n (L.hdb (Bw (i, c, j)))
    have := L.hXd j
    rw [add_mul]; omega)
theorem fold {σ0 : ℕ} (het : Gen F L.et D) (hp : π.1 ≠ 0) (hn : nrm κ π ≤ σ0) (hσ : σ0 < D) (Bw : Pl R b n → K)
    (h : F[X]) (w : K) : Pr (fun ζ : K => L.ckh h w ∧ w ≠ ∑ p, Bw p * L.arr π p ∧
      ∃ y', L.top ζ y' = aeval ζ h ∧ Fit (th L.T ζ) (L.psi Bw ζ) y' π) ≤ L.dz κ σ0 / Fintype.card K := by
  by_cases e : L.ckh h w ∧ w ≠ ∑ p, Bw p * L.arr π p
  swap
  · rw [Pr_false fun _ k => e ⟨k.1, k.2.1⟩]; positivity
  refine (Pr_mono fun ζ ⟨_, _, y', a1, a2⟩ => folded_coeff_match L.hT L.hX hp _ _ ζ (fun i c => ?_) ?_ a2).trans
    (Pr_poly (g := Psi L.T L.Xc (h.map (algebraMap F K)) (fun i c => (L.BF Bw i c).map (algebraMap F K)) π)
      (fun z => e.2 ?_) (psi_deg L.hT L.hX hp hn (natDegree_map_le.trans e.1.1) fun i c =>
        natDegree_map_le.trans (L.BF_deg Bw i c)))
  rotate_left
  · rw [eval_map_algebraMap]; exact L.hS.psi ζ _ c
  · rw [eval_map_algebraMap]; exact a1
  · rw [← e.1.2, claim_of_psi_F (gen_th _ het) hp (hn.trans_lt hσ) z, la_BF]; rfl

/-- a row of the array depends on g_i/p only -/
lemma arr_congr {R' : Type} [Fintype R'] {π' : PG F R'} (het : Gen F L.et D) (hp : π.1 ≠ 0) (hp' : π'.1 ≠ 0)
    (d : π.1.natDegree < D) (d' : π'.1.natDegree < D) {i i'} (h : π.2 i * π'.1 = π'.2 i' * π.1) (c) :
    L.arr π (i, c) = L.arr π' (i', c) := by
  obtain ⟨r, r1, r2⟩ := gam_spec L.hT L.hX hp
  obtain ⟨r', s1, s2⟩ := gam_spec L.hT L.hX hp'
  have e := congrFun (asmX_inj L.hT L.hX (G := fun c => Gam L.T L.Xc π i c * nu L.T π'.1)
    (G' := fun c => Gam L.T L.Xc π' i' c * nu L.T π.1) (by
      have a := r2 i; have a' := s2 i'
      simp only [asmX, mul_comp, ← mul_assoc, ← sum_mul] at a a' ⊢
      rw [← a, ← a', r1, s1]; linear_combination r * r' * h)) c.1
  have u := gen_th L.sg het _ (nu_spec L.T hp).1 ((nu_spec L.T hp).2.1.trans_lt d)
  have u' := gen_th L.sg het _ (nu_spec L.T hp').1 ((nu_spec L.T hp').2.1.trans_lt d')
  unfold arr sym Om
  congr 2
  refine u.mul_right_cancel (u'.mul_right_cancel ?_)
  rw [mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ u, mul_one, mul_right_comm _ _ (aeval _ (nu _ π'.1)),
    mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ u', mul_one, ← map_mul, ← map_mul]
  exact congrArg _ e

lemma cop {f : F[X]} (h : aeval ζ f ≠ 0) : IsCoprime (L.Mp ζ) (f.comp L.T) :=
  ((minpoly.irreducible (.of_finite F ζ)).coprime_iff_not_dvd.2 fun d => h (minpoly.dvd_iff.1 d)).map
    (compRingHom L.T)
lemma cop' (hζ : Gen F ζ D) {p : F[X]} (hp : p ≠ 0) (d : p.natDegree < D) : IsCoprime (L.Mp ζ) p :=
  (L.cop (hζ _ (nu_spec L.T hp).1 ((nu_spec L.T hp).2.1.trans_lt d)).ne_zero).of_isCoprime_of_dvd_right
    (nu_spec L.T hp).2.2
lemma mp_deg (hζ : Gen F ζ (finrank F K)) : (minpoly F ζ).natDegree = finrank F K :=
  le_antisymm (minpoly.natDegree_le ζ) (not_lt.1 fun h =>
    (hζ _ (minpoly.ne_zero (.of_finite F ζ)) h).ne_zero (minpoly.aeval F ζ))
lemma Mp_deg (hζ : Gen F ζ (finrank F K)) : (L.Mp ζ).natDegree = finrank F K * b ∧ L.Mp ζ ≠ 0 := by
  have : (L.Mp ζ).natDegree = finrank F K * b := by rw [Mp, natDegree_comp, mp_deg hζ, L.hT.deg]
  refine ⟨this, fun e => ?_⟩
  rw [e, natDegree_zero] at this
  exact (Nat.mul_pos finrank_pos L.hT.pos).ne this

/-- the test on G is the test on (x, M'v) with answers y M'(ξ), up to a public polynomial -/
lemma shift (hξ : ∀ j, Gen F (ξ j) 2) (M : F[X]) (ψ : R → Rt L.T ζ) (c) : ∃ g : F[X], g.degree < M.natDegree ∧
    ∀ x w, prj F u (L.Tv ξ φ (fun j => y j * aeval (ξ j) M) ζ ψ 0 c x fun r => M.eval x * w r) =
      M.eval x * prj F u (L.Tv ξ φ y ζ ψ 0 c x w) + g.eval x := by
  obtain ⟨g, g1, g2⟩ := prj_poly (F := F) u (∑ j, C (c.1 j * y j) * (M.map (algebraMap F K) /ₘ (X - C (ξ j))))
  refine ⟨g, g1.trans_lt ((degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_), fun x w => ?_⟩
  · simp only [finsetSum_coeff, coeff_C_mul, coeff_divByMonic_X_sub_C]
    rw [Icc_eq_empty (by rw [natDegree_map]; omega)]; simp
  rw [g2, ← prj_smul, ← prj_add]
  congr 1
  simp only [Tv, ev, mul_zero, map_zero, eval_zero, sub_zero, mul_smul, ← smul_sum, eval_finsetSum, eval_mul, eval_C]
  rw [mul_add, add_right_comm, mul_sum, ← sum_add_distrib, Algebra.smul_def, mul_div_assoc]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have ne := ((hξ j).unit le_rfl x).ne_zero
  have := congrArg (eval (algebraMap F K x)) (modByMonic_add_div (M.map (algebraMap F K)) (X - C (ξ j)))
  rw [modByMonic_X_sub_C_eq_C_eval] at this
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_map_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval] at this
  rw [Algebra.smul_def, ← this]
  field_simp
  ring

/-- **the merged residue**: G mod (T - ζ) is u m'(ζ) δ y' for a y' that π fits -/
theorem merged {σ0 : ℕ} (hξ : ∀ j, Gen F (ξ j) 2) (hζ : Gen F ζ (finrank F K)) (h2 : 2 ≤ finrank F K)
    (hn : nrm κ π ≤ σ0) (hf : ∀ j, Fit (ξ j) (φ j) (y j) π) (ψ : R → Rt L.T ζ) (c) {G : F[X]}
    (hG : G.degree < (κ + finrank F K * b : ℕ)) {S : Finset ι} (hS : Tr x S) (hA : S ⊆ Ag x v π)
    (hc : κ + finrank F K * b + σ0 < S.card)
    (h : ∀ s ∈ S, G.eval (x s) = (L.Mp ζ).eval (x s) * prj F u (L.Tv ξ φ y ζ ψ 0 c (x s) (v s))) :
    aeval (th L.T ζ) G * aeval (th L.T ζ) π.1 = (u * aeval ζ (derivative (minpoly F ζ))) •
      (L.el ζ c.2 * ∑ i, ψ i * aeval (th L.T ζ) (π.2 i)) := by
  classical
  obtain ⟨n1, n2⟩ := nrm_le.1 hn
  let ι' := algebraMap F K
  let N : J → K[X] := fun j => ∑ i, C (φ j i) * (π.2 i).map ι' - C (y j) * π.1.map ι'
  let A : K[X] := ∑ i, rep L.hT ζ (L.el ζ c.2 * ψ i) * (π.2 i).map ι'
  let q : K[X] := ∑ j, C (c.1 j) * (N j /ₘ (X - C (ξ j)))
  let Q : K[X] := C u * ((L.Mp ζ).map ι' * q + (minpolyDiv F ζ).comp (L.T.map ι') * A)
  have N0 : ∀ j, (N j).IsRoot (ξ j) := fun j => by
    simpa [N, ι', IsRoot, eval_finsetSum, eval_map_algebraMap, sub_eq_zero, Fit] using hf j
  have dq : q.natDegree ≤ κ + σ0 := natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_divByMonic _ (monic_X_sub_C _)]
    refine (Nat.sub_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _
      fun i _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (n2 i)))
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (by omega))))))
  have dA : A.natDegree ≤ b + (κ + σ0) := natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
    (add_le_add (rep_deg _ _ _).le (natDegree_map_le.trans (n2 i)))
  have dQ : Q.natDegree ≤ κ + finrank F K * b + σ0 := (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans (by rw [natDegree_map, (L.Mp_deg hζ).1]; omega)) (natDegree_mul_le.trans (by
      rw [natDegree_comp, natDegree_map, L.hT.deg, ← mp_deg hζ, ← natDegree_minpolyDiv_succ (.of_finite F ζ), add_mul]
      omega))))
  have id1 : (G * π.1).map ι' = ∑ σ : Gal(K/F), Q.map σ := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq (S.image fun s => ι' (x s)) ?_ fun a ha => ?_
    · rw [card_image_of_injOn fun a h b h' e => hS h h' (ι'.injective e)]
      refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le
        (natDegree_map_le.trans (natDegree_mul_le.trans ?_)) (natDegree_sum_le_of_forall_le _ _ fun σ _ =>
          natDegree_map_le.trans dQ))) hc))
      exact add_le_add (natDegree_le_of_degree_le hG.le) n1
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ha
    have e1 : ∀ σ : Gal(K/F), (Q.map σ).eval (ι' (x s)) = σ (Q.eval (ι' (x s))) := fun σ => by
      conv_lhs => rw [← σ.commutes (x s)]
      exact eval_map_apply (f := (σ : K →+* K)) _
    rw [eval_finsetSum]
    simp only [e1]
    rw [← trace_eq_sum_automorphisms, eval_map_apply, eval_mul, h s hs, mul_right_comm, ← prj_smul, prj]
    congr 2
    have ag : ∀ i, ι' ((π.2 i).eval (x s)) = ι' (π.1.eval (x s)) * ι' (v s i) := fun i => by
      rw [← map_mul, mem_Ag.1 (hA hs)]
    have m := congrArg (eval (ι' (L.T.eval (x s)))) (minpolyDiv_spec F ζ)
    have ne := (hζ.unit h2 (L.T.eval (x s))).ne_zero
    simp only [Q, q, A, Tv, ev, Mp, mul_zero, map_zero, eval_zero, sub_zero, eval_mul, eval_add, eval_C, eval_sub,
      eval_X, eval_finsetSum, eval_map_apply, eval_comp, map_mul, ag, ι'] at m ⊢
    rw [mul_add (_ * _), mul_assoc (algebraMap F K _), mul_sum]
    congr 2
    · congr 1
      refine sum_congr rfl fun j _ => ?_
      have ne := ((hξ j).unit le_rfl (x s)).ne_zero
      have := congrArg (eval (ι' (x s))) (mul_divByMonic_eq_iff_isRoot.2 (N0 j))
      rw [eval_mul, eval_sub, eval_X, eval_C, mul_comm, ← eq_div_iff ne] at this
      rw [this, mul_left_comm, ← mul_div_assoc (algebraMap F K _)]
      congr 2
      simp only [N, eval_mul, eval_C, eval_sub, eval_finsetSum, eval_map_apply, ag, mul_sub, mul_sum,
        Algebra.smul_def, ι']
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · ring
    · rw [← m]
      field_simp
      simp only [mul_sum, Algebra.smul_def]
      exact sum_congr rfl fun i _ => by ring
  have id2 := congrArg (aeval (th L.T ζ)) id1
  have aM : aeval (th L.T ζ) (L.Mp ζ) = 0 := by rw [Mp, aeval_cmp, minpoly.aeval, map_zero]
  have mm : ∀ (σ : Gal(K/F)) (f : F[X]), (f.map ι').map (σ : K →+* K) = f.map ι' := fun σ f => by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext σ.commutes
  have e2 : ∀ σ : Gal(K/F), aeval (th L.T ζ) (Q.map (σ : K →+* K)) = (σ u * eval₂ (σ : K →+* K) ζ (minpolyDiv F ζ)) •
      aeval (th L.T ζ) (A.map (σ : K →+* K)) := fun σ => by
    simp only [Q, Polynomial.map_mul, Polynomial.map_add, map_C, Polynomial.map_comp, mm, map_mul, map_add, aeval_C,
      aeval_comp, ι', aeval_map_algebraMap, aM, aeval_T, zero_mul, zero_add, aeval_algebraMap_apply,
      coe_aeval_eq_eval, eval_map, Algebra.smul_def, mul_assoc]
    rfl
  rw [aeval_map_algebraMap, map_mul, map_sum, sum_eq_single 1 (fun σ _ n => ?_) (by simp), e2] at id2
  · rw [id2]
    congr 1
    · rw [← eval_minpolyDiv_self]; rfl
    · rw [show A.map ((1 : Gal(K/F)) : K →+* K) = A from Polynomial.map_id]
      simp only [A, map_sum, map_mul, ι', aeval_map_algebraMap, mul_sum, ← mul_assoc]
      refine sum_congr rfl fun i _ => ?_
      rw [AdjoinRoot.aeval_eq, mk_rep]
  · have := eval₂_minpolyDiv_self (R := F) ζ (σ : K →ₐ[F] K) (AlgHom.id F K)
    rw [ite_eq_right fun e => n (AlgEquiv.ext fun z => by
      obtain ⟨a, -, rfl⟩ := SampledLists.FlatHiding.lift hζ z
      exact (aeval_algHom_apply (σ : K →ₐ[F] K) ζ a).symm.trans (congrArg (aeval · a) e))] at this
    rw [e2, show eval₂ (σ : K →+* K) ζ (minpolyDiv F ζ) = 0 from this, mul_zero, zero_smul]
end Lv
end CommitFirst
#print axioms CommitFirst.Lv.coin
#print axioms CommitFirst.Lv.merged
