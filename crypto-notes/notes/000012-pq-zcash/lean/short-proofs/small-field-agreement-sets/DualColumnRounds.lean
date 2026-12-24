import ColumnZetaRounds
/-! Column rounds of the dual form. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F I O : Type} [Field B] [Field F] [Algebra B F] [Finite B] [Fintype I] [Nonempty I]
  {μ H : ℕ} (σ : Split B B I μ) {Dom : Finset B} {S : Finset Dom} {V : Dom → F} {Z : Finset F}
  {τ : B →ₗ[B] B} {bs : I → B[X]}
local notation "ι" => algebraMap B F

/-- ŷ = ∑ c_u b*_u -/
noncomputable def yh {E : Type} [Field E] [Algebra B E] (bs : I → B[X]) (c : I → E) : E[X] :=
  ∑ u, C (c u) * (bs u).map (algebraMap B E)

lemma curve1 {K : Type} [Field K] [Algebra F K] {n δ : ℕ} {p : MvPolynomial (Fin (n + 1)) F}
    (h : p.degreeOf 0 ≤ δ) (t : Fin n → K) : ∃ E : K[X], E.natDegree ≤ δ ∧
    ∀ θ, E.eval θ = MvPolynomial.aeval (Fin.cons θ t : Fin (n + 1) → K) p := by
  refine ⟨(MvPolynomial.finSuccEquiv F n p).map (MvPolynomial.aeval t).toRingHom, natDegree_map_le.trans
    (by rwa [MvPolynomial.natDegree_finSuccEquiv]), fun θ => ?_⟩
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, eval_mul, hp]
    refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]

variable (hb : σ.IsDual τ bs)
include hb
lemma yh_deg {E : Type} [Field E] [Algebra B E] (c : I → E) : (yh bs c).natDegree < μ := by
  have := natDegree_le_pred (p := yh bs c) (deg_sum_lt univ fun u _ => deg_mul_lt (natDegree_C (c u)).le
    (degree_map_le.trans_lt (hb.1 u)) le_rfl : (yh bs c).degree < μ)
  have := σ.pos
  omega

lemma dual_ne (x : B) : ¬ ∀ u, (bs u).eval x = 0 := fun h => by
  have li : LinearIndependent B fun u => (⟨bs u, mem_degreeLT.2 (hb.1 u)⟩ : degreeLT B μ) :=
    LinearIndependent.of_comp (degreeLT B μ).subtype (Fintype.linearIndependent_iff.2 fun c e v => by
      have := congrArg (fun p => lF (F := B) σ (τ.comp ((lcoeff B (μ - 1)).restrictScalars B))
        (p * σ.b v)) e
      have h2 := fun p => lF_map (F := B) σ (τ.comp ((lcoeff B (μ - 1)).restrictScalars B)) p
      simp only [Algebra.algebraMap_self, Polynomial.map_id, ← σ.lam_eq] at h2
      simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, zero_mul, map_zero] at this
      simp only [h2] at this
      simpa [hb.2] using this)
  have := (basisOfLinearIndependentOfCardEqFinrank li (Module.finrank_eq_card_basis σ.b).symm).ext
    (f₁ := leval x ∘ₗ (degreeLT B μ).subtype) (f₂ := 0) fun u => by simpa using h u
  simpa using LinearMap.congr_fun this ⟨1, mem_degreeLT.2 (by simpa using σ.pos)⟩

lemma lF_yh (c : I → F) (p : F[X]) : lF σ (τ.comp ((lcoeff B (μ - 1)).restrictScalars B)) (yh bs c * p) =
    ∑ u, c u • cF σ u p := by
  simp only [yh, sum_mul, C_mul', smul_mul_assoc, map_sum, map_smul]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  rw [← LinearMap.mulLeft_apply F, ← LinearMap.comp_apply]
  refine lin_ext (fun p : B[X] => ?_) p
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← Polynomial.map_mul, lF_map, cF_map]
  conv_lhs => rw [← σ.asm_cmp p, σ.lamOf_asm, ← σ.lam_eq]
  simp [hb.2]

/-- **Dual form.** -/
theorem col_dual {Θ Lζ r a a' j n : ℕ} (h3 : Module.finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hr : #S = Θ + 1 + r) (hL : ((Θ + 1) * r * 3 + (H + 27) + 3).choose 3 ≤ Lζ) {y : O → I → F}
    {π π' : Proto O} {κ : I → MvPolynomial (Fin n) F} {good : O → Prop} (hκ : LinearIndependent F κ)
    (hg : π.RBR good) (h : Folds a y π π' n κ) (ha : #S + a' ≤ a) (hj : j ≤ r)
    (ha' : ((Θ + 1) * (r - j) + 4) * ((Θ + 1) * (r - j) + 2).choose 2 * (#S).choose j ≤ a' * r.choose j)
    (h1 : μ * H + 4 * μ + r ≤ Θ + 1) (h2 : μ * H + 5 * μ + r ≤ Θ + 2 + j) (h4 : μ * H + 8 * μ ≤ Θ + 3)
    (γ : O → F) (hγ : ∀ o, γ o ≠ 0) :
    π'.RBR fun o => good o ∧ Zeta σ S V Z H (μ * H + 3 * μ - 1) Θ Lζ (y o)
      (fun x => (γ o)⁻¹ * ev (yh bs (y o)) x * V x) fun ζ p => γ o * aeval ζ (σ.lam τ p) := by
  let K := AlgebraicClosure F
  have := Module.finite_of_finrank_eq_succ h3
  have := Module.finite_of_finite B (M := F)
  have := Fintype.ofFinite F
  have hμ := σ.pos
  obtain ⟨S', hS'⟩ : ∃ S', S' = S.image (up K) := ⟨_, rfl⟩
  have cS : #S' = #S := hS' ▸ card_image_of_injective _ up_inj
  obtain ⟨V', hV⟩ : ∃ V' : K → K, ∀ x, V' (up K x) = algebraMap F K (V x) :=
    ⟨(up K).extend _ 0, up_inj.extend_apply _ _⟩
  have hσ := (ext σ K).deg
  have nz : ∀ p : K[X], (∀ x ∈ S', p.eval x ≠ 0) → p ≠ 0 := fun p h e => by
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #S' by omega)
    exact h x hx (by rw [e, eval_zero])
  obtain ⟨t0, ht0⟩ : ∃ t : Fin n → K, ∀ x ∈ S', (yh bs fun u => MvPolynomial.aeval t (κ u)).eval x ≠ 0 := by
    by_contra! hc
    refine prod_ne_zero_iff.2 (fun (x : Dom) (_ : x ∈ S) e => dual_ne σ hb x fun u => (map_eq_zero ι).1
      (Fintype.linearIndependent_iff.1 hκ (fun u => ι ((bs u).eval x.1)) e u))
      (MvPolynomial.map_injective _ (algebraMap F K).injective (MvPolynomial.funext fun t => ?_))
    obtain ⟨x, hx, e⟩ := hc t
    obtain ⟨x, hx', rfl⟩ := mem_image.1 (hS' ▸ hx)
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_zero, map_zero, map_prod]
    refine prod_eq_zero hx' (Eq.trans ?_ e)
    simp only [map_sum, map_smul, yh, eval_finsetSum, eval_mul, eval_C, up, eval_map_algebraMap,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]
  obtain ⟨Φ, f1, f2⟩ := fracs_count (S := S') (V := V') (k := μ * H + 3 * μ - 1 + 2 * μ) (r := r) hσ hμ
    (by omega) (by omega) hj (by omega) (nz _ ht0) (yh_deg σ hb _)
  choose! N P0 hN using fun (f : RatFunc K) (h : ∃ N P : F[X], N ≠ 0 ∧ f = rat (P.map (algebraMap F K)) /
    rat ((aeval (σ.sg.map ι) N).map (algebraMap F K))) => h
  choose vec v0 v1 using colvec (F := F) σ H
  refine (Folds.inv (fun n v => (∀ l ∈ Φ.image fun f => vec (N f) (P0 f), ∑ i, l i • v i ≠ 0) ∧
    ∃ t : Fin n → K, (∀ x ∈ S', (yh bs fun u => MvPolynomial.aeval t (v u)).eval x ≠ 0) ∧
      ∀ f, HasFit S' (ext σ K).sg V' (μ * H + 3 * μ - 1 + 2 * μ) r
        (yh bs fun u => MvPolynomial.aeval t (v u)) f → f ∈ Φ)
    (fun n v δ hδ ⟨i1, t, i2, i3⟩ => ?_) h hg ⟨fun l hl e => ?_, t0, ht0, f2⟩).mono
      fun o ⟨g0, i1, t, i2, i3⟩ => ⟨g0, ?_⟩
  rotate_right
  · simp only [MvPolynomial.aeval_C] at i2 i3
    have ym : (yh bs fun u => algebraMap F K (y o u)) = (yh bs (y o)).map (algebraMap F K) := by
      simp [yh, Polynomial.map_sum, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [ym] at i2 i3
    obtain ⟨L, -, l2⟩ := zeta_of (V := V) (k₂ := μ * H + 3 * μ - 1) σ h3 hZ hr hL
      (fun x => (γ o)⁻¹ * ev (yh bs (y o)) x * V x) (by omega) (by omega) (by omega) (by omega)
    have g' := inv_ne_zero (hγ o)
    convert l2 (y o) ((γ o)⁻¹ • yh bs (y o)) (γ o • lF σ (τ.comp ((lcoeff B (μ - 1)).restrictScalars B)))
      (fun x hx => by
        rw [ev_smul]
        exact ⟨mul_ne_zero g' fun e => i2 _ (hS' ▸ mem_image_of_mem _ hx)
          ((ev_map _ x).trans (by rw [e, map_zero])), rfl⟩)
      (fun p => by rw [LinearMap.smul_apply, lF_sg, LinearMap.smul_apply, mul_smul_comm])
      (fun p hp => by rw [LinearMap.smul_apply]; exact (degree_smul_le _ _).trans_lt (lF_deg σ _ hp))
      fun ⟨T, Δ, P'⟩ _ a1 a2 a3 a4 a5 a6 h hh e => ?_ using 3
    · rw [LinearMap.smul_apply, eval_smul, lF_map, eval_map_algebraMap, σ.lam_eq, smul_eq_mul]
    dsimp only at a1 a2 a3 a4 a5 a6 e ⊢
    obtain ⟨P, rfl⟩ : ∃ P, P' = (γ o)⁻¹ • P := ⟨γ o • P', (inv_smul_smul₀ (hγ o) _).symm⟩
    rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ (hγ o)] at e
    replace a5 := (degree_smul_le (γ o) ((γ o)⁻¹ • P)).trans_lt a5
    rw [smul_inv_smul₀ (hγ o)] at a5
    simp only [ev_smul, mul_assoc, mul_left_comm _ (γ o)⁻¹, mul_right_inj' g'] at a6
    simp only [mul_smul_comm, smul_mul_assoc, smul_right_inj g']
    obtain ⟨T', b1, b2⟩ := exists_subset_card_eq a2
    have mp : aeval (ext σ K).sg (Δ.map (algebraMap F K)) = (aeval (σ.sg.map ι) Δ).map (algebraMap F K) := by
      rw [← comp_eq_aeval, ← comp_eq_aeval, Polynomial.map_comp, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq]; rfl
    have hf := i3 _ ⟨T'.image (up K), hS' ▸ image_subset_image (b1.trans a1), by
      rw [card_image_of_injective _ up_inj]; omega, Δ.map _, P.map _, ⟨Polynomial.map_ne_zero a3,
      natDegree_map_le.trans a4, degree_map_le.trans_lt a5, fun x hx => by
        obtain ⟨x, hx', rfl⟩ := mem_image.1 hx
        have := congrArg (algebraMap F K) (a6 x (b1 hx'))
        rw [map_mul, map_mul, ← ev_map, ← ev_map, ← ev_map, ← mp, ev_aeval, ← hV] at this
        rw [eval_C]; exact this⟩, rfl⟩
    rw [mp, ← Polynomial.map_mul] at hf
    have d0 : aeval (σ.sg.map ι) Δ * yh bs (y o) ≠ 0 :=
      mul_ne_zero ((ext σ F).aeval_ne a3) fun e => nz _ i2 (by rw [e, Polynomial.map_zero])
    obtain ⟨N', D', c1, -, c2⟩ := conorm (B₀ := F) (σ.sg.map ι) d0
    have rn : ∀ {p : F[X]}, p ≠ 0 → rat (p.map (algebraMap F K)) ≠ 0 := fun h =>
      rat_ne (Polynomial.map_ne_zero h)
    have cr : ∀ {p q p' q' : F[X]}, q ≠ 0 → q' ≠ 0 → (rat (p.map (algebraMap F K)) / rat (q.map (algebraMap F K))
        = rat (p'.map (algebraMap F K)) / rat (q'.map (algebraMap F K)) ↔ p * q' = p' * q) := fun a b => by
      rw [div_eq_div_iff (rn a) (rn b), ← map_mul, ← map_mul, rat_inj.eq_iff, ← Polynomial.map_mul,
        ← Polynomial.map_mul, (Polynomial.map_injective _ (algebraMap F K).injective).eq_iff]
    obtain ⟨n0, e1⟩ := hN _ ⟨N', P * D', c1.ne_zero, (cr (p := P) d0 ((ext σ F).aeval_ne c1.ne_zero)).2
      ((congrArg _ c2.symm).trans (by ring))⟩
    have i4 := sumC (i1 _ (mem_image_of_mem _ hf))
    generalize N _ = N1, P0 _ = P1 at n0 e1 i4
    have n1 : aeval (σ.sg.map ι) N1 ≠ 0 := (ext σ F).aeval_ne n0
    rw [cr d0 n1] at e1
    have e2 := congrArg (lF σ (τ.comp ((lcoeff B (μ - 1)).restrictScalars B))) e1
    rw [mul_comm P, mul_comm P1, mul_assoc, semi (lF_sg σ _), semi (lF_sg σ _), lF_yh σ hb, ← e,
      mul_left_comm] at e2
    obtain ⟨G, g1, g2, g3⟩ := v1 _ _ (y o) h n0 hh (mul_left_cancel₀ a3 e2) i4
    exact ⟨G, g1, mul_left_cancel₀ n1 (by rw [mul_comm _ P, e1, g2]; ring), g3⟩
  swap
  · obtain ⟨bad, b1, b2⟩ := keep _ hδ i1
    choose E e1 e2 using fun u => curve1 (hδ u) (Fin.tail t)
    obtain ⟨w, w1, w2⟩ : ∃ w : K → K[X], (∀ x, (w x).natDegree ≤ δ) ∧
        ∀ θ x, (w x).eval θ = (yh bs fun u => (E u).eval θ).eval x :=
      ⟨fun x => ∑ u, E u * C (((bs u).map (algebraMap B K)).eval x), fun x =>
        natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_mul_C_le _ _).trans (e1 u),
        fun θ x => by simp only [yh, eval_finsetSum, eval_mul, eval_C]⟩
    have e3 : ∀ (ξ : F) u, MvPolynomial.aeval (Fin.tail t) (sub1 ξ (v u)) = (E u).eval (algebraMap F K ξ) :=
      fun ξ u => (AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (MvPolynomial.aeval (Fin.tail t)).comp
        (sub1 ξ)) fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp) _).trans (e2 u _).symm
    rw [← Fin.cons_self_tail t] at i2 i3
    simp only [← e2] at i2 i3
    choose! bw c1 c2 using fun x (hx : x ∈ S') => roots_bad (p := w x)
      (fun e => i2 x hx (by rw [← w2, e, eval_zero])) (w1 x)
    obtain ⟨Y, hY⟩ : ∃ Y : Finset K, ∀ θ, θ ∈ Y ↔ θ ∈ univ.image (algebraMap F K) ∧
        (yh bs fun u => (E u).eval θ) ≠ 0 ∧ ∃ f, HasFit S' (ext σ K).sg V' (μ * H + 3 * μ - 1 + 2 * μ) r
          (yh bs fun u => (E u).eval θ) f ∧ ¬ HasFit S' (ext σ K).sg V' (μ * H + 3 * μ - 1 + 2 * μ) r
            (yh bs fun u => (E u).eval (t 0)) f := ⟨filter _ _, fun _ => mem_filter⟩
    have c3 := round_count hσ hμ (by omega) (by omega) hj (by omega) (fun θ => yh bs fun u => (E u).eval θ)
      (fun θ => yh_deg σ hb _) w w1 w2 (t 0) (nz _ i2) Y fun θ h => ((hY θ).1 h).2
    refine ⟨bad ∪ (univ.filter fun ξ : F => algebraMap F K ξ ∈ S'.biUnion bw ∪ Y), (card_union_le _ _).trans ?_,
      fun ξ hξ => ?_⟩
    · have c4 := (card_le_card_of_injOn (s := (univ.filter fun ξ : F => algebraMap F K ξ ∈ S'.biUnion bw ∪ Y)) _ (fun ξ h =>
        (mem_filter.1 h).2) (algebraMap F K).injective.injOn).trans (card_union_le _ _)
      have c5 := card_biUnion_le_card_mul _ _ _ c1
      have c6 := b1.trans (Nat.mul_le_mul_right δ card_image_le)
      have c7 := Nat.mul_le_mul_right δ ha
      rw [cS, show #S - r = Θ + 1 by omega] at c3 f1
      have c8 : #Φ * δ + #Y ≤ a' * δ := Nat.le_of_mul_le_mul_right (by
        have := Nat.mul_le_mul_right δ f1
        have := Nat.mul_le_mul_right δ ha'
        nlinarith) (Nat.choose_pos hj)
      rw [cS] at c5
      rw [add_mul] at c7
      omega
    · simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hξ
      have i5 : ∀ x ∈ S', (yh bs fun u => (E u).eval (algebraMap F K ξ)).eval x ≠ 0 := fun x hx e =>
        hξ.2.1 (mem_biUnion.2 ⟨x, hx, c2 x hx _ ((w2 _ _).trans e)⟩)
      refine ⟨b2 ξ hξ.1, Fin.tail t, ?_⟩
      simp only [e3]
      exact ⟨i5, fun f hf => i3 f (by_contra fun hn => hξ.2.2 ((hY _).2
        ⟨mem_image_of_mem _ (mem_univ _), nz _ i5, f, hf, hn⟩))⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hl
    exact v0 _ _ (funext (Fintype.linearIndependent_iff.1 hκ _ e))
end ShortAgreementSets
