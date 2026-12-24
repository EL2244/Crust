import ProjectedQuotients.CompilerDefinitions
import ProjectedQuotients.ModuleBasics
import PolyMultipliers.CompilerLastRound
import PolyMultipliers.PointBound
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator Realises)

section
variable {B K W : Type} [Field B] [Field K] [Algebra B K] [Fintype W] {M : K[X]} (hM : M.Monic)

lemma rep_deg (v : AdjoinRoot M) : (AdjoinRoot.modByMonicHom hM v).degree < M.natDegree := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [AdjoinRoot.modByMonicHom_mk, ← degree_eq_natDegree hM.ne_zero]
  exact degree_modByMonic_lt f hM

theorem functionals [Finite K] {τ : K →ₗ[B] B} (hτ : τ ≠ 0) :
    (∀ γ₀, ∃ L : AdjoinRoot M →ₗ[B] B, ∀ v, L v = τ (top hM (γ₀ * v))) ∧
    ∀ L : AdjoinRoot M →ₗ[B] B, ∃! γ₀, ∀ v, L v = τ (top hM (γ₀ * v)) := by
  have := (AdjoinRoot.powerBasis hM.ne_zero).finite
  have : Module.Finite B K := Module.Finite.of_finite
  have : Module.Finite B (AdjoinRoot M) := Module.Finite.trans K _
  let T : AdjoinRoot M →ₗ[B] Module.Dual B (AdjoinRoot M) := (LinearMap.mul B _).compr₂
    (τ ∘ₗ ((lcoeff K (M.natDegree - 1)) ∘ₗ AdjoinRoot.modByMonicHom hM).restrictScalars B)
  have hT : ∀ γ₀ v, T γ₀ v = τ (top hM (γ₀ * v)) := fun _ _ => rfl
  have hi : Function.Injective T := (injective_iff_map_eq_zero _).2 fun γ₀ h => by
    by_contra h0
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hτ
    set g := AdjoinRoot.modByMonicHom hM γ₀ with hg
    have e : AdjoinRoot.mk M g = γ₀ := AdjoinRoot.mk_leftInverse hM γ₀
    have g0 : g ≠ 0 := fun h => h0 (by rw [← e, h, map_zero])
    have hd : g.natDegree < M.natDegree := (natDegree_lt_iff_degree_lt g0).2 (rep_deg hM γ₀)
    have := hT γ₀ (AdjoinRoot.mk M (monomial (M.natDegree - 1 - g.natDegree) (g.leadingCoeff⁻¹ * a)))
    rw [h, ← e, ← map_mul, top, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hM).2 (by
      refine degree_lt_degree (natDegree_mul_le.trans_lt ?_)
      have := natDegree_monomial_le (g.leadingCoeff⁻¹ * a) (m := M.natDegree - 1 - g.natDegree)
      omega)] at this
    nth_rewrite 3 [show M.natDegree - 1 = g.natDegree + (M.natDegree - 1 - g.natDegree) by omega] at this
    rw [coeff_mul_monomial, coeff_natDegree, mul_inv_cancel_left₀ (leadingCoeff_ne_zero.2 g0)] at this
    exact ha this.symm
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hi
  refine ⟨fun γ₀ => ⟨T γ₀, hT γ₀⟩, fun L => ?_⟩
  obtain ⟨γ₀, rfl⟩ := hs L
  exact ⟨γ₀, hT γ₀, fun γ h => hi (LinearMap.ext fun v => (hT γ v).trans (h v).symm)⟩

lemma top_div {a : K} {v₀ v₁ : AdjoinRoot M} (h : AdjoinRoot.mk M (C a - X) * v₁ = v₀) :
    top hM v₁ * M.eval a = (AdjoinRoot.modByMonicHom hM v₀).eval a := by
  have d0 := rep_deg hM v₀
  have d1 := rep_deg hM v₁
  have e0 := AdjoinRoot.mk_leftInverse hM v₀
  have e1 := AdjoinRoot.mk_leftInverse hM v₁
  unfold top
  generalize AdjoinRoot.modByMonicHom hM v₀ = p₀ at *
  generalize AdjoinRoot.modByMonicHom hM v₁ = p₁ at *
  rw [degree_lt_iff_coeff_zero] at d0 d1
  have : (C a - X) * p₁ - p₀ + C (p₁.coeff (M.natDegree - 1)) * M = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (p := M) (dvd_add (AdjoinRoot.mk_eq_mk.1 ?_) (dvd_mul_left _ _)) ?_
    · rw [map_mul, e1, e0, h]
    · rw [degree_eq_natDegree hM.ne_zero, degree_lt_iff_coeff_zero]
      intro m hm
      rcases m with _ | m
      · have z : M.natDegree = 0 := by omega
        simp [sub_mul, d0 0 hm, d1 0 hm, z]
      · rw [coeff_add, coeff_sub, sub_mul, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, d0 _ hm, d1 _ hm]
        rcases hm.eq_or_lt with e | e
        · rw [← e, hM.coeff_natDegree, e]; simp
        · rw [d1 m (by omega), coeff_eq_zero_of_natDegree_lt e]; simp
  have := congrArg (eval a) this
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, sub_self, zero_mul, eval_zero] at this
  linear_combination this

theorem residue [Finite K] {a : B} (ha : M.eval (algebraMap B K a) ≠ 0) (ψ : W → AdjoinRoot M)
    (v γ₀ : AdjoinRoot M) (u : W → B) :
    top hM (γ₀ * (AEval.of B _ (AdjoinRoot.root M)).symm
      (quo (fun i => AEval.of B _ (AdjoinRoot.root M) (ψ i)) (AEval.of B _ (AdjoinRoot.root M) v) a u)) =
    (∑ i, (AdjoinRoot.modByMonicHom hM (γ₀ * ψ i)).eval (algebraMap B K a) * algebraMap B K (u i) -
      (AdjoinRoot.modByMonicHom hM (γ₀ * v)).eval (algebraMap B K a)) / M.eval (algebraMap B K a) := by
  have := (AdjoinRoot.powerBasis hM.ne_zero).finite
  have : Finite (AdjoinRoot M) := Module.finite_of_finite K
  have k : aeval (AdjoinRoot.root M) (C a - X : B[X]) = AdjoinRoot.mk M (C (algebraMap B K a) - X) := by
    rw [map_sub, map_sub, aeval_C, aeval_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      IsScalarTower.algebraMap_apply B K (AdjoinRoot M)]; rfl
  have hu : ∀ z : AEval B (AdjoinRoot M) (AdjoinRoot.root M), (C a - X : B[X]) • z = 0 → z = 0 := fun z hz => by
    have h1 := congrArg (AEval.of B _ (AdjoinRoot.root M)).symm hz
    rw [AEval.of_symm_smul, map_zero, k, smul_eq_mul] at h1
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective ((AEval.of B _ (AdjoinRoot.root M)).symm z)
    rw [← hf, ← map_mul, AdjoinRoot.mk_eq_zero, ← neg_sub, neg_mul, dvd_neg] at h1
    have h2 : IsCoprime M (X - C (algebraMap B K a)) :=
      ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 fun h => ha (dvd_iff_isRoot.1 h)).symm
    rw [AdjoinRoot.mk_eq_zero.2 (h2.dvd_of_dvd_mul_left h1)] at hf
    simpa using hf.symm
  have h1 := congrArg (AEval.of B _ (AdjoinRoot.root M)).symm (smul_inv hu (defect
    (fun i => AEval.of B _ (AdjoinRoot.root M) (ψ i)) (AEval.of B _ (AdjoinRoot.root M) v) (1, fun i => C (u i))))
  rw [AEval.of_symm_smul, k, smul_eq_mul] at h1
  rw [eq_div_iff ha, top_div hM (v₀ := ∑ i, algebraMap B K (u i) • (γ₀ * ψ i) - γ₀ * v)]
  · simp only [map_sub, map_sum, map_smul, eval_sub, eval_finsetSum, eval_smul, smul_eq_mul, mul_comm]
  · rw [mul_left_comm, quo, h1]
    simp [defect_apply, mul_sub, mul_sum]
end

variable {B₀ B F I W : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ : ℕ} (σ : Split B₀ B I μ)

lemma Delta_spec {D : B[X]} (hD : D.Monic) : (Delta σ hD).Monic ∧
    (Delta σ hD).natDegree = finrank B₀ B * D.natDegree ∧ D ∣ aeval σ.sg (Delta σ hD) := by
  have := (AdjoinRoot.powerBasis hD.ne_zero).finite
  have : Module.Finite B₀ (AdjoinRoot D) := Module.Finite.trans B _
  refine ⟨LinearMap.charpoly_monic _, (LinearMap.charpoly_natDegree _).trans ?_, AdjoinRoot.mk_eq_zero.1 ?_⟩
  · rw [← Module.finrank_mul_finrank B₀ B (AdjoinRoot D), (AdjoinRoot.powerBasis hD.ne_zero).finrank]; rfl
  · exact (aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) σ.sg _).symm.trans
      (Algebra.aeval_self_charpoly_lmul _)

lemma Ptil_deg {φ : Vec B W} (hD : φ.1.Monic) {d r₀ : ℕ} (h : nrm d φ ≤ r₀) (j : W × I) :
    (Ptil σ hD j).natDegree ≤ d / μ + finrank B₀ B * r₀ := by
  obtain ⟨h1, h2⟩ := PinProtocolCounts.nrm_le.1 h
  refine PolyMultLevels.natDegree_le_pred (n := d / μ + finrank B₀ B * r₀ + 1) (σ.cmp_deg ?_ _)
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
  rw [natDegree_divByMonic _ hD]
  have a := natDegree_mul_le (p := aeval σ.sg (Delta σ hD)) (q := φ.2 j.1)
  rw [PolyMultLevels.natDegree_aeval, (Delta_spec σ hD).2.1, σ.deg] at a
  have b := Nat.lt_div_mul_add (a := d) σ.pos
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  have c : t ≤ finrank B₀ B * μ * t := Nat.le_mul_of_pos_left _ (Nat.mul_pos finrank_pos σ.pos)
  have := h2 j.1
  have := σ.pos
  have : μ * (d / μ + finrank B₀ B * (φ.1.natDegree + t) + 1) =
    d / μ * μ + μ + finrank B₀ B * φ.1.natDegree * μ + finrank B₀ B * μ * t := by ring
  omega

lemma Psi_deg {φ : Vec B W} (hD : φ.1.Monic) {d r₀ H e : ℕ} (hn : nrm d φ ≤ r₀) {h : F[X]} (hh : h.natDegree ≤ H)
    {y : W × I → F[X]} (hy : ∀ j, (y j).natDegree ≤ e) :
    (Psi σ hD h y).natDegree ≤ finrank B₀ B * r₀ + max H (e + d / μ) := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_sum_le_of_forall_le _ _
    fun j _ => natDegree_mul_le.trans ?_))
  · have := Nat.mul_le_mul_left (finrank B₀ B) (PinProtocolCounts.nrm_le.1 hn).1
    rw [natDegree_map, (Delta_spec σ hD).2.1]; omega
  · have := Ptil_deg σ hD hn j
    have := hy j
    rw [natDegree_map]; omega

variable {σ} {ζ : F} {y : W × I → F[X]} {Φ : B[X] → F} {Mu : W → B[X]}
lemma Folding.real (H : Folding σ ζ y Φ Mu) :
    Realises σ ζ (fun j => (y j).eval ζ) (univ.sup fun i => (Mu i).natDegree) Φ Mu :=
  ⟨H.add, H.semi, fun i => le_sup (f := fun i => (Mu i).natDegree) (mem_univ i), H.weight⟩

lemma Folding.congr (H : Folding σ ζ y Φ Mu) {g g' : B[X]}
    (h : (Ideal.Quotient.mk _ g : FoldMod σ ζ) = Ideal.Quotient.mk _ g') : Φ g = Φ g' := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h)
  rw [show g = g' + aeval σ.sg (minpoly B₀ ζ) * t by rw [← ht]; ring, H.add, H.semi, minpoly.aeval]
  simp

theorem fold_sound (H : Folding σ ζ y Φ Mu) {φ : Vec B W} (hD : φ.1.Monic) {h : F[X]}
    (hΨ : (Psi σ hD h y).eval ζ ≠ 0) {g : B[X]} (hg : Φ g = h.eval ζ) :
    defect (R := FoldMod σ ζ) (fun i => Ideal.Quotient.mk _ (Mu i)) (Ideal.Quotient.mk _ g) φ ≠ 0 := by
  intro e
  obtain ⟨D', hD'⟩ := (Delta_spec σ hD).2.2
  have e1 : (Ideal.Quotient.mk _ (∑ i, Mu i * σ.asm fun u => Ptil σ hD (i, u)) : FoldMod σ ζ) =
      Ideal.Quotient.mk _ (aeval σ.sg (Delta σ hD) * g) := by
    have : ∀ i, (σ.asm fun u => Ptil σ hD (i, u)) = D' * φ.2 i := fun i => by
      refine (σ.asm_cmp (aeval σ.sg (Delta σ hD) * φ.2 i /ₘ φ.1)).trans ?_
      rw [hD', mul_assoc, mul_divByMonic_cancel_left _ hD]
    have e2 : ∀ a b : B[X], a • (Ideal.Quotient.mk _ b : FoldMod σ ζ) = Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b :=
      fun _ _ => rfl
    simp only [defect_apply, e2, sub_eq_zero] at e
    simp only [this, hD', map_sum, map_mul]
    rw [mul_right_comm, ← e, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have e3 := H.congr e1
  rw [H.real.apply_asm (Ptil σ hD), PolyMultLevels.fold_eval, H.semi, hg] at e3
  refine hΨ ?_
  simp only [Psi, eval_sub, eval_mul, eval_finsetSum, eval_map_algebraMap, e3]
  ring

variable [Fintype B] [Finite F] {L : Type} [Field L] [Finite L] [Algebra B L] [Algebra F L]

lemma fold_dvd (hL : Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ : IsGenerator B₀ ζ) {p : B[X]}
    (hp : Irreducible p) (h : p ∣ aeval σ.sg (minpoly B₀ ζ)) : finrank B L ∣ p.natDegree := by
  have := Fact.mk hp
  have := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have : Finite (AdjoinRoot p) := Module.finite_of_finite B
  have := Fintype.ofFinite (AdjoinRoot p)
  have : Module.Finite B₀ F := Module.Finite.of_finite
  have hc : Fintype.card (AdjoinRoot p) = Fintype.card B ^ p.natDegree := by
    rw [Module.card_eq_pow_finrank (K := B), (AdjoinRoot.powerBasis hp.ne_zero).finrank]; rfl
  have h1 : aeval (AdjoinRoot.mk p σ.sg) (minpoly B₀ ζ) = 0 :=
    (aeval_algHom_apply ((AdjoinRoot.mkₐ p).restrictScalars B₀) σ.sg _).trans (AdjoinRoot.mk_eq_zero.2 h)
  have h2 := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (.of_finite B₀ ζ)) h1
    (minpoly.monic (.of_finite B₀ ζ))
  have h3 : ∀ a : F, a ^ Fintype.card B ^ p.natDegree = a := fun a => by
    obtain ⟨t, ht⟩ := minpoly.dvd B₀ (AdjoinRoot.mk p σ.sg)
      (p := PolyMultLevels.rep B₀ ζ a ^ Fintype.card B ^ p.natDegree - PolyMultLevels.rep B₀ ζ a)
      (by rw [map_sub, map_pow, ← hc, FiniteField.pow_card, sub_self])
    have := congrArg (aeval ζ) ht
    rwa [← h2, map_sub, map_pow, (PolyMultLevels.rep_spec hζ a).2, map_mul, minpoly.aeval, zero_mul, sub_eq_zero] at this
  rw [← FiniteField.orderOf_frobeniusAlgHom B L]
  refine orderOf_dvd_of_pow_eq_one (AlgHom.ext_of_adjoin_eq_top hL ?_)
  rintro _ ⟨a, rfl⟩
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  simp only [← map_pow, h3]; rfl

lemma fold_min : minpoly B (Algebra.lsmul B B (FoldMod σ ζ) (X : B[X])) ∣ aeval σ.sg (minpoly B₀ ζ) := by
  refine minpoly.dvd _ _ (LinearMap.ext fun v => ?_)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [aeval_lsmul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))

theorem fold_gap (hL : Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ : IsGenerator B₀ ζ) :
    Gap B (FoldMod σ ζ) (finrank B L) := fun p hp h =>
  Nat.le_of_dvd hp.natDegree_pos (fold_dvd hL hζ hp (h.trans fold_min))

theorem fold_gap_two (hL : Algebra.adjoin B (Set.range (algebraMap F L)) = ⊤) (hζ : IsGenerator B₀ ζ)
    (hr : ∀ θ : L, aeval θ (aeval σ.sg (minpoly B₀ ζ)) ≠ 0) : Gap B (FoldMod σ ζ) (2 * finrank B L) := by
  intro p hp h
  have h := h.trans fold_min
  obtain ⟨t, ht⟩ := fold_dvd hL hζ hp h
  have := hp.natDegree_pos
  obtain rfl | rfl | h2 : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
  · omega
  · exfalso
    have := Fintype.ofFinite L
    have h3 := hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 (show p.natDegree ∣ finrank B L by simp [ht])
    rw [Nat.card_eq_fintype_card, ← Module.card_eq_pow_finrank] at h3
    have h4 : (p.map (algebraMap B L)).Splits := by
      refine Splits.of_dvd (g := X ^ Fintype.card L - X) ?_
        (FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card) (by simpa using map_dvd (algebraMap B L) h3)
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq L Fintype.one_lt_card]; rfl
    obtain ⟨θ, hθ⟩ := h4.exists_eval_eq_zero (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.1 ‹_›).ne')
    exact hr θ (aeval_eq_zero_of_dvd_aeval_eq_zero h (by rwa [← eval_map_algebraMap]))
  · rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ h2

omit [Finite F] [Fintype B] in
theorem fold_error {Zs : Finset F} {Ψ : F[X]} (hΨ : Ψ ≠ 0) {m : ℕ} (hm : Ψ.natDegree ≤ m) :
    Pr (fun ζ : Zs => Ψ.eval ζ.1 = 0) ≤ m / #Zs := by
  rw [← Fintype.card_coe]
  refine PolyMultLevels.Pr_le_of_card (le_trans ?_ (((Multiset.toFinset_card_le _).trans (card_roots' Ψ)).trans hm))
  exact card_le_card_of_injOn Subtype.val (fun a ha => by simpa [hΨ] using ha) Subtype.val_injective.injOn

theorem fold_round {O Wit : Type} {Zs : Finset F} {π₀ : Proto O} {ok : O → Prop} {h : O → F[X]}
    {y : O → W × I → F[X]} {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]} {d r₀ H e : ℕ} {εζ : ℝ≥0}
    {Rd : Vec B W → Option Wit} {Rel : Wit → Prop} (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    (hh : ∀ o, (h o).natDegree ≤ H) (hy : ∀ o j, (y o j).natDegree ≤ e)
    (hε : ((finrank B₀ B * r₀ + max H (e + d / μ) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ φ (hφ : IsFrac φ), nrm d φ ≤ r₀ → (¬ ∃ w ∈ Rd φ, Rel w) →
      π₀.RBR fun o => ¬ ok o ∨ Psi σ hφ.1 (h o) (y o) ≠ 0) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) Rd Rel (foldRound σ Zs π₀ εζ) := by
  intro φ hφ hn hw
  rw [foldRound, Proto.rbr_bind]
  refine (h0 φ hφ hn hw).mono fun o ho => ho.elim (fun ho => Proto.rbr_coin_of_forall fun ζ v' => Or.inl fun h => ho h.1)
    fun ho => ⟨_, (fold_error ho (Psi_deg σ hφ.1 hn (hh o) (hy o))).trans hε, fun ζ hζ v' => ?_⟩
  refine or_iff_not_imp_left.2 fun hc => ?_
  have := fold_sound (hF o ζ ζ.2) hφ.1 hζ (not_not.1 hc).2
  rwa [Ideal.Quotient.mk_out] at this
end ProjQuotientTest
