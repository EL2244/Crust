import ProjectedQuotients.BlockFoldCheck
import ProjectedQuotients.CompiledKnowledge
/-! The two readings, the doubled gap, and the polynomial commitment. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr Proto Split IsGenerator LastRound)

lemma coprime_charpoly {B₀ V : Type} [Field B₀] [AddCommGroup V] [Module B₀ V] [FiniteDimensional B₀ V]
    (T : End B₀ V) {M₀ : B₀[X]} (h : IsUnit (aeval T M₀)) : IsCoprime T.charpoly M₀ := by
  refine isCoprime_of_irreducible_dvd (fun h => T.charpoly_monic.ne_zero h.1) fun q hq h1 h2 => ?_
  have := Fact.mk hq
  have r : ∀ p, q ∣ p → (p.map (algebraMap B₀ (AdjoinRoot q))).eval (AdjoinRoot.root q) = 0 := fun p hp => by
    rw [eval_map_algebraMap, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hp
  obtain ⟨w, hw⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly (T.baseChange (AdjoinRoot q)) (AdjoinRoot.root q)).2
    (by rw [LinearMap.charpoly_baseChange]; exact r _ h1)).exists_hasEigenvector
  have e := End.aeval_apply_of_hasEigenvector (p := M₀.map (algebraMap B₀ (AdjoinRoot q))) hw
  rw [r _ h2, zero_smul, aeval_map_algebraMap] at e
  have u := h.map (End.baseChangeHom B₀ (AdjoinRoot q) V)
  rw [← aeval_algHom_apply] at u
  exact hw.2 ((injective_iff_map_eq_zero _).1 ((End.isUnit_iff _).1 u).1 w e)

variable {B₀ B F I W : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [FiniteDimensional B₀ B] [Fintype I] [Fintype W] {μ : ℕ} {σ : Split B₀ B I μ}

theorem read_part {φ : Vec B W} (hD : φ.1.Monic) {H : ℕ} {h : F[X]} (hh : h.degree < H) {y : W × I → F}
    (e : Psi σ hD h (fun j => C (y j)) = 0) :
    h = PolyMultLevels.fold y fun j => (Ptil σ hD j /ₘ Delta σ hD) %ₘ X ^ H := by
  have m := (Delta_spec σ hD).1
  have := congrArg (modByMonicHom (X ^ H : F[X]) ∘ₗ divByMonicHom ((Delta σ hD).map (algebraMap B₀ F)))
    (sub_eq_zero.1 e)
  simp only [← smul_eq_C_mul, map_sum, map_smul] at this
  simp only [LinearMap.comp_apply, divByMonicHom_apply, modByMonicHom_apply] at this
  rw [mul_comm, mul_divByMonic_cancel_left _ (m.map _),
    (modByMonic_eq_self_iff (monic_X_pow H)).2 (by rwa [degree_X_pow])] at this
  simp only [PolyMultLevels.fold, map_modByMonic _ (monic_X_pow H), map_divByMonic _ m, Polynomial.map_pow, map_X,
    ← smul_eq_C_mul]
  exact this

theorem Delta_coprime {D : B[X]} (hD : D.Monic) {r₀ : ℕ} (hr : D.natDegree ≤ r₀) {M₀ : B₀[X]}
    (hM : ∀ p, Irreducible p → p ∣ aeval σ.sg M₀ → r₀ < p.natDegree) : IsCoprime (Delta σ hD) M₀ := by
  have := (AdjoinRoot.powerBasis hD.ne_zero).finite
  have : Module.Finite B₀ (AdjoinRoot D) := Module.Finite.trans B _
  refine coprime_charpoly _ ?_
  obtain ⟨a, b, e⟩ : IsCoprime D (aeval σ.sg M₀) := isCoprime_of_irreducible_dvd (fun h => hD.ne_zero h.1)
    fun p hp h1 h2 => absurd ((hM p hp h2).trans_le (natDegree_le_of_dvd h1 hD.ne_zero)) (by omega)
  rw [aeval_algHom_apply]
  refine IsUnit.map _ (IsUnit.of_mul_eq_one_right (AdjoinRoot.mk D b) ?_)
  have k : aeval (AdjoinRoot.mk D σ.sg) M₀ = AdjoinRoot.mk D (aeval σ.sg M₀) :=
    aeval_algHom_apply ((AdjoinRoot.mkₐ D).restrictScalars B₀) σ.sg _
  simpa [k] using congrArg (AdjoinRoot.mk D) e

theorem read_mod {φ : Vec B W} (hD : φ.1.Monic) {M₀ : B₀[X]} (hc : IsCoprime (Delta σ hD) M₀) {h : F[X]}
    {y : W × I → F[X]} (e : Psi σ hD h y = 0) {f : W × I → B₀[X]}
    (hf : ∀ j, AdjoinRoot.mk M₀ (f j) = .mk M₀ (Ptil σ hD j) * Ring.inverse (.mk M₀ (Delta σ hD))) :
    M₀.map (algebraMap B₀ F) ∣ h - ∑ j, y j * (f j).map (algebraMap B₀ F) := by
  have u : IsUnit (AdjoinRoot.mk M₀ (Delta σ hD)) := by
    obtain ⟨a, b, e⟩ := hc
    exact IsUnit.of_mul_eq_one_right (AdjoinRoot.mk M₀ a) (by simpa using congrArg (AdjoinRoot.mk M₀) e)
  refine (hc.map (mapRingHom (algebraMap B₀ F))).symm.dvd_of_dvd_mul_right ?_
  rw [coe_mapRingHom, sub_mul, sub_eq_zero.1 e, sum_mul, ← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [mul_assoc, ← mul_sub, ← Polynomial.map_mul, ← Polynomial.map_sub]
  refine (Polynomial.map_dvd _ (AdjoinRoot.mk_eq_mk.1 ?_)).mul_left _
  rw [map_mul, hf, mul_assoc, Ring.inverse_mul_cancel _ u, mul_one]

section
variable [Fintype B] [Finite F] {O : Type} {Zs : Finset F} {π₀ : Proto O} {ok : O → Prop} {h : O → F[X]}
  {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]} {d r₀ H e : ℕ} {εζ : ℝ≥0}

theorem sound_part {y : O → W × I → F} {Rel : (W × I → B₀[X]) → Prop} (hk : d + 1 = μ * H)
    (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (fun j => C (y o j)) (Φ o ζ) (Mu o ζ)) (hh : ∀ o, (h o).degree < H)
    (hε : ((finrank B₀ B * r₀ + (H - 1) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ f : W × I → B₀[X], (∀ j, (f j).degree < H) → ¬ Rel f → π₀.RBR fun o => ok o → h o ≠ PolyMultLevels.fold (y o) f) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readPart σ H) Rel (foldRound σ Zs π₀ εζ) := by
  have : d / μ < H := Nat.div_lt_of_lt_mul (by omega)
  refine fold_round (e := 0) hF (fun o => PolyMultLevels.natDegree_le_pred (hh o)) (fun o j => (natDegree_C _).le)
    (by rwa [max_eq_left (by omega)]) fun φ hφ _ hw => (h0 _ (fun j => ?_) fun h => hw ⟨_, dif_pos hφ.1, h⟩).mono
      fun o ho => or_iff_not_imp_left.2 fun hc e => ho (not_not.1 hc) (read_part hφ.1 (hh o) e)
  exact degree_X_pow (R := B₀) H ▸ degree_modByMonic_lt _ (monic_X_pow H)

theorem sound_mod {y : O → W × I → F[X]} {M₀ : B₀[X]} {Rel : (W × I → AdjoinRoot M₀) → Prop}
    (hM : ∀ p, Irreducible p → p ∣ aeval σ.sg M₀ → r₀ < p.natDegree)
    (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ)) (hh : ∀ o, (h o).natDegree ≤ H)
    (hy : ∀ o j, (y o j).natDegree ≤ e) (hε : ((finrank B₀ B * r₀ + max H (e + d / μ) : ℕ) : ℝ) / #Zs ≤ εζ)
    (h0 : ∀ f : W × I → B₀[X], ¬ Rel (fun j => .mk M₀ (f j)) → π₀.RBR fun o => ok o →
      ¬ M₀.map (algebraMap B₀ F) ∣ h o - ∑ j, y o j * (f j).map (algebraMap B₀ F)) :
    SoundFF d r₀ (foldEnds σ Zs ok h Φ Mu) (readMod σ M₀) Rel (foldRound σ Zs π₀ εζ) := by
  refine fold_round hF hh hy hε fun φ hφ hn hw => ?_
  choose f hf using fun j => AdjoinRoot.mk_surjective
    (AdjoinRoot.mk M₀ (Ptil σ hφ.1 j) * Ring.inverse (.mk M₀ (Delta σ hφ.1)))
  exact (h0 f fun h => hw ⟨_, dif_pos hφ.1, funext hf ▸ h⟩).mono fun o ho => or_iff_not_imp_left.2
    fun hc e => ho (not_not.1 hc) (read_mod hφ.1 (Delta_coprime hφ.1 (PinProtocolCounts.nrm_le.1 hn).1 hM) e hf)

theorem fold_complete {y : O → W × I → F[X]} (hF : ∀ o, ∀ ζ ∈ Zs, Folding σ ζ (y o) (Φ o ζ) (Mu o ζ))
    {f : W → B[X]} (h0 : π₀.Complete fun o => ok o ∧
      h o = ∑ j, y o j * (σ.cmp (f j.1) j.2).map (algebraMap B₀ F)) :
    (foldRound σ Zs π₀ εζ).Complete fun t => (foldEnds σ Zs ok h Φ Mu).ok t ∧
      ∑ i, f i • (foldEnds σ Zs ok h Φ Mu).ψ t i = (foldEnds σ Zs ok h Φ Mu).v t := by
  refine (Proto.complete_bind _ _).2 (h0.mono fun o ho ζ =>
    ⟨Ideal.Quotient.mk _ (∑ i, Mu o ζ i * f i), ⟨ho.1, ?_⟩, ?_⟩)
  · have := (hF o ζ ζ.2).real.apply_asm fun j => σ.cmp (f j.1) j.2
    simp only [σ.asm_cmp, PolyMultLevels.fold_eval] at this
    refine ((hF o ζ ζ.2).congr (Ideal.Quotient.mk_out _)).trans (this.trans ?_)
    simp only [ho.2, eval_finsetSum, eval_mul, eval_map_algebraMap]
  · show _ = Ideal.Quotient.mk _ _
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm]; rfl
end

theorem folding_product {ζ : F} {y : W × I → F[X]} {f : W → B₀[X]} {y'' : I → F}
    (h : ∀ i u, (y (i, u)).eval ζ = aeval ζ (f i) * y'' u) :
    Folding σ ζ y (fun p => ∑ u, y'' u * aeval ζ (σ.cmp p u)) fun i => aeval σ.sg (f i) := by
  choose l hl using σ.cmp_eq
  have s : ∀ (q : B₀[X]) p, ∑ u, y'' u * aeval ζ (σ.cmp (aeval σ.sg q * p) u) =
      aeval ζ q * ∑ u, y'' u * aeval ζ (σ.cmp p u) := fun q p => by
    simp only [hl, σ.lamOf_semi, map_mul, mul_sum, mul_left_comm]
  refine ⟨fun p p' => by simp only [hl, σ.lamOf_add, map_add, mul_add, sum_add_distrib], s, fun i u => ?_⟩
  have : (σ.b u : B[X]) = σ.asm (Pi.single u 1) := by
    rw [Split.asm, sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]; simp
  rw [s, h, this, σ.cmp_asm, sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
  simp

theorem folding_exists [Finite F] {ζ : F} (hζ : IsGenerator B₀ ζ) (y : W × I → F[X]) :
    ∃ Φ Mu, Folding σ ζ y Φ Mu := by
  have : Module.Finite B₀ F := .of_finite
  obtain ⟨τ, hτ⟩ := exists_ne (0 : Module.Dual B₀ B)
  obtain ⟨bs, hb⟩ := PolyMultLevels.exists_dual σ hτ
  have := PolyMultLevels.realises_dual σ hζ hb fun j => (y j).eval ζ
  exact ⟨fun p => aeval ζ (σ.lam τ p), σ.multiplier bs (fun j => (y j).eval ζ) ζ, this.add, this.semi, this.weight⟩

theorem no_root [Fintype F] [Algebra B F] [IsScalarTower B₀ B F] [Algebra (ZMod 2) F] {σ₁ : B[X]}
    (hσ : σ.sg = σ₁ ^ 2 + σ₁) {ζ : F} (hζ : Algebra.trace (ZMod 2) F ζ = 1) (θ : F) :
    aeval θ (aeval σ.sg (minpoly B₀ ζ)) ≠ 0 := fun h => by
  have : Finite B₀ := Finite.of_injective _ (algebraMap B₀ F).injective
  have h1 : aeval (aeval θ σ.sg) (minpoly B₀ ζ) = 0 :=
    (aeval_algHom_apply ((aeval θ).restrictScalars B₀) σ.sg _).trans h
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic ζ) h1
  have t := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F) (g (aeval θ σ₁))
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at t
  rw [← hg, hσ, map_add, map_pow, map_add, map_pow, map_add] at hζ
  dsimp only at t
  rw [t, CharTwo.add_self_eq_zero] at hζ
  exact zero_ne_one hζ

theorem fold_mod {R' : Type} [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R']
    {ζ : F} {y : W × I → F[X]} {ψ' : W → R'} (Φ : R' →+ F)
    (semi : ∀ (f : B₀[X]) m, Φ (aeval σ.sg f • m) = aeval ζ f * Φ m)
    (wt : ∀ i u, Φ ((σ.b u : B[X]) • ψ' i) = (y (i, u)).eval ζ) (f : W × I → B₀[X]) :
    Φ (∑ i, (σ.asm fun u => f (i, u)) • ψ' i) = (∑ j, y j * (f j).map (algebraMap B₀ F)).eval ζ := by
  simp only [Split.asm, sum_smul, map_sum, eval_finsetSum, eval_mul, eval_map_algebraMap, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by rw [mul_comm, mul_smul, semi, wt, mul_comm]

section Commitment
variable {B F W : Type} [Field B] [Fintype B] [Field F] [Algebra B F] [Finite F] [Fintype W]
  {μ H : ℕ} [NeZero μ] {Zs : Finset F}

lemma open_smul (ζ : F) (f : B[X]) (m : OpenMod B μ ζ) :
    (AEval.of B _ _).symm (aeval (monomials B μ).sg f • m) = aeval ζ f • (AEval.of B _ _).symm m := by
  rw [AEval.of_symm_smul, ← aeval_algHom_apply, show (monomials B μ).sg = X ^ μ from rfl, map_pow, aeval_X,
    root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, aeval_algebraMap_apply, algebraMap_smul]

theorem open_gap {ζ : F} (hζ : IsGenerator B ζ) : Gap B (OpenMod B μ ζ) (finrank B F) := fun p hp h =>
  Nat.le_of_dvd hp.natDegree_pos (fold_dvd (σ := monomials B μ) (L := F) (by simp) hζ hp (h.trans
    (minpoly.dvd _ _ (LinearMap.ext fun v => by
      rw [aeval_lsmul]
      exact (AEval.of B _ _).symm.injective (by rw [open_smul, minpoly.aeval]; simp)))))

lemma open_eval (ζ χ : F) (y : W → F) (f : W × Fin μ → B[X]) :
    (AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ (NeZero.ne μ)) ((AEval.of B _ _).symm
      (∑ i, ((monomials B μ).asm fun u => f (i, u)) • (AEval.of B _ _ (AdjoinRoot.of _ (y i)) : OpenMod B μ ζ)))).eval χ =
    (PolyMultLevels.fold (fun j : W × Fin μ => y j.1 * χ ^ (j.2 : ℕ)) f).eval ζ := by
  refine fold_mod (σ := monomials B μ) (y := fun j => C (y j.1 * χ ^ (j.2 : ℕ)))
    ((leval χ ∘ₗ AdjoinRoot.modByMonicHom (monic_X_pow_sub_C ζ (NeZero.ne μ))).toAddMonoidHom.comp
      (AEval.of B _ _).symm.toLinearMap.toAddMonoidHom) (fun f m => ?_) (fun i u => ?_) f
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, open_smul, map_smul,
      smul_eq_mul]
  · have : ((monomials B μ).b u : B[X]) = X ^ (u : ℕ) := by simp [monomials]
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, AEval.of_symm_smul,
      LinearEquiv.symm_apply_apply, this, map_pow, aeval_X, smul_eq_mul, LinearMap.comp_apply]
    rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff (monic_X_pow_sub_C ζ (NeZero.ne μ))).2 (by
        rw [degree_X_pow_sub_C (NeZero.pos μ), mul_comm]
        exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast u.2))]
    show eval χ _ = _
    rw [eval_mul, eval_pow, eval_X, eval_C, eval_C, mul_comm]

omit [Fintype B] [Finite F] in
lemma open_claim (χ : F) (y : W → F) (f : W × Fin μ → B[X]) :
    (PolyMultLevels.fold (fun j : W × Fin μ => y j.1 * χ ^ (j.2 : ℕ)) f).eval (χ ^ μ) =
      ∑ i, y i * aeval χ (∑ u : Fin μ, X ^ (u : ℕ) * (f (i, u)).comp (X ^ μ)) := by
  simp [PolyMultLevels.fold_eval, Fintype.sum_prod_type, mul_sum, mul_assoc, aeval_comp]

theorem open_sound {d r₀ : ℕ} (hk : d + 1 = μ * H) (st : Claim F W) :
    SoundFF d r₀ (openEnds B μ H Zs) (readPart (monomials B μ) H) (Opens H st) (openRound B μ H Zs r₀ st) := by
  intro φ hφ hn hw h
  obtain ⟨y, χ, z⟩ := st
  have hh := mem_degreeLT.1 h.2
  by_cases e : Psi (monomials B μ) hφ.1 h.1 (fun j => C (y j.1 * χ ^ (j.2 : ℕ))) = 0
  · refine Proto.rbr_coin_of_forall fun ζ v' => Or.inl fun hc => hw ⟨_, dif_pos hφ.1, fun j => ?_, ?_⟩
    · exact degree_X_pow (R := B) H ▸ degree_modByMonic_lt _ (monic_X_pow H)
    · have h1 : h.1.eval (χ ^ μ) = z := hc.1
      rw [read_part hφ.1 hh e, open_claim] at h1
      exact h1
  · have : d / μ < H := Nat.div_lt_of_lt_mul (by omega)
    refine ⟨_, (fold_error e (m := H - 1 + r₀) ((Psi_deg _ hφ.1 hn (PolyMultLevels.natDegree_le_pred hh) (e := 0)
      fun j => (natDegree_C _).le).trans (by rw [finrank_self]; omega))).trans (by
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]), fun ζ hζ v' => ?_⟩
    refine or_iff_not_imp_left.2 fun hc e' => hζ ?_
    obtain ⟨D', hD'⟩ := (Delta_spec (monomials B μ) hφ.1).2.2
    have a : ∀ i, ((monomials B μ).asm fun u => Ptil (monomials B μ) hφ.1 (i, u)) = D' * φ.2 i := fun i => by
      refine ((monomials B μ).asm_cmp (aeval (monomials B μ).sg (Delta (monomials B μ) hφ.1) * φ.2 i /ₘ φ.1)).trans ?_
      rw [hD', mul_assoc, mul_divByMonic_cancel_left _ hφ.1]
    have b := open_eval ζ.1 χ y (Ptil (monomials B μ) hφ.1)
    have c : ∑ i, φ.2 i • (AEval.of B _ _ (AdjoinRoot.of _ (y i)) : OpenMod B μ ζ.1) = φ.1 • v' := sub_eq_zero.1 e'
    simp only [a, mul_smul, ← smul_sum, c] at b
    rw [← mul_smul, mul_comm, ← hD', open_smul, map_smul, eval_smul, (not_not.1 hc).2] at b
    rw [Psi, eval_sub, eval_mul, eval_map_algebraMap, mul_comm]
    exact sub_eq_zero.2 b

theorem open_complete {r₀ : ℕ} {st : Claim F W} {f : W × Fin μ → B[X]} (hf : Opens H st f) :
    (openRound B μ H Zs r₀ st).Complete fun t => (openEnds B μ H Zs).ok t ∧
      ∑ i, ((monomials B μ).asm fun u => f (i, u)) • (openEnds B μ H Zs).ψ t i = (openEnds B μ H Zs).v t := by
  obtain ⟨y, χ, z⟩ := st
  exact ⟨⟨PolyMultLevels.fold (fun j : W × Fin μ => y j.1 * χ ^ (j.2 : ℕ)) f, mem_degreeLT.2 (PolyMultLevels.fold_deg _ hf.1)⟩, fun ζ =>
    ⟨_, ⟨(open_claim χ y f).trans hf.2, open_eval ζ.1 χ y f⟩, rfl⟩⟩
end Commitment
end ProjQuotientTest
