import DualFitFractions
/-! Components over F, the column step, invariants along folds. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F I : Type} [Field B] [Field F] [Algebra B F] [Fintype I] {μ H : ℕ} (σ : Split B B I μ)
local notation "ι" => algebraMap B F

/-- σ over F -/
noncomputable def ext (F : Type) [Field F] [Algebra B F] : Split F F (Fin μ) μ :=
  ⟨σ.sg.map (algebraMap B F), σ.monic.map _, by rw [natDegree_map, σ.deg], σ.pos, degreeLT.basis F μ⟩

noncomputable def lF (l : B[X] →ₗ[B] B) : F[X] →ₗ[F] F[X] :=
  (basisMonomials F).constr F fun n => (σ.lamOf l (monomial n 1)).map ι

lemma lF_mono (l) (n : ℕ) (a : F) : lF σ l (monomial n a) = a • (σ.lamOf l (monomial n 1)).map ι := by
  rw [← mul_one a, ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul, mul_one]
  exact congrArg _ ((basisMonomials F).constr_basis F _ n)

lemma lF_map (l) (p : B[X]) : lF σ l (p.map ι) = (σ.lamOf l p).map ι := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, σ.lamOf_add, Polynomial.map_add]
  | monomial n a =>
    have := σ.lamOf_C l a (monomial n 1)
    rw [algebraMap_eq, C_mul_monomial, mul_one] at this
    rw [map_monomial, lF_mono, this, Polynomial.map_mul, map_C, C_mul']

lemma lin_ext {f g : F[X] →ₗ[F] F[X]} (h : ∀ p : B[X], f (p.map ι) = g (p.map ι)) (p) : f p = g p :=
  LinearMap.congr_fun ((basisMonomials F).ext fun n => by simpa using h (monomial n 1)) p

lemma lF_sg (l) (p : F[X]) : lF σ l (σ.sg.map ι * p) = X * lF σ l p := by
  simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply] using lin_ext
    (f := lF σ l ∘ₗ LinearMap.mulLeft F (σ.sg.map ι)) (g := LinearMap.mulLeft F X ∘ₗ lF σ l) (fun p : B[X] => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← Polynomial.map_mul, lF_map, lF_map, σ.lamOf_sg, Polynomial.map_mul, map_X]) p

lemma semi {Ψ : F[X] →ₗ[F] F[X]} {s : F[X]} (h : ∀ p, Ψ (s * p) = X * Ψ p) (q p : F[X]) :
    Ψ (aeval s q * p) = q * Ψ p := by
  induction q using Polynomial.induction_on generalizing p with
  | C c => rw [aeval_C, algebraMap_eq, C_mul', C_mul', map_smul]
  | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
  | monomial n c ih => rw [pow_succ, ← mul_assoc, map_mul _ _ X, aeval_X, mul_assoc, ih, h, ← mul_assoc]

lemma lF_deg (l) {p : F[X]} (h : p.degree < (μ * H : ℕ)) : (lF σ l p).degree < H := by
  rw [p.as_sum_support, map_sum]
  refine deg_sum_lt _ fun n hn => ?_
  rw [lF_mono]
  exact (degree_smul_le _ _).trans_lt (degree_map_le.trans_lt (σ.lamOf_deg l ((degree_monomial_le _ _).trans_lt
    ((le_degree_of_ne_zero (mem_support_iff.1 hn)).trans_lt h))))

/-- the components p_u of p ∈ F[X] -/
noncomputable def cF (u : I) : F[X] →ₗ[F] F[X] := lF σ (σ.cmp_eq u).choose
lemma cF_map (u) (p : B[X]) : cF σ u (p.map ι) = (σ.cmp p u).map ι := by
  rw [cF, lF_map, ← (σ.cmp_eq u).choose_spec]

lemma expand (p : F[X]) : ∑ u, (σ.b u : B[X]).map ι * aeval (σ.sg.map ι) (cF σ u p) = p := by
  simpa using lin_ext (g := LinearMap.id) (f := ∑ u, LinearMap.mulLeft F ((σ.b u : B[X]).map ι) ∘ₗ
    (aeval (σ.sg.map ι)).toLinearMap ∘ₗ cF σ u) (fun p : B[X] => by
      conv_rhs => rw [← σ.asm_cmp p]
      simp [cF_map, Split.asm, Polynomial.map_sum, ← comp_eq_aeval, Polynomial.map_comp,
        -aeval_map_algebraMap]) p

/-- the column step for the fraction P / N(σ) -/
lemma colvec [Nonempty I] (H : ℕ) (N P : F[X]) : ∃ v : I → F, v ≠ 0 ∧ ∀ (κ : I → F) (h : F[X]),
    N ≠ 0 → h.degree < H → N * h = ∑ u, κ u • cF σ u P → ∑ u, κ u * v u ≠ 0 →
    ∃ G : F[X], G.degree < (μ * H : ℕ) ∧ P = aeval (σ.sg.map ι) N * G ∧ h = ∑ u, κ u • cF σ u G := by
  by_cases h : ∀ u, cF σ u P ∈ (degreeLT F H).map (LinearMap.mulLeft F N)
  · choose g h1 h2 using h
    have e : P = aeval (σ.sg.map ι) N * ∑ u, (σ.b u : B[X]).map ι * aeval (σ.sg.map ι) (g u) := by
      rw [← expand σ P, mul_sum]
      exact sum_congr rfl fun u _ => by rw [← h2, LinearMap.mulLeft_apply, map_mul, mul_left_comm]
    refine ⟨1, one_ne_zero, fun κ h hN _ e' _ => ⟨∑ u, (σ.b u : B[X]).map ι * aeval (σ.sg.map ι) (g u),
      deg_sum_lt _ fun u _ => (ext σ F).mul_aeval_deg
      (degree_map_le.trans_lt (σ.b_deg u)) (mem_degreeLT.1 (h1 u)), e, mul_left_cancel₀ hN ?_⟩⟩
    rw [e', mul_sum]
    exact sum_congr rfl fun u _ => by rw [mul_smul_comm, cF, ← semi (lF_sg σ _), ← e]
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨f, hf, hN⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
    refine ⟨fun u => f (cF σ u P), fun e => hf (congrFun e u), fun κ h _ hh e h0 => (h0 ?_).elim⟩
    have := (Submodule.mem_bot F).1 (hN ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem
      (mem_degreeLT.2 hh)))
    simpa [e] using this

/-- substitution of the first variable -/
noncomputable abbrev sub1 {n : ℕ} (ξ : F) : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval (Fin.cons (.C ξ) .X)

theorem Folds.inv {O : Type} {a n : ℕ} {y : O → I → F} {π π' : Proto O} {v : I → MvPolynomial (Fin n) F}
    {good : O → Prop} (Inv : ∀ n, (I → MvPolynomial (Fin n) F) → Prop)
    (step : ∀ n v δ, (∀ i, (v i).degreeOf 0 ≤ δ) → Inv (n + 1) v →
      ∃ bad : Finset F, #bad ≤ a * δ ∧ ∀ ξ ∉ bad, Inv n fun i => sub1 ξ (v i))
    (h : Folds a y π π' n v) (hg : π.RBR good) (hi : Inv n v) :
    π'.RBR fun o => good o ∧ Inv 0 fun i => .C (y o i) := by
  induction h with
  | done o => exact ⟨hg, hi⟩
  | send _ ih => exact fun m => ih m (hg m) hi
  | other _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc) hi⟩
  | @fold ε Al next next' n v δ hδ _ ih =>
    obtain ⟨bad, b1, b2⟩ := hg
    obtain ⟨bad', c1, c2⟩ := step n v δ hδ hi
    refine ⟨fun ξ => bad ξ ∨ ξ.1 ∈ bad', (Pr_or_le _ _).trans ?_, fun ξ hξ =>
      ih ξ (b2 ξ fun h => hξ (Or.inl h)) (c2 ξ fun h => hξ (Or.inr h))⟩
    rw [Pr_mem]
    push_cast
    gcongr
    exact_mod_cast (card_le_card inter_subset_right).trans c1

theorem FoldsAfter.lift {O R : Type} [Field R] [Algebra R F] {a : ℕ} {y : O → I → F} {π π' : Proto O}
    {good good' : O → Prop} (H : ∀ π π' n v, LinearIndependent R v → Folds a y π π' n v → π.RBR good →
      π'.RBR good') (h : FoldsAfter R a y π π') (hg : π.RBR good) : π'.RBR good' := by
  induction h with
  | start hv h => exact H _ _ _ _ hv h hg
  | send _ ih => exact fun m => ih m (hg m)
  | coin _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc)⟩

/-- finitely many nonzero combinations stay nonzero -/
lemma keep (L : Finset (I → F)) {n δ : ℕ} {v : I → MvPolynomial (Fin (n + 1)) F}
    (hδ : ∀ i, (v i).degreeOf 0 ≤ δ) (h : ∀ l ∈ L, ∑ i, l i • v i ≠ 0) : ∃ bad : Finset F,
    #bad ≤ #L * δ ∧ ∀ ξ ∉ bad, ∀ l ∈ L, ∑ i, l i • sub1 ξ (v i) ≠ 0 := by
  have : ∀ l ∈ L, ∃ bad : Finset F, #bad ≤ δ ∧ ∀ ξ, ∑ i, l i • sub1 ξ (v i) = 0 → ξ ∈ bad := fun l hl => by
    have hd : (∑ i, l i • v i).degreeOf 0 ≤ δ := (MvPolynomial.degreeOf_sum_le _ _ _).trans
      (Finset.sup_le fun i _ => by
        rw [MvPolynomial.smul_eq_C_mul]; exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hδ i))
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 (h l hl)
    simp only [← map_smul, ← map_sum]
    generalize ∑ i, l i • v i = p at *
    obtain ⟨bad, b1, b2⟩ := roots_bad (fun e => hm (by
      have := (MvPolynomial.monomial_le_degreeOf 0 (MvPolynomial.mem_support_iff.2 hm)).trans hd
      obtain ⟨i, hi⟩ : ∃ i : Fin (δ + 1), (i : ℕ) = m 0 := ⟨⟨m 0, by omega⟩, rfl⟩
      have h2 := congrArg (coeff · (i : ℕ)) e
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj, mul_ite, mul_one, mul_zero,
        sum_ite_eq, mem_univ, if_true, coeff_zero] at h2
      rwa [hi, Finsupp.cons_tail] at h2))
      (curve_deg fun j : Fin (δ + 1) => p.coeff (m.tail.cons j))
    refine ⟨bad, b1, fun ξ e => b2 ξ ?_⟩
    have := coeff_subst hd ξ m.tail
    rw [e] at this
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_comm (ξ ^ _)]
      using (this.symm.trans rfl : _ = (0 : F))
  choose! bad b1 b2 using this
  exact ⟨L.biUnion bad, card_biUnion_le_card_mul _ _ _ b1,
    fun ξ hξ l hl e => hξ (mem_biUnion.2 ⟨l, hl, b2 l hl ξ e⟩)⟩

lemma rep_sum [FiniteDimensional B F] {ζ : F} (hζ : IsGenerator B ζ) {J : Type} [Fintype J] (c : J → B)
    (y : J → F) : rep B ζ (∑ j, y j * ι (c j)) = ∑ j, C (c j) * rep B ζ (y j) := by
  have := rep_unique hζ (deg_sum_lt univ fun j _ =>
    deg_mul_lt (natDegree_C (c j)).le (rep_spec hζ (y j)).1 le_rfl)
  simpa only [map_sum, map_mul, aeval_C, (rep_spec hζ _).2, mul_comm (ι _)] using this

/-- Frobenius has order three on generators -/
lemma exists_three [Finite B] (h3 : Module.finrank B F = 3) (K : Type) [Field K] [Algebra F K]
    [Algebra B K] [IsScalarTower B F K] :
    ∃ φ : K →ₐ[B] K, ∀ ζ : F, IsGenerator B ζ → Three φ (algebraMap F K ζ) := by
  have := Module.finite_of_finrank_eq_succ h3
  have := Fintype.ofFinite B
  have := Module.finite_of_finite B (M := F)
  have o := (FiniteField.orderOf_frobeniusAlgHom B F).trans h3
  have e : ∀ x, FiniteField.frobeniusAlgHom B K (algebraMap F K x) =
    algebraMap F K (FiniteField.frobeniusAlgHom B F x) := fun x => by simp
  refine ⟨FiniteField.frobeniusAlgHom B K, fun ζ hζ => ⟨?_, fun h => ?_⟩⟩
  · rw [e, e, e]
    exact congrArg _ (AlgHom.congr_fun (o ▸ pow_orderOf_eq_one (FiniteField.frobeniusAlgHom B F)) ζ)
  · rw [e, (algebraMap F K).injective.eq_iff] at h
    have : FiniteField.frobeniusAlgHom B F = 1 := AlgHom.ext fun y => by
      rw [← (rep_spec hζ y).2, ← aeval_algHom_apply, h]; rfl
    simp [this] at o
end ShortAgreementSets
