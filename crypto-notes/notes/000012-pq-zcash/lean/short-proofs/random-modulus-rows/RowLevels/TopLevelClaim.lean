import RowLevels.TowerDefs
import ProjectedQuotients.PolynomialCommitmentReading
/-! The final claim of the last level. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]
variable (L : Last B F)
lemma M_deg' (ζ : F) : (C ζ).degree < (L.σ.sg.map (algebraMap B F)).degree := by
  rw [degree_map, degree_eq_natDegree L.σ.monic.ne_zero, L.σ.deg]
  exact degree_C_le.trans_lt (by exact_mod_cast L.σ.pos)
lemma M_monic (ζ : F) : (L.M ζ).Monic := (L.σ.monic.map _).sub_of_left (M_deg' L ζ)
lemma M_deg (ζ : F) : (L.M ζ).degree = L.μ := by
  rw [Last.M, degree_sub_eq_left_of_degree_lt (M_deg' L ζ), degree_map, degree_eq_natDegree L.σ.monic.ne_zero, L.σ.deg]
lemma rank_c : finrank B F = L.c := by rw [finrank_eq_card_basis L.θ, Fintype.card_fin]
instance (ζ : F) : Finite (AdjoinRoot (L.M ζ)) :=
  have := (AdjoinRoot.powerBasis (M_monic L ζ).ne_zero).finite
  Module.finite_of_finite F
abbrev Md (ζ : F) := AEval B (AdjoinRoot (L.M ζ)) (AdjoinRoot.root (L.M ζ))
lemma root_ev (ζ : F) (f : B[X]) : aeval (AdjoinRoot.root (L.M ζ)) f = AdjoinRoot.mk _ (f.map (algebraMap B F)) := by
  rw [← AdjoinRoot.aeval_eq, aeval_map_algebraMap]
lemma md_smul (ζ : F) (f : B[X]) (m : Md L ζ) :
    (AEval.of B _ _).symm (aeval L.σ.sg f • m) = aeval ζ f • (AEval.of B _ _).symm m := by
  rw [AEval.of_symm_smul, ← aeval_algHom_apply, root_ev, (AdjoinRoot.mk_eq_mk (f := L.M ζ) (g := L.σ.sg.map (algebraMap B F))
    (h := C ζ)).2 dvd_rfl,
    AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, aeval_algebraMap_apply, algebraMap_smul]
lemma md_gap {ζ : F} (hζ : IsGenerator B ζ) : ProjQuotientTest.Gap B (Md L ζ) L.c := fun p hp h =>
  rank_c L ▸ Nat.le_of_dvd hp.natDegree_pos (ProjQuotientTest.fold_dvd (σ := L.σ) (L := F) (by simp) hζ hp (h.trans
    (minpoly.dvd _ _ (LinearMap.ext fun v => by
      rw [ProjQuotientTest.aeval_lsmul]
      exact (AEval.of B _ _).symm.injective (by rw [md_smul, minpoly.aeval]; simp)))))
lemma mod_small (ζ : F) {f : F[X]} (h : f.degree < L.μ) :
    AdjoinRoot.modByMonicHom (M_monic L ζ) (AdjoinRoot.mk _ f) = f := by
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (M_monic L ζ)).2 (by rwa [M_deg])]
lemma b_small (a : F) (u) : (C a * (L.σ.b u : B[X]).map (algebraMap B F)).degree < L.μ :=
  deg_mul_lt (d := 0) (natDegree_C _).le (by rw [degree_map]; exact mem_degreeLT.1 (L.σ.b u).2) le_rfl

lemma form (y : (Fin L.ν → Bool) → F) : ∃ l : Dual F F[X], ∀ u, l ((L.σ.b u : B[X]).map (algebraMap B F)) = y u := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (L.σ.b.constr B y)
  refine ⟨(basisMonomials F).constr F fun n => l (X ^ n), fun u => ?_⟩
  rw [← L.σ.b.constr_basis B y u, ← hl, LinearMap.comp_apply, Submodule.subtype_apply]
  generalize (L.σ.b u : B[X]) = g
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [map_monomial, ← mul_one (algebraMap B F a), ← smul_eq_mul, ← smul_monomial, map_smul,
      ← smul_X_eq_monomial (a := a), map_smul, algebraMap_smul]
    exact congrArg _ ((basisMonomials F).constr_basis F _ n)

noncomputable def psi' (ζ : F) (ρ : Fin L.w → F) (i : L.W) : Md L ζ :=
  AEval.of B _ _ (AdjoinRoot.mk _ (C (ρ i.1 * L.θ i.2)))

lemma form_md (ζ : F) (ρ : Fin L.w → F) (y : (Fin L.ν → Bool) → F) : ∃ Φ : Md L ζ →+ F,
    (∀ (f : B[X]) m, Φ (aeval L.σ.sg f • m) = aeval ζ f * Φ m) ∧
    (∀ i u, Φ ((L.σ.b u : B[X]) • psi' L ζ ρ i) = (C (ρ i.1 * L.θ i.2 * y u)).eval ζ) ∧
    ∀ v', Φ (AEval.of B _ _ (AdjoinRoot.mk _ (L.vpoly v'))) = ∑ u, y u * v' u := by
  obtain ⟨l, hl⟩ := form L y
  refine ⟨(l ∘ₗ AdjoinRoot.modByMonicHom (M_monic L ζ)).toAddMonoidHom.comp
    (AEval.of B _ _).symm.toLinearMap.toAddMonoidHom, fun f m => ?_, fun i u => ?_, fun v' => ?_⟩
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, md_smul, map_smul,
      smul_eq_mul]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, AEval.of_symm_smul,
      psi', LinearEquiv.symm_apply_apply, smul_eq_mul, LinearMap.comp_apply, root_ev]
    rw [← map_mul, mul_comm, mod_small L ζ (b_small L _ u), C_mul', map_smul, hl, eval_C, smul_eq_mul]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.comp_apply]
    rw [Last.vpoly, mod_small L ζ (deg_sum_lt _ fun u _ => b_small L _ u)]
    simp only [map_sum, C_mul', map_smul, hl, smul_eq_mul, mul_comm]

lemma psi_root {ζ : F} {ρ : Fin L.w → F} {y v' : (Fin L.ν → Bool) → F} {h : F[X]} {φ : ProjQuotientTest.Vec B L.W}
    (hD : φ.1.Monic) (t : ∑ u, y u * v' u = h.eval ζ)
    (e : ProjQuotientTest.defect (psi' L ζ ρ) (AEval.of B _ _ (AdjoinRoot.mk _ (L.vpoly v'))) φ = 0) :
    (ProjQuotientTest.Psi L.σ hD h fun j => C (ρ j.1.1 * L.θ j.1.2 * y j.2)).eval ζ = 0 := by
  obtain ⟨Φ, p1, p2, p3⟩ := form_md L ζ ρ y
  obtain ⟨D', hD'⟩ := (ProjQuotientTest.Delta_spec L.σ hD).2.2
  have a : ∀ i, (L.σ.asm fun u => ProjQuotientTest.Ptil L.σ hD (i, u)) = D' * φ.2 i := fun i => by
    refine (L.σ.asm_cmp (aeval L.σ.sg (ProjQuotientTest.Delta L.σ hD) * φ.2 i /ₘ φ.1)).trans ?_
    rw [hD', mul_assoc, mul_divByMonic_cancel_left _ hD]
  have b := ProjQuotientTest.fold_mod (y := fun j => C (ρ j.1.1 * L.θ j.1.2 * y j.2)) Φ p1 p2 (ProjQuotientTest.Ptil L.σ hD)
  have c : ∑ i, φ.2 i • psi' L ζ ρ i = φ.1 • _ := sub_eq_zero.1 e
  simp only [a, mul_smul, ← smul_sum, c] at b
  rw [← mul_smul, mul_comm, ← hD', p1, p3, t] at b
  rw [ProjQuotientTest.Psi, eval_sub, eval_mul, eval_map_algebraMap, mul_comm]
  exact sub_eq_zero.2 b

noncomputable def Gam (s : L.short.Coins) (ζ : F) (γ : (Fin L.p → F) × (Fin L.μ → F)) :
    (L.short.Mod s × Md L ζ) × ((∅ : Finset L.W) → B) →ₗ[B] Fin 1 → B where
  toFun a _ := Algebra.trace B F (∑ i, γ.1 i * (AEval.of B (Fin L.p → F) _).symm a.1.1 i +
    ProjQuotientTest.top (M_monic L ζ) (AdjoinRoot.mk _ (poly γ.2) * (AEval.of B _ _).symm a.1.2))
  map_add' a b := funext fun _ => by
    simp only [ProjQuotientTest.top, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add, sum_add_distrib, coeff_add]
    ring
  map_smul' c a := funext fun _ => by
    simp only [ProjQuotientTest.top, Prod.smul_fst, Prod.smul_snd, LinearEquiv.map_smul, Pi.smul_apply, mul_smul_comm,
      LinearMap.map_smul_of_tower, coeff_smul, ← smul_sum, ← smul_add, RingHom.id_apply]

lemma Gam_bij (s : L.short.Coins) (ζ : F) : Function.Bijective (Gam L s ζ) := by
  have : Module.Finite B F := Module.Finite.of_finite
  have ht : Algebra.trace B F ≠ 0 := Algebra.trace_ne_zero B F
  refine Function.Injective.bijective_of_nat_card_le (fun γ γ' e => Prod.ext (funext fun j => by_contra fun h =>
    ht (LinearMap.ext fun a => ?_)) ?_) ?_
  · have := congrFun (LinearMap.congr_fun e ((AEval.of B _ _ (Pi.single j (a / (γ.1 j - γ'.1 j))), 0), 0)) 0
    simp only [Gam, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, Pi.single_apply, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, if_true, map_zero, ProjQuotientTest.top, coeff_zero, add_zero] at this
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, mul_div_cancel₀ _ (sub_ne_zero.2 h)] at this
    exact this
  · obtain ⟨f1, f2⟩ := ProjQuotientTest.functionals (M_monic L ζ) ht
    obtain ⟨l, hl⟩ := f1 (AdjoinRoot.mk _ (poly γ.2))
    have := (f2 l).unique hl (y₂ := AdjoinRoot.mk _ (poly γ'.2)) fun v => (hl v).trans (by
      simpa [Gam] using congrFun (LinearMap.congr_fun e ((0, AEval.of B _ _ v), 0)) 0)
    have := congrArg (AdjoinRoot.modByMonicHom (M_monic L ζ)) this
    rw [poly, poly, mod_small L ζ (degree_sum_fin_lt _), mod_small L ζ (degree_sum_fin_lt _)] at this
    funext j
    simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using congrArg (coeff · j) this
  · have : Module.Finite B ((L.short.Mod s × Md L ζ) × ((∅ : Finset L.W) → B)) := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := B), Module.finrank_linearMap, finrank_fin_fun, mul_one,
      ← Module.natCard_eq_pow_finrank, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_unique (α := (∅ : Finset L.W) → B), mul_one]
    refine Nat.mul_le_mul (Nat.card_congr (AEval.of B _ _).symm.toEquiv).le ?_
    rw [Nat.card_congr (AEval.of B _ _).symm.toEquiv,
      Nat.card_congr (AdjoinRoot.powerBasis' (M_monic L ζ)).basis.equivFun.toEquiv]
    simp [natDegree_eq_of_degree_eq_some (M_deg L ζ)]
end BlockRowFolds.BlockRowProofs
