import RowLevels.TopLevelClaim
import RowLevels.NormMissesFit
import ProjectedQuotients.ClosedFormBound
import ProjectedQuotients.ShortSampleGap
import PolyMultipliers.Projection
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma ne_gen (L : Last B F) (h2 : 2 ≤ L.c) {ξ : F} (h : ξ ∈ L.Z) (b : B) : algebraMap B F b - ξ ≠ 0 := fun e =>
  have : Module.Finite B F := Module.Finite.of_finite
  gen_ne (L.hZ ξ h) (X_sub_C_ne_zero b) (by rw [rank_c L]; simp; omega) (by simp [sub_eq_zero.1 e])

lemma pass_iff (L : Last B F) (h2 : 2 ≤ L.c) {ι : Type} [Fintype ι] (x : ι → B) (U : B → Fin L.w → F)
    (s : L.short.Coins) (v ρ) (ζ : L.Z) (v' γ) (g : Fin 1 → degreeLT B L.d) (p : ι) :
    ProjQuotientTest.Agrees L.d x (fun p => L.rows U (x p)) ∅ (fun i => (L.short.psi s i, psi' L ζ ρ i))
      (AEval.of B _ _ v, AEval.of B _ _ (AdjoinRoot.mk _ (L.vpoly v'))) (Gam L s ζ γ) g p ↔
    L.Pass U s v ρ ζ v' γ (g 0) (x p) := by
  have g1 := (L.short.gap s).mono (rank_c L ▸ h2)
  have g2 := (md_gap L (L.hZ _ ζ.2)).mono h2
  have hM : (L.M ζ).eval (algebraMap B F (x p)) ≠ 0 := by
    rw [Last.M, eval_sub, eval_C, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    exact ne_gen L h2 ζ.2 _
  have sm : ∀ c : Fin L.w → F, ∑ i : L.W, L.rows U (x p) i • (L.θ i.2 * c i.1) = ∑ r, c r * U (x p) r := fun c => by
    simp only [Fintype.sum_prod_type, Last.rows, ← smul_mul_assoc, ← sum_mul, L.θ.sum_repr]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [ProjQuotientTest.Agrees, Fin.forall_fin_one, Last.Pass]
  refine Eq.congr_right (congrArg (Algebra.trace B F) ?_)
  simp only [ProjQuotientTest.word, ProjQuotientTest.quo_pair g1 g2]
  refine congrArg₂ _ (sum_congr rfl fun i _ => congrArg _ ?_) ?_
  · have u : IsUnit (algebraMap B (Fin L.p → F) (x p) - fun l => (s l).1.1) :=
      Pi.isUnit_iff.2 fun l => (ne_gen L h2 (s l).1.2 _).isUnit
    have := ProjQuotientTest.quo_alg g1 (fun i l => L.short.lam i * (s l).2 ^ L.short.a i) v (x p) (L.rows U (x p))
    rw [show ProjQuotientTest.quo (L.short.psi s) _ _ _ = _ from this, LinearEquiv.symm_apply_apply,
      eq_div_iff (ne_gen L h2 (s i).1.2 _), ← sm]
    have k := congrFun (Ring.inverse_mul_cancel _ u) i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Pi.one_apply, Finset.sum_apply, Pi.smul_apply] at k ⊢
    rw [mul_assoc, k, mul_one]; rfl
  · refine (ProjQuotientTest.residue (M_monic L ζ) hM (fun i : L.W => AdjoinRoot.mk _ (C (ρ i.1 * L.θ i.2))) _ _ _).trans ?_
    rw [← map_mul, AdjoinRoot.modByMonicHom_mk, ← sm, mul_sum]
    refine congrArg (fun a => (a - _) / _) (sum_congr rfl fun i _ => ?_)
    rw [← map_mul, mul_comm (poly _), mod_small L _ (deg_mul_lt (d := 0) (P := poly γ.2) (natDegree_C _).le
      (degree_sum_fin_lt _) le_rfl),
      eval_mul, eval_C, Algebra.smul_def]
    ring

lemma cross (L : Last B F) {U : B → Fin L.w → F} {m : ℕ} {T : Finset B} (hT : L.d + 1 + 2 * m ≤ #T)
    {a b : ProjQuotientTest.Vec B L.W} (ha : L.Solves U m T a) (hb : L.Solves U m T b) (i) : a.1 * b.2 i = b.1 * a.2 i := by
  obtain ⟨a1, a2⟩ := PinProtocolCounts.nrm_le.1 ha.2.1
  obtain ⟨b1, b2⟩ := PinProtocolCounts.nrm_le.1 hb.2.1
  refine sub_eq_zero.1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T (fun x hx => ?_)
    ((natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)))
  · have := ha.2.2 x hx i
    have := hb.2.2 x hx i
    simp only [id] at *
    rw [eval_sub, eval_mul, eval_mul]; grind
  · exact natDegree_mul_le.trans_lt ((add_le_add a1 (b2 i)).trans_lt (by omega))
  · exact natDegree_mul_le.trans_lt ((add_le_add b1 (a2 i)).trans_lt (by omega))

theorem last_level_test (L : Last B F) (Dom : Finset B) (U : B → Fin L.w → F) {ℓ As r r₀ m : ℕ} {ε₁ εγ : ℝ}
    (hn : #Dom ≤ ℓ) (h2 : 2 ≤ L.c) (hm : r₀ ≤ m) (hA : L.d + 1 + r ≤ As) (hA' : L.d + 1 + 2 * m ≤ As)
    (h : L.Names Dom U As r r₀ ε₁ εγ) :
    ∃ bad : L.short.Coins → Prop, Pr bad ≤ ε₁ ∧ ∀ s, ¬ bad s → ∀ v, ∃ φs : Option (ProjQuotientTest.Vec B L.W),
      (∀ φ ∈ φs, ProjQuotientTest.IsFrac φ) ∧ ∀ (ρ : Fin L.w → F) (y : (Fin L.ν → Bool) → F) (h : F[X]), h.degree < L.H →
      ∃ bad : L.Z → Prop, Pr bad ≤ (L.H - 1 + r₀ : ℕ) / #L.Z ∧ ∀ ζ, ¬ bad ζ → ∀ v',
      ∃ bad : (Fin L.p → F) × (Fin L.μ → F) → Prop, Pr bad ≤ εγ + ProjQuotientTest.wt (Fintype.card B) ℓ 1 0 (m + 1) ∧
      ∀ γ, ¬ bad γ → ∑ u, y u * v' u = h.eval ζ.1 → ∀ g : B[X], g.degree < L.d →
      ∀ S ⊆ Dom, As ≤ #S → (∀ x ∈ S, L.Pass U s v ρ ζ v' γ g x) →
      ∃ φ ∈ φs, ProjQuotientTest.nrm L.d φ ≤ r₀ ∧ h = ∑ u, y u • ∑ r, ρ r • L.pp φ r u ∧ (∃ χ, L.Solves U m S χ) ∧
        ∀ T ⊆ S, L.d + 1 + 2 * m ≤ #T → ∀ χ, L.Solves U m T χ → ∀ i, χ.1 * φ.2 i = φ.1 * χ.2 i := by
  have : Module.Finite B F := Module.Finite.of_finite
  have k := ProjQuotientTest.fit_m (n := ℓ) hm h (by simpa using hn) hA h2 fun s => (L.short.gap s).mono (rank_c L ▸ h2)
  refine ⟨_, k, fun s hs v => ?_⟩
  obtain ⟨φs, h1, h3⟩ := not_not.1 hs (AEval.of B _ _ v)
  refine ⟨φs, fun φ hφ => (h1 φ hφ).1, fun ρ y h hh => ⟨fun ζ => ∃ φ, ∃ hφ : φ ∈ φs, ProjQuotientTest.nrm L.d φ ≤ r₀ ∧
    ProjQuotientTest.Psi L.σ (h1 φ hφ).1.1 h (fun j => C (ρ j.1.1 * L.θ j.1.2 * y j.2)) ≠ 0 ∧
    (ProjQuotientTest.Psi L.σ (h1 φ hφ).1.1 h fun j => C (ρ j.1.1 * L.θ j.1.2 * y j.2)).eval ζ.1 = 0, ?_, fun ζ hζ v' => ?_⟩⟩
  · by_cases e : ∃ φ, ∃ hφ : φ ∈ φs, ProjQuotientTest.nrm L.d φ ≤ r₀ ∧
      ProjQuotientTest.Psi L.σ (h1 φ hφ).1.1 h (fun j => C (ρ j.1.1 * L.θ j.1.2 * y j.2)) ≠ 0
    swap
    · rw [Pr_false fun _ ⟨φ, a, b, c, _⟩ => e ⟨φ, a, b, c⟩]; positivity
    obtain ⟨φ, rfl, b, c⟩ := e
    have : L.d / L.μ < L.H := Nat.div_lt_of_lt_mul (by have := L.hk; omega)
    refine (Pr_mono ?_).trans (ProjQuotientTest.fold_error c ((ProjQuotientTest.Psi_deg _ _ b (natDegree_le_pred hh) (e := 0)
      fun j => (natDegree_C _).le).trans (by rw [finrank_self]; omega)))
    rintro ζ ⟨_, ⟨⟩, -, -, e⟩; exact e
  have h4 := h3 (Md L ζ) (md_gap L (L.hZ _ ζ.2)) (psi' L ζ ρ) (AEval.of B _ _ (AdjoinRoot.mk _ (L.vpoly v')))
  rw [← Pr_equiv (Equiv.ofBijective _ (Gam_bij L s ζ))] at h4
  refine ⟨_, h4, fun γ hγ t g hg S hS hc hp => ?_⟩
  have fd : ∀ T ⊆ S, #T = As → ∃ φ ∈ φs, ProjQuotientTest.nrm L.d φ ≤ r₀ ∧
      ProjQuotientTest.nrm L.d φ + #{x ∈ T | ¬ ProjQuotientTest.Fits id (L.rows U) φ x} ≤ m ∧ ProjQuotientTest.defect (psi' L ζ ρ)
        (AEval.of B _ _ (AdjoinRoot.mk _ (L.vpoly v'))) φ = 0 := fun T t1 t2 => by
    obtain ⟨φ, a, ⟨b, c⟩, e, -⟩ := not_not.1 hγ (fun _ => ⟨g, mem_degreeLT.2 hg⟩) (T.subtype (· ∈ Dom))
      Subtype.val_injective.injOn (by rw [card_subtype, filter_true_of_mem fun x hx => hS (t1 hx), t2])
      fun p hp' => (pass_iff L h2 Subtype.val U s v ρ ζ v' γ _ p).2 (hp _ (t1 (mem_subtype.1 hp')))
    refine ⟨φ, a, b, le_trans (Nat.add_le_add_left (le_trans (card_le_card fun x hx => ?_)
      (card_image_le (f := Subtype.val))) _) c, e⟩
    obtain ⟨x1, x2⟩ := mem_filter.1 hx
    exact mem_image.2 ⟨⟨x, hS (t1 x1)⟩, mem_filter.2 ⟨mem_subtype.2 x1, x2⟩, rfl⟩
  obtain ⟨T₀, t1, t2⟩ := exists_subset_card_eq hc
  obtain ⟨φ, hφ, n1, -, e⟩ := fd T₀ t1 t2
  have hD := (h1 φ hφ).1.1
  set E := {x ∈ S | ¬ ProjQuotientTest.Fits id (L.rows U) φ x}
  have few : ProjQuotientTest.nrm L.d φ + #E ≤ m := by
    by_contra hn
    obtain ⟨E', e1, e2⟩ := exists_subset_card_eq (s := E) (n := m + 1 - ProjQuotientTest.nrm L.d φ) (by omega)
    obtain ⟨T, u1, u2, u3⟩ := exists_subsuperset_card_eq (e1.trans (filter_subset _ _)) (by omega) hc
    obtain ⟨φ', a, -, b, -⟩ := fd T u2 u3
    obtain rfl : φ = φ' := Option.mem_unique hφ a
    have := card_le_card (s := E') (t := {x ∈ T | ¬ ProjQuotientTest.Fits id (L.rows U) φ x}) fun x hx =>
      mem_filter.2 ⟨u1 hx, (mem_filter.1 (e1 hx)).2⟩
    omega
  have z0 := (PinProtocolCounts.Z_monic (x := id) (S := E)).ne_zero
  have sol : L.Solves U m S (PinProtocolCounts.Z id E • φ) := by
    obtain ⟨a1, a2⟩ := (PinProtocolCounts.nrm_le (κ := L.d) (π := φ)).1 le_rfl
    rw [← ProjQuotientTest.nrm_eq] at a1 a2
    have zd := PinProtocolCounts.Z_deg (x := id) (S := E)
    refine ⟨mul_ne_zero z0 hD.ne_zero, PinProtocolCounts.nrm_le.2 ⟨natDegree_mul_le.trans (by omega),
      fun i => natDegree_mul_le.trans (by have := a2 i; omega)⟩, fun x hx i => ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, eval_mul, mul_assoc]
    by_cases f : ProjQuotientTest.Fits id (L.rows U) φ x
    · rw [f i]
    · rw [PinProtocolCounts.Z_root (mem_filter.2 ⟨hx, f⟩), zero_mul, zero_mul]
  refine ⟨φ, hφ, n1, ?_, ⟨_, sol⟩, fun T u1 u2 χ hχ i => mul_left_cancel₀ z0 ?_⟩
  · rw [ProjQuotientTest.read_part hD hh (by_contra fun hn => hζ ⟨φ, hφ, n1, hn, psi_root L hD t e⟩)]
    simp only [PolyMultLevels.fold, Last.pp, ProjQuotientTest.readPart, dif_pos hD, Option.getD_some, C_mul', smul_sum, smul_smul]
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  · have := cross L u2 hχ ⟨sol.1, sol.2.1, fun x hx => sol.2.2 x (u1 hx)⟩ i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
end BlockRowFolds.BlockRowProofs
