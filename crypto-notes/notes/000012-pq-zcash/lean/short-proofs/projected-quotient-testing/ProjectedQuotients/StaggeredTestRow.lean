import ProjectedQuotients.StaggeredTestDefinitions
import ProjectedQuotients.ClosedFormBound
import PolyMultipliers.PointBound
import Support.Planes
/-! The first row of the staggered test. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator rep rep_spec rep_unique Pr_mono Pr_false)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n : ℕ} {x : ι → B} {U : ι → W → B} {ξ v γ₀ : K} {ψ : W → K} {g₁ : B[X]} {S T : Finset ι}

noncomputable def repL (hξ : IsGenerator B ξ) : K →ₗ[B] B[X] where
  toFun := rep B ξ
  map_add' a b := by
    rw [← rep_unique hξ (PolyMultLevels.deg_add_lt (rep_spec hξ a).1 (rep_spec hξ b).1), map_add, (rep_spec hξ a).2,
      (rep_spec hξ b).2]
  map_smul' c a := by
    rw [RingHom.id_apply, ← rep_unique hξ ((degree_smul_le c _).trans_lt (rep_spec hξ a).1), map_smul,
      (rep_spec hξ a).2]
lemma rep_eq (hξ : IsGenerator B ξ) : rep B ξ = repL hξ := rfl

lemma min_deg (hξ : IsGenerator B ξ) : (minpoly B ξ).natDegree = finrank B K :=
  (Field.primitive_element_iff_minpoly_natDegree_eq B ξ).1 hξ
lemma sub_ne (hξ : IsGenerator B ξ) (he : 2 ≤ finrank B K) (a : B) : algebraMap B K a - ξ ≠ 0 := fun h => by
  have := gen_root hξ (X_sub_C_ne_zero a) (by simp [sub_eq_zero.1 h])
  rw [natDegree_X_sub_C] at this; omega

lemma mem_Lam {z : W → B[X]} {z₀ : B[X]} {φ : Vec B W} : φ ∈ Lam z z₀ ↔ ∑ i, φ.2 i * z i = φ.1 * z₀ :=
  sub_eq_zero
lemma Lam_sat {z : W → B[X]} {z₀ : B[X]} {P : Submodule B[X] (Vec B W)} (h : P ≤ Lam z z₀) :
    SampledLists.satX P ≤ Lam z z₀ := fun c ⟨f, f0, hf⟩ => by
  have := h hf
  rw [Lam, LinearMap.mem_ker, map_smul] at this
  exact (smul_eq_zero.1 this).resolve_left f0

lemma aeval_Lam (hξ : IsGenerator B ξ) (φ : Vec B W) :
    aeval ξ (∑ i, φ.2 i * rep B ξ (γ₀ * ψ i) - φ.1 * (g₁ * minpoly B ξ + rep B ξ (γ₀ * v))) =
      γ₀ * (∑ i, aeval ξ (φ.2 i) * ψ i - aeval ξ φ.1 * v) := by
  simp only [map_sub, map_sum, map_mul, map_add, (rep_spec hξ _).2, minpoly.aeval, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

/-- `∂Λ = 0` -/
lemma Lam1_kill (hξ : IsGenerator B ξ) (h0 : γ₀ ≠ 0) {φ : Vec B W} (h : φ ∈ Lam1 B ξ ψ v γ₀ g₁) :
    defect (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) φ = 0 := by
  have := aeval_Lam (γ₀ := γ₀) (ψ := ψ) (v := v) (g₁ := g₁) hξ φ
  rw [sub_eq_zero.2 (mem_Lam.1 h), map_zero] at this
  rw [defect_alg, (mul_eq_zero.1 this.symm).resolve_left h0, map_zero]

variable (hξ : IsGenerator B ξ) (he : 2 ≤ finrank B K)
include hξ he
lemma agrees1_iff {p : ι} : Agrees1 x U ξ ψ v γ₀ g₁ p ↔
    ∑ i, U p i * (rep B ξ (γ₀ * ψ i)).eval (x p) = (g₁ * minpoly B ξ + rep B ξ (γ₀ * v)).eval (x p) := by
  set q := γ₀ * ((∑ i, U p i • ψ i - v) / (algebraMap B K (x p) - ξ))
  have hM := minpoly.monic (IsIntegral.of_finite B ξ)
  obtain ⟨f1, f2⟩ := rep_spec hξ q
  have h1 : ((C (x p) - X) * rep B ξ q + C ((rep B ξ q).coeff (finrank B K - 1)) * minpoly B ξ : B[X]).degree <
      (finrank B K : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero] at f1 ⊢
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul, f1 _ hm]
    rcases hm.eq_or_lt with e | e
    · rw [← e, show (minpoly B ξ).coeff (finrank B K) = 1 from min_deg hξ ▸ hM.coeff_natDegree, e]; simp
    · rw [f1 m (by omega), coeff_eq_zero_of_natDegree_lt (p := minpoly B ξ) (by rw [min_deg hξ]; omega)]; simp
  have h2 := rep_unique hξ h1
  have h3 : (algebraMap B K (x p) - ξ) * q = ∑ i, U p i • (γ₀ * ψ i) - γ₀ * v := by
    rw [mul_left_comm, mul_div_cancel₀ _ (sub_ne hξ he _)]
    simp [mul_sub, mul_sum]
  simp only [map_add, map_mul, map_sub, aeval_C, aeval_X, f2, minpoly.aeval, mul_zero, add_zero] at h2
  rw [h3, rep_eq hξ, map_sub, map_sum] at h2
  have h4 := congrArg (eval (x p)) h2
  simp only [map_smul, eval_sub, eval_finsetSum, eval_smul, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X,
    sub_self, zero_mul, zero_add, ← rep_eq hξ] at h4
  have h5 : (minpoly B ξ).eval (x p) ≠ 0 := fun e => by
    have := degree_eq_one_of_irreducible_of_root (minpoly.irreducible (IsIntegral.of_finite B ξ)) e
    have := natDegree_eq_of_degree_eq_some (n := 1) this
    rw [min_deg hξ] at this; omega
  rw [Agrees1, eval_add, eval_mul, ← sub_eq_iff_eq_add, h4, mul_left_inj' h5, eq_comm]

/-- the first row of the staggered test, first part -/
theorem NS_Lam (hS : Tr x S) (hd : d ≤ #S) (hg : g₁ ∈ degreeLT B d) (h : ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p)
    {φ : Vec B W} (hφ : φ ∈ NS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S) :
    φ ∈ Lam1 B ξ ψ v γ₀ g₁ := by
  obtain ⟨h1, h2, -⟩ := mem_NS.1 hφ
  have a := aeval_Lam (γ₀ := γ₀) (ψ := ψ) (v := v) (g₁ := g₁) hξ φ
  rw [defect_alg, LinearEquiv.map_eq_zero_iff] at h2
  rw [h2, mul_zero] at a
  set F := ∑ i, φ.2 i * rep B ξ (γ₀ * ψ i) - φ.1 * (g₁ * minpoly B ξ + rep B ξ (γ₀ * v)) with hF
  have dF : F.degree < (#S + finrank B K : ℕ) := by
    refine PolyMultLevels.deg_sub_lt (PolyMultLevels.deg_sum_lt _ fun i _ => PolyMultLevels.deg_mul_lt (PolyMultLevels.natDegree_le_pred (h1.2.1 i))
      (rep_spec hξ _).1 (by omega)) (PolyMultLevels.deg_mul_lt (n := d + finrank B K) (PolyMultLevels.natDegree_le_pred h1.1)
        (PolyMultLevels.deg_add_lt ?_ (PolyMultLevels.deg_lt_mono (rep_spec hξ _).1 (by omega))) (by omega))
    rw [mul_comm]; exact PolyMultLevels.deg_mul_lt (min_deg hξ).le (mem_degreeLT.1 hg) le_rfl
  obtain ⟨F₁, e⟩ : Z x S ∣ F := PinProtocolCounts.Z_dvd hS fun p hp => by
    rw [hF, eval_sub, eval_mul, ← (agrees1_iff hξ he).1 (h p hp), eval_finsetSum, mul_sum, sub_eq_zero]
    exact sum_congr rfl fun i _ => by rw [eval_mul, ← h1.2.2 p hp i, mul_assoc]
  show F = 0
  by_contra h0
  have F0 : F₁ ≠ 0 := by rintro rfl; simp [e] at h0
  have z : aeval ξ (Z x S) ≠ 0 := by
    rw [Z, map_prod]
    exact prod_ne_zero_iff.2 fun p _ e => sub_ne hξ he (x p) (by rw [← neg_sub, neg_eq_zero]; simpa using e)
  rw [e, map_mul] at a
  have := gen_root hξ F0 ((mul_eq_zero.1 a).resolve_left z)
  have := ((PolyMultLevels.deg_lt_iff _ _).1 dF).resolve_left h0
  rw [e, Z_eq, natDegree_mul PinProtocolCounts.Z_monic.ne_zero F0, PinProtocolCounts.Z_deg] at this
  omega

/-- the first row of the staggered test, second part -/
theorem Lam_agrees {φ : Vec B W} (hφ : IsFrac φ) (h : φ ∈ Lam1 B ξ ψ v γ₀ g₁) {p : ι} (hp : Fits x U φ p) :
    Agrees1 x U ξ ψ v γ₀ g₁ p := by
  have hD : φ.1.eval (x p) ≠ 0 := (isFrac_iff.1 hφ).ne (v := U) (PinProtocolCounts.mem_Ag.2 hp)
  refine (agrees1_iff hξ he).2 (mul_left_cancel₀ hD ?_)
  rw [← eval_mul, ← mem_Lam.1 h, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [eval_mul, ← hp i, mul_assoc]

omit he in
/-- `γ₀ ↦ top(γ₀ ·)` -/
noncomputable def gam1 (W : Type) : K →ₗ[B] (AEval B K ξ × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B) :=
  LinearMap.mk₂ B (fun γ₀ y _ => (repL hξ (γ₀ * (AEval.of B K ξ).symm y.1)).coeff (finrank B K - 1))
    (fun _ _ _ => by funext; simp [add_mul]) (fun _ _ _ => by funext; simp)
    (fun _ _ _ => by funext; simp [mul_add]) (fun _ _ _ => by funext; simp)

lemma gam1_bij : Function.Bijective (gam1 hξ W) := by
  have : Function.Injective (gam1 hξ W) := (injective_iff_map_eq_zero _).2 fun γ h => by_contra fun h0 => by
    have := congrFun (LinearMap.congr_fun h (AEval.of B K ξ (γ⁻¹ * aeval ξ (X ^ (finrank B K - 1) : B[X])), 0)) 0
    rw [gam1, LinearMap.mk₂_apply, LinearEquiv.symm_apply_apply, mul_inv_cancel_left₀ h0, ← rep_eq,
      rep_unique hξ (by rw [degree_X_pow]; exact_mod_cast by omega)] at this
    simp at this
  refine ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 this⟩
  rw [finrank_linearMap, finrank_prod, ← (AEval.of B K ξ).finrank_eq]; simp

lemma Pr_gam1 (E : (AEval B K ξ × ((∅ : Finset W) → B) →ₗ[B] Fin 1 → B) → Prop) :
    Pr (fun γ₀ => E (gam1 hξ W γ₀)) = Pr E := PolyMultLevels.Pr_equiv (Equiv.ofBijective _ (gam1_bij hξ he)) E

lemma kills1_iff (hS : Tr x S) (hd : d ≤ #S) : (∃ g₁ ∈ degreeLT B d, ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p) ↔
    ∀ a ∈ IS d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S, gam1 hξ W γ₀ a = 0 := by
  have hg := (gap_field hξ).mono he
  have e : ∀ (g : Fin 1 → degreeLT B d) p, Agrees d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v)
      (gam1 hξ W γ₀) g p ↔ Agrees1 x U ξ ψ v γ₀ (g 0) p := fun g p => by
    rw [Agrees, Fin.forall_fin_one, word, quo_alg hg, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    rfl
  rw [← agrees_iff hg hS hd]
  exact ⟨fun ⟨g, a, b⟩ => ⟨fun _ => ⟨g, a⟩, fun p hp => (e _ p).2 (b p hp)⟩,
    fun ⟨g, b⟩ => ⟨g 0, (g 0).2, fun p hp => (e _ p).1 (b p hp)⟩⟩

lemma Pr_pass1 (hS : Tr x S) (hd : d ≤ #S) {ν : ℕ}
    (h : ν ≤ cost d x U ∅ (fun i => AEval.of B K ξ (ψ i)) (AEval.of B K ξ v) S) :
    Pr (fun γ₀ => ∃ g₁ ∈ degreeLT B d, ∀ p ∈ S, Agrees1 x U ξ ψ v γ₀ g₁ p) ≤ 1 / (Fintype.card B : ℝ) ^ ν := by
  rw [PolyMultLevels.Pr_congr fun _ => kills1_iff hξ he hS hd, Pr_gam1 hξ he fun γ => ∀ a ∈ _, γ a = 0]
  simpa using Pr_kills_le (s := 1) h

omit he in
/-- `J(T)` is a subspace -/
noncomputable def JS (d : ℕ) (x : ι → B) (U : ι → W → B) (ψ : W → K) (v : K) (Pl : Submodule B[X] (Vec B W))
    (T : Finset ι) : Submodule B K where
  carrier := {γ₀ | JJ d x U ξ ψ v Pl T γ₀}
  zero_mem' := ⟨0, zero_mem _, fun φ _ => mem_Lam.2 (by simp [rep_eq hξ]), fun p _ => by simp [Agrees1, rep_eq hξ]⟩
  add_mem' := fun ⟨g, a, b, c⟩ ⟨g', a', b', c'⟩ => ⟨g + g', add_mem a a', fun φ h => mem_Lam.2 (by
    have h1 := mem_Lam.1 (b h)
    have h2 := mem_Lam.1 (b' h)
    simp only [rep_eq hξ, add_mul, map_add, mul_add, sum_add_distrib] at h1 h2 ⊢
    linear_combination h1 + h2), fun p hp => by
    have h1 := c p hp
    have h2 := c' p hp
    simp only [Agrees1, rep_eq hξ, add_mul, map_add, eval_add, coeff_add] at h1 h2 ⊢
    rw [h1, h2]⟩
  smul_mem' := fun t _ ⟨g, a, b, c⟩ => ⟨t • g, Submodule.smul_mem _ _ a, fun φ h => mem_Lam.2 (by
    have h1 := mem_Lam.1 (b h)
    simp only [rep_eq hξ, smul_mul_assoc, map_smul, mul_smul_comm, ← smul_sum, ← smul_add] at h1 ⊢
    rw [h1]), fun p hp => by
    have h1 := c p hp
    simp only [Agrees1, rep_eq hξ, smul_mul_assoc, map_smul, eval_smul, coeff_smul] at h1 ⊢
    rw [h1]⟩

omit hξ he
lemma g1_unique {Pl : Submodule B[X] (Vec B W)} (h0 : ∃ a ∈ Pl, a.1 ≠ 0) {g g' : B[X]}
    (h : Pl ≤ Lam1 B ξ ψ v γ₀ g) (h' : Pl ≤ Lam1 B ξ ψ v γ₀ g') : g = g' := by
  obtain ⟨a, ha, a0⟩ := h0
  exact mul_right_cancel₀ (minpoly.ne_zero (IsIntegral.of_finite B ξ)) (add_right_cancel
    (mul_left_cancel₀ a0 ((mem_Lam.1 (h ha)).symm.trans (mem_Lam.1 (h' ha)))))

lemma Pr_sub_iff (V : Submodule B K) (ν : ℕ) :
    Pr (· ∈ V) ≤ 1 / (Fintype.card B : ℝ) ^ ν ↔ finrank B V + ν ≤ finrank B K := by
  have hQ := Q_gt (B := B)
  have := V.finrank_le
  rw [Pr_cast, SampledLists.Pr_subm]
  push_cast
  rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ hQ]
  omega

lemma greedy_sub (J : Finset ι → Submodule B K) (anti : ∀ S T, S ⊆ T → J T ≤ J S)
    (h : ∀ T', (∀ p ∈ T, J T' ≤ J (insert p T')) → J T' ≤ J T) :
    ∀ ν, finrank B (J T) + ν ≤ finrank B K → ∃ T' ⊆ T, #T' ≤ ν ∧ finrank B (J T') + ν ≤ finrank B K
  | 0, _ => ⟨∅, empty_subset _, le_rfl, (J ∅).finrank_le⟩
  | ν + 1, hν => by
    obtain ⟨T', a, b, c⟩ := greedy_sub J anti h ν (by omega)
    by_cases e : ∀ p ∈ T, J T' ≤ J (insert p T')
    · exact ⟨T', a, by omega, by have := Submodule.finrank_mono (h T' e); omega⟩
    · push Not at e
      obtain ⟨p, hp, e⟩ := e
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti _ _ (subset_insert p T')) e)
      exact ⟨insert p T', insert_subset hp a, (card_insert_le _ _).trans (by omega), by omega⟩

/-- the first row of the staggered test, the union -/
theorem unionStaggered (hξ : IsGenerator B ξ) (hn : Fintype.card ι ≤ n) {Pl : Submodule B[X] (Vec B W)}
    (h0 : ∃ a ∈ Pl, a.1 ≠ 0) (ν : ℕ) :
    Pr (fun γ₀ => ∃ T, ν ≤ #T ∧ Pr (JJ d x U ξ ψ v Pl T) ≤ 1 / (Fintype.card B : ℝ) ^ ν ∧
      JJ d x U ξ ψ v Pl T γ₀) ≤ ws (Fintype.card B) n 1 (0, ν) := by
  have anti : ∀ S T, S ⊆ T → JS hξ d x U ψ v Pl T ≤ JS hξ d x U ψ v Pl S :=
    fun S T h _ ⟨g, a, b, c⟩ => ⟨g, a, b, fun p hp => c p (h hp)⟩
  refine (union_le' {T ∈ powersetCard ν univ | Pr (JJ d x U ξ ψ v Pl T) ≤ 1 / (Fintype.card B : ℝ) ^ ν}
    (JJ d x U ξ ψ v Pl) (N := n.choose ν) (by positivity) ?_ (fun T h => (mem_filter.1 h).2) ?_).trans
    (le_of_eq (by simp [ws, div_eq_mul_inv]))
  · exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_choose _ hn))
  · rintro γ₀ ⟨T, t1, t2, t3⟩
    obtain ⟨T', a, b, c⟩ := greedy_sub (T := T) _ anti (fun T' h γ ⟨g, a, b, c⟩ => ⟨g, a, b, fun p hp => by
      obtain ⟨g', -, b', c'⟩ := h p hp ⟨g, a, b, c⟩
      exact g1_unique h0 b' b ▸ c' p (mem_insert_self _ _)⟩) ν ((Pr_sub_iff (JS hξ d x U ψ v Pl T) ν).1 t2)
    obtain ⟨T'', s1, s2, s3⟩ := exists_subsuperset_card_eq a b t1
    exact ⟨T'', mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, s3⟩, (Pr_mono (anti _ _ s1)).trans
      ((Pr_sub_iff (JS hξ d x U ψ v Pl T') ν).2 c)⟩, anti _ _ s2 t3⟩
end ProjQuotientTest
