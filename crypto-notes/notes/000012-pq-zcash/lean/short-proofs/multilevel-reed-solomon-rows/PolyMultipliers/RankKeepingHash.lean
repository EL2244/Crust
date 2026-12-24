import PolyMultipliers.LevelDefinitions
import PolyMultipliers.SumcheckComposition
/-! A linear hash that keeps rank. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {K : Type} [Field K] {Xb : ℕ → K[X]} {Δ : K[X] →ₗ[K] K[X]} {θ : ℕ → K} {N' τ d : ℕ}

lemma graded_top (hX : ∀ c, (Xb c).degree = c) {c : ℕ} {p : K[X]} (hp : p.degree < (c + 1 : ℕ)) :
    ∃ a : K, (p - a • Xb c).degree < c := by
  have h0 : (Xb c).coeff c ≠ 0 := coeff_ne_zero_of_eq_degree (hX c)
  refine ⟨p.coeff c / (Xb c).coeff c, (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_⟩
  rcases hm.eq_or_lt with rfl | hm
  · simp [h0]
  · rw [coeff_sub, coeff_smul, (degree_lt_iff_coeff_zero _ _).1 hp m hm,
      coeff_eq_zero_of_degree_lt (p := Xb c) (n := m) (by rw [hX]; exact_mod_cast hm), smul_zero, sub_zero]

section
variable (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < N', Δ (Xb c) = θ c • Xb c)
include hX hΔ

lemma diag_step : ∀ c < N', ∀ p : K[X], p.degree < (c + 1 : ℕ) → (Δ p - θ c • p).degree < c := by
  intro c
  induction c with
  | zero =>
    intro hc p hp
    obtain ⟨a, ha⟩ := graded_top hX hp
    have : p = a • Xb 0 := sub_eq_zero.1 (by simpa using ha)
    rw [this, map_smul, hΔ 0 hc, smul_comm, sub_self]; simp
  | succ c ih =>
    intro hc p hp
    obtain ⟨a, ha⟩ := graded_top hX hp
    have e : Δ p - θ (c + 1) • p = (Δ (p - a • Xb (c + 1)) - θ c • (p - a • Xb (c + 1))) +
        (θ c - θ (c + 1)) • (p - a • Xb (c + 1)) := by
      rw [map_sub, map_smul, hΔ _ hc]; module
    rw [e]
    exact deg_add_lt (deg_lt_mono (ih (by omega) _ ha) (by omega)) ((degree_smul_le _ _).trans_lt ha)

lemma diag_pow {c : ℕ} (hc : c < N') {p : K[X]} (hp : p.degree < (c + 1 : ℕ)) (i : ℕ) :
    ((Δ ^ i) p).degree < (c + 1 : ℕ) ∧ ((Δ ^ i) p).coeff c = θ c ^ i * p.coeff c := by
  induction i with
  | zero => simpa using hp
  | succ i ih =>
    have h := diag_step hX hΔ c hc _ ih.1
    have h2 := coeff_eq_zero_of_degree_lt h
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · rw [← sub_add_cancel (Δ _) (θ c • (Δ ^ i) p)]
      exact deg_add_lt (deg_lt_mono h (by omega)) ((degree_smul_le _ _).trans_lt ih.1)
    · rw [coeff_sub, sub_eq_zero, coeff_smul, ih.2] at h2
      rw [h2, smul_eq_mul]; ring

/-- no relation `∑_j X_j Δ^i r_j = 0` (all `i < d`) among vectors of a space of dimension `d` -/
lemma no_relation (hθ : Set.InjOn θ (Set.Iio N')) {g : Fin d → K[X]} {r : Fin τ → K[X]}
    (hr : ∀ j, r j ∈ Submodule.span K (Set.range g)) (hN : ∀ j, (r j).degree < N')
    (h : ∀ i < d, ∑ j : Fin τ, Xb j * (Δ ^ i) (r j) = 0) : r = 0 := by
  by_contra hne
  obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image {j | r j ≠ 0} (fun j => j + (r j).natDegree)
    (let ⟨j, hj⟩ := Function.ne_iff.1 hne; ⟨j, by simpa using hj⟩)
  simp only [mem_filter, mem_univ, true_and] at hj₀ hmax
  set m := j₀ + (r j₀).natDegree
  let J : Finset (Fin τ) := {j | r j ≠ 0 ∧ j + (r j).natDegree = m}
  have hJ : ∀ j, j ∈ J ↔ r j ≠ 0 ∧ j + (r j).natDegree = m := by simp [J]
  have hlt : ∀ j, r j ≠ 0 → (r j).natDegree < N' := fun j => ((deg_lt_iff _ _).1 (hN j)).resolve_left
  have hcard : #J ≤ d := by
    have li : LinearIndependent K fun j : J => r j := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hn
      obtain ⟨j₁, h1, h2⟩ := exists_min_image {j | c j ≠ 0} id
        (let ⟨j, hj⟩ := not_forall.1 hn; ⟨j, by simpa using hj⟩)
      simp only [mem_filter, mem_univ, true_and, id] at h1 h2
      have := congrArg (coeff · (r j₁).natDegree) hc
      simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_zero] at this
      rw [sum_eq_single j₁ (fun j _ hj => by_contra fun h0 => ?_) (by simp)] at this
      · exact mul_ne_zero h1 (leadingCoeff_ne_zero.2 ((hJ _).1 j₁.2).1) this
      · have a := le_natDegree_of_ne_zero (right_ne_zero_of_mul h0)
        have b : (j₁.1 : ℕ) < j.1 := (h2 j (left_ne_zero_of_mul h0)).lt_of_ne hj.symm
        have := ((hJ _).1 j₁.2).2
        have := ((hJ _).1 j.2).2
        omega
    have := Module.Finite.span_of_finite K (Set.finite_range g)
    have := (LinearIndependent.of_comp (v := fun j : J => (⟨r j, hr j⟩ : Submodule.span K _))
      (Submodule.subtype _) li).fintype_card_le_finrank.trans (finrank_range_le_card g)
    simpa using this
  have hXn : ∀ c, (Xb c).natDegree = c := fun c => natDegree_eq_of_degree_eq_some (hX c)
  have hco : ∀ i < d, ∑ j ∈ J, θ (r j).natDegree ^ i * ((Xb j).coeff j * (r j).leadingCoeff) = 0 := by
    intro i hi
    have := congrArg (coeff · m) (h i hi)
    simp only [finsetSum_coeff, coeff_zero] at this
    have hd : ∀ j, r j ≠ 0 → _ := fun j h0 => diag_pow hX hΔ (hlt j h0)
      ((deg_lt_iff (r j) _).2 (Or.inr (Nat.lt_succ_self _))) i
    rw [← this, ← sum_subset (subset_univ J) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨h0, e⟩ := (hJ j).1 hj
      rw [← e, coeff_mul_add_eq_of_natDegree_le (dg := (r j).natDegree) (hXn j).le
        (natDegree_le_pred (hd j h0).1), (hd j h0).2,
        coeff_natDegree]
      ring
    · by_cases h0 : r j = 0
      · simp [h0]
      · have := hmax j h0
        have : ¬ j + (r j).natDegree = m := fun e => hj ((hJ j).2 ⟨h0, e⟩)
        exact coeff_eq_zero_of_degree_lt (deg_mul_lt (hXn j).le (hd j h0).1 (by omega))
  have h0 : j₀ ∈ J := (hJ _).2 ⟨hj₀, rfl⟩
  let q : K[X] := ∏ j ∈ J.erase j₀, (X - C (θ (r j).natDegree))
  have hq : q.natDegree < d := by
    rw [natDegree_finsetProd_X_sub_C_eq_card]; exact (card_erase_lt_of_mem h0).trans_le hcard
  have : ∑ j ∈ J, q.eval (θ (r j).natDegree) * ((Xb j).coeff j * (r j).leadingCoeff) = 0 := by
    simp only [eval_eq_sum_range' hq, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun i hi => by rw [← mul_sum, hco i (mem_range.1 hi), mul_zero]
  rw [sum_eq_single_of_mem j₀ h0 fun j hj hne => by
    rw [eval_prod, prod_eq_zero (mem_erase.2 ⟨hne, hj⟩) (by simp), zero_mul]] at this
  refine mul_ne_zero ?_ (mul_ne_zero (coeff_ne_zero_of_eq_degree (hX _))
    (leadingCoeff_ne_zero.2 hj₀)) this
  rw [eval_prod]
  refine prod_ne_zero_iff.2 fun j hj e => (mem_erase.1 hj).1 (Fin.ext ?_)
  obtain ⟨a, b⟩ := (hJ j).1 (mem_erase.1 hj).2
  have := hθ (hlt _ hj₀) (hlt _ a) (by simpa [sub_eq_zero] using e)
  omega
end

lemma Pr_onto {A A' : Type} [AddCommGroup A] [AddCommGroup A'] [Fintype A] [Fintype A'] (f : A →+ A')
    (hf : Function.Surjective f) (v : A') : Pr (fun a => f a = v) = 1 / Fintype.card A' := by
  have h : Fintype.card A = Fintype.card A' * #{a | f a = v} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (by simp),
      sum_congr rfl fun y _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf v)]
    simp
  have h0 : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (Fintype.card A' : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Pr, div_eq_div_iff h0 h1, one_mul, mul_comm]
  exact_mod_cast h.symm

theorem hash_uniform [Fintype K] (hX : ∀ c, (Xb c).degree = c) (hΔ : ∀ c < N', Δ (Xb c) = θ c • Xb c)
    (hθ : Set.InjOn θ (Set.Iio N')) {Pt : Finset K} (hP : N' + τ - 1 ≤ #Pt) {g : Fin d → K[X]}
    (hg : LinearIndependent K g) (hN : ∀ a, (g a).degree < N') (v : Fin d → Fin τ → K) :
    Pr (fun u : Fin d → Pt → K => ∀ a, rankHash Xb Δ τ u (g a) = v a) =
      1 / Fintype.card K ^ (τ * d) := by
  let f : (Fin d → Pt → K) →ₗ[K] (Fin d × Fin τ → K) :=
    { toFun := fun u q => rankHash Xb Δ τ u (g q.1) q.2
      map_add' := fun u u' => by funext q; simp [rankHash, add_mul, mul_add, sum_add_distrib]
      map_smul' := fun c u => by funext q; simp [rankHash, mul_sum, mul_assoc, mul_left_comm] }
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let r : Fin τ → K[X] := fun j => ∑ a, φ (Pi.single (a, j) 1) • g a
    have hr : ∀ j, (r j).degree < N' := fun j =>
      deg_sum_lt _ fun a _ => (degree_smul_le _ _).trans_lt (hN a)
    have := no_relation hX hΔ hθ (g := g) (r := r) (fun j => Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) hr fun i hi => by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero Pt (deg_sum_lt _ fun j _ => ?_) fun x hx => ?_
      · rcases (deg_lt_iff _ _).1 (hr j) with h0 | h0
        · simp [h0]
        · have := j.2
          exact deg_mul_lt (natDegree_eq_of_degree_eq_some (hX j)).le (diag_pow hX hΔ h0
            ((deg_lt_iff _ _).2 (Or.inr (Nat.lt_succ_self _))) i).1 (by omega)
      · have h0 := LinearMap.mem_ker.1
          (hker ⟨fun i' x' => if i' = ⟨i, hi⟩ ∧ x' = ⟨x, hx⟩ then 1 else 0, rfl⟩)
        rw [pi_eq_sum_univ' (f _), map_sum, Fintype.sum_prod_type_right] at h0
        rw [← h0, eval_finsetSum]
        refine sum_congr rfl fun j _ => ?_
        simp [r, f, rankHash, ite_and, eval_finsetSum, mul_sum, mul_comm, mul_left_comm]
    refine hφ (LinearMap.pi_ext' fun q => ?_)
    ext
    simpa using Fintype.linearIndependent_iff.1 hg _ (congrFun this q.2) q.1
  have := Pr_onto f.toAddMonoidHom hf fun q => v q.1 q.2
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm d] at this
  rw [← Nat.cast_pow, ← this]
  exact Pr_congr fun u => ⟨fun h => funext fun q => congrFun (h q.1) q.2,
    fun h a => funext fun j => congrFun h (a, j)⟩

variable {s N : ℕ}
/-- `concat` as a linear map -/
noncomputable def concatL : Resp K Unit s N →ₗ[K] K[X] where
  toFun := concat
  map_add' g g' := by simp [concat, mul_add, sum_add_distrib]
  map_smul' c g := by simp [concat, smul_sum]

lemma concat_deg (g : Resp K Unit s N) : (concat g).degree < (s * N : ℕ) :=
  deg_sum_lt _ fun a _ => deg_mul_lt (natDegree_X_pow _).le (mem_degreeLT.1 (g a ()).2) (by
    have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt a.2); rw [mul_comm s]; linarith)

lemma concat_ker : LinearMap.ker (concatL : Resp K Unit s N →ₗ[K] K[X]) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun g hg => funext fun a => funext fun c => Subtype.ext ?_
  have hz := fun a => (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 (g a ()).2)
  ext n
  by_cases hn : N ≤ n
  · exact hz a n hn
  have := congrArg (coeff · (N * a + n)) (show concat g = 0 from hg)
  simp only [concat, finsetSum_coeff, coeff_X_pow_mul', coeff_zero] at this
  rw [sum_eq_single a (fun b _ hb => ?_) (by simp)] at this
  · simpa using this
  · split_ifs with h
    · rcases lt_or_gt_of_ne hb with l | l <;>
        have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt (Fin.lt_def.1 l)) <;>
        rw [Nat.mul_succ] at this
      · exact hz b _ (by omega)
      · omega
    · rfl

theorem hash_keepsRank [Fintype K] (hX : ∀ c, (Xb c).degree = c)
    (hΔ : ∀ c < s * N, Δ (Xb c) = θ c • Xb c) (hθ : Set.InjOn θ (Set.Iio (s * N))) {Pt : Finset K}
    (hP : s * N + τ - 1 ≤ #Pt) : KeepsRank K (fun (u : Fin d → Pt → K) (g : Resp K Unit s N) =>
      rankHash Xb Δ τ u (concat g)) d (1 / Fintype.card K ^ (τ * d)) := by
  intro g₀ g hg
  rw [← hash_uniform hX hΔ hθ hP (hg.map' concatL concat_ker) (fun a => concat_deg _) 0]
  refine Pr_mono fun u h a => funext fun j => ?_
  have := sub_eq_zero.2 (congrFun (h a) j)
  simp only [Function.comp, map_sub, rankHash, eval_sub, mul_sub, sum_sub_distrib] at this ⊢
  exact this

theorem points_keepRank {F : Type} [Field F] [Fintype F] [Algebra K F] (τ' : ℕ) :
    KeepsRank K (fun (ξ : Fin τ' → F) (g : Resp K Unit s N) i => aeval (ξ i) (concat g)) 1
      (((s * N : ℕ) / Fintype.card F) ^ τ') := by
  intro g₀ g hg
  have h0 : concatL (g 0 - g₀) ≠ 0 := fun e => hg.ne_zero 0 (LinearMap.ker_eq_bot'.1 concat_ker _ e)
  have h1 := Pr_zero (map_ne_zero (f := algebraMap K F) h0) (d := s * N)
    (natDegree_map_le.trans (natDegree_le_of_degree_le (concat_deg _).le))
  refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) h1 τ')
  rw [← Fin.prod_const, ← Pr_pi]
  convert Pr_mono (α := Fin τ' → F) (F := fun ξ => ∀ i,
    ((concatL (g 0 - g₀)).map (algebraMap K F)).eval (ξ i) = 0) ?_
  intro ξ h i
  rw [eval_map_algebraMap, map_sub, map_sub, sub_eq_zero]
  exact congrFun (h 0) i
end PolyMultLevels
