import PolyMultipliers.ReedSolomonWords
import PolyMultipliers.CommonDenominatorLemmas
/-! The first steps of the main theorem: independence modulo short multiples, `stepEach` and the lemmas on a common step. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B K : Type} (E : Type) [Field B] [Field K] [Field E] [Algebra B K] [Algebra K E]
  [Algebra B E] [IsScalarTower B K E] {Dom : Finset B} {M W Ch : Type} [Fintype W] [Fintype Ch]
  {s e ρ N As k r t : ℕ} {S : Finset Dom}

def lift (U : W → M → Dom → B) (i : W) : M → Dom → E := fun c x => algebraMap B E (U i c x)
/-- the word `X_j U_i` -/
noncomputable def word (Xb : Fin e → K[X]) (U : W → M → Dom → B) (p : Fin e × W) : M → Dom → E :=
  pm ((Xb p.1).map (algebraMap K E)) (lift E U p.2)

variable {U : W → M → Dom → B}
variable {E}
/-- `ν*(S) ≥ ρ` (the spread of Theorem 1G): an admissible choice of `ρ` words is independent modulo `C_N(S)` -/
def Full (Adm : (Fin ρ → Fin e × W) → Prop) (v : Fin e × W → M → Dom → E) (N : ℕ)
    (S : Finset Dom) : Prop :=
  ∃ f, Adm f ∧ ∀ c : Fin ρ → E, ∑ t, c t • v (f t) ∈ RS N S → c = 0

lemma no_denom_iff {M' : Type} {V : M' → Dom → E} : (¬ ∃ D, Denom k r S V D) ↔
    ∀ c : Fin (r + 1) → E, ∑ t, c t • pm (X ^ (t : ℕ)) V ∈ RS (k + r) S → c = 0 := by
  have key : ∀ c : Fin (r + 1) → E,
      ∑ t, c t • pm (X ^ (t : ℕ)) V = pm (∑ t : Fin (r + 1), C (c t) * X ^ (t : ℕ)) V := fun c => by
    simp only [← smul_eq_C_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨fun h c hc => funext fun t => by_contra fun ht => ?_, fun h ⟨D, hD⟩ => ?_⟩
  · have h0 : (∑ t : Fin (r + 1), C (c t) * X ^ (t : ℕ)) ≠ 0 := fun e => ht (by
      simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · t) e)
    exact h ⟨_, denom_iff.2 ⟨h0, Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2
      (degree_sum_fin_lt _)), key c ▸ hc⟩⟩
  · obtain ⟨h0, h1, h2⟩ := denom_iff.1 hD
    have := h (fun t => D.coeff t) (by
      rwa [key, Fin.sum_univ_eq_sum_range fun t => C (D.coeff t) * X ^ t,
        ← as_sum_range_C_mul_X_pow' D (Nat.lt_succ_of_le h1)])
    exact leadingCoeff_ne_zero.2 h0 (congrFun this ⟨D.natDegree, Nat.lt_succ_of_le h1⟩)

lemma map_indep {ι : Type} [Fintype ι] {Xb : ι → K[X]} (h : LinearIndependent K Xb) :
    LinearIndependent E fun j => (Xb j).map (algebraMap K E) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro d hd j
  by_contra hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hne
  refine hf (h (fun j => f (d j)) (Polynomial.ext fun n => ?_) j)
  have := congrArg (fun p => f (coeff p n)) hd
  simpa only [finsetSum_coeff, coeff_smul, coeff_map, smul_eq_mul, map_sum, coeff_zero, map_zero,
    mul_comm (d _), ← Algebra.smul_def, map_smul, mul_comm (f _)] using this

/-- independent short multiples of `Z` span all short multiples of `Z` -/
lemma span_mul {Xb : Fin e → K[X]} (h : LinearIndependent K Xb) (J : Finset (Fin e)) {Z : K[X]}
    (hdiv : ∀ j ∈ J, ∃ q : K[X], q.degree < #J ∧ Xb j = Z * q) {p : E[X]}
    (hp : p.degree < (#J : ℕ)) :
    Z.map (algebraMap K E) * p ∈ span E (Set.range fun j : J => (Xb j).map (algebraMap K E)) := by
  have h1 : span E (Set.range fun j : J => (Xb j).map (algebraMap K E)) ≤
      (degreeLT E #J).map (LinearMap.mulLeft E (Z.map (algebraMap K E))) := by
    rw [span_le, Set.range_subset_iff]
    intro j
    obtain ⟨q, hq, e⟩ := hdiv j j.2
    exact ⟨q.map (algebraMap K E), mem_degreeLT.2 (by rwa [degree_map]), by simp [e]⟩
  rw [eq_of_le_of_finrank_le h1]
  · exact ⟨p, mem_degreeLT.2 hp, rfl⟩
  · rw [finrank_span_eq_card (b := fun j : J => (Xb j).map (algebraMap K E))
      ((map_indep h).comp _ Subtype.val_injective), Fintype.card_coe]
    exact (finrank_map_le _ _).trans (by simp [finrank_eq_card_basis (degreeLT.basis E #J)])

lemma basis_span {Xb : Fin e → K[X]} (hX : IsBasis Xb) {p : E[X]} (hp : p.degree < e) :
    p ∈ span E (Set.range fun j : (univ : Finset (Fin e)) => (Xb j).map (algebraMap K E)) := by
  simpa only [Polynomial.map_one, one_mul] using span_mul hX.1 univ (Z := 1)
    (fun j _ => ⟨Xb j, by simpa using hX.2 j, by simp⟩) (p := p) (by simpa using hp)

lemma pm_span {ι : Type} {Xb : ι → E[X]} {p : E[X]} (hp : p ∈ span E (Set.range Xb))
    {V : M → Dom → E} {F : Submodule E (M → Dom → E)} (h : ∀ j, pm (Xb j) V ∈ F) : pm p V ∈ F := by
  induction hp using span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul a x _ b => rw [map_smul]; exact smul_mem _ _ b

variable [Fintype M]
/-- chosen coordinates lie in distinct slots -/
def Slots {ι : Type} (R : ι → Fin e → Prop) (f : Fin ρ → Fin e × W) : Prop :=
  ∃ g : Fin ρ → ι, g.Injective ∧ ∀ t, R (g t) (f t).1

lemma not_full {ι : Type} [Fintype ι] {R : ι → Fin e → Prop} {v : Fin e × W → M → Dom → E}
    (hρ : ρ ≤ Fintype.card ι) (h : ¬ Full (Slots (ρ := ρ) R) v N S) :
    ∃ (J : Finset ι) (F : Submodule E (M → Dom → E)) (ν : ℕ), RS N S ≤ F ∧
      (∀ j ∈ J, ∀ j' i, R j j' → v (j', i) ∈ F) ∧ ν + Fintype.card ι < #J + ρ ∧
      finrank E F ≤ finrank E (RS N S : Submodule E (M → Dom → E)) + ν := by
  by_contra hc
  obtain ⟨g, f, h1, h2, h3⟩ := rado' hρ (fun j p => R j p.1) v (RS N S) fun J => by
    by_contra hJ
    have := finrank_mono (le_sup_left (a := RS N S)
      (b := ⨆ j ∈ J, span E (v '' {p | R j p.1})))
    refine hc ⟨J, _, #J + ρ - Fintype.card ι - 1,
      le_sup_left (b := ⨆ j ∈ J, span E (v '' {p | R j p.1})),
      fun j hj j' i hR => mem_sup_right (mem_iSup_of_mem j (mem_iSup_of_mem hj
        (subset_span ⟨(j', i), hR, rfl⟩))), by omega, by omega⟩
  exact h ⟨f, ⟨g, h1, h2⟩, h3⟩

variable [Infinite E] {Xb : Fin (t + 1) → K[X]} {R : Fin (t + 1) → Fin (t + 1) → Prop}

theorem stepEach (hX : IsBasis Xb) (hr : r ≤ t) (hR : ∀ j, R j j) (hS : k + t + r < #S)
    (h : ¬ Full (Slots (ρ := r + 1) R) (word E Xb U) (k + t) S) : EachDenom E k r U S := by
  intro a
  obtain ⟨J, F, ν, h1, h2, h3, h4⟩ := not_full (by simpa using hr) h
  rw [Fintype.card_fin] at h3
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ i, a i • lift E U i := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin (t + 1) → M → Dom → E, ∀ j, u j = pm ((Xb j).map (algebraMap K E)) V :=
    ⟨_, fun _ => rfl⟩
  have h5 : Gn (k + t) S (t + 1) (fun _ : Unit => V) ≤ F ⊔ span E (Set.range fun j : ↥Jᶜ => u j) := by
    refine _root_.sup_le (h1.trans le_sup_left) (span_le.2 ?_)
    rintro _ ⟨-, p, hp, rfl⟩
    refine pm_span (basis_span hX hp) fun j => ?_
    by_cases hj : j.1 ∈ J
    · refine mem_sup_left ?_
      simp only [hV, map_sum, map_smul]
      exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (h2 _ hj _ i (hR _))
    · exact mem_sup_right (subset_span ⟨⟨j, mem_compl.2 hj⟩, hu _⟩)
  have h6 := (finrank_mono h5).trans (finrank_add_le_finrank_add_finrank _ _)
  have h7 : finrank E (span E (Set.range fun j : ↥Jᶜ => u j)) ≤ _ := finrank_range_le_card _
  have h8 := card_add_card_compl J
  rw [Fintype.card_fin] at h8
  rw [Fintype.card_coe] at h7
  obtain ⟨D, d1, d2, d3⟩ := rel_small (V := fun _ : Unit => V) hr hS (by omega)
  refine ⟨D, denom_iff.2 ⟨d1, d2, ?_⟩⟩
  convert d3 () using 2
  funext c x
  simp [hV, lift]

/-- large agreement gives a common denominator -/
theorem stepCommon_large (hS : k + 3 * r ≤ #S) (h : EachDenom E k r U S) : CommonDenom k r U S := by
  obtain ⟨D, hD⟩ := three_points hS (span E (Set.range (lift E U))) fun V hV => by
    obtain ⟨a, rfl⟩ := (mem_span_range_iff_exists_fun E).1 hV
    convert h a using 3
    funext c x
    simp [lift]
  exact descend fun i => hD _ (subset_span ⟨i, rfl⟩)

/-- the same for a nested basis -/
theorem stepCommon_nested {Cls : Type} {cls : Fin (t + 1) → Cls} (hX : IsBasis Xb)
    (hr : r ≤ t) (hA : Nested Xb cls) (hR : ∀ j j', cls j = cls j' → R j j') (hS : k + t + r < #S)
    (h : ¬ Full (Slots (ρ := r + 1) R) (word E Xb U) (k + t) S) : CommonDenom k r U S := by
  obtain ⟨J, F, ν, h1, h2, h3, h4⟩ := not_full (by simpa using hr) h
  rw [Fintype.card_fin] at h3
  let J' : Finset (Fin (t + 1)) := {j | cls j ∈ J.image cls}
  obtain ⟨Z, hdeg, hZ⟩ := hA J' fun j hj j' e => mem_filter.2 ⟨mem_univ _, e ▸ (mem_filter.1 hj).2⟩
  have hJ : J ⊆ J' := fun j hj => mem_filter.2 ⟨mem_univ _, mem_image_of_mem _ hj⟩
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have hZ0 : Z ≠ 0 := let ⟨_, _, e⟩ := hZ _ (hJ hj₀); left_ne_zero_of_mul (e ▸ hX.1.ne_zero j₀)
  have hc := card_le_card hJ
  obtain ⟨n, hn⟩ : ∃ n, #J' = n + 1 := ⟨#J' - 1, by omega⟩
  have hκ : k + (t - n) + n = k + t := by omega
  obtain ⟨D, d1, d2, d3⟩ := rel_small (S := S) (κ := k + (t - n)) (t := n) (ν := ν)
    (V := fun i => pm (Z.map (algebraMap K E)) (lift E U i)) (by omega) (by omega) (by
    rw [hκ]
    refine (finrank_mono (_root_.sup_le h1 (span_le.2 ?_))).trans h4
    rintro _ ⟨i, p, hp, rfl⟩
    rw [pm_pm, mul_comm]
    refine pm_span (span_mul hX.1 J' hZ (hn ▸ hp)) fun j => ?_
    obtain ⟨j', a, b⟩ := mem_image.1 (mem_filter.1 j.2).2
    exact h2 j' a j i (hR _ _ b))
  refine descend (E := E) (D := D * Z.map (algebraMap K E)) fun i => denom_iff.2
    ⟨mul_ne_zero d1 (map_ne_zero hZ0), natDegree_mul_le.trans ?_, ?_⟩
  · rw [natDegree_map]; omega
  · rw [← pm_pm]; exact RS_mono (by omega) (d3 i)

/-- groups of multiples of the other moduli are nested -/
lemma nested_of_dvd {Xb : Fin e → K[X]} {Cls : Type} [Fintype Cls] {cls : Fin e → Cls}
    (hX : IsBasis Xb) (m : Cls → K[X]) (hm : ∀ κ, (m κ).natDegree = #{j | cls j = κ})
    (hdiv : ∀ j, ∏ κ ∈ univ.erase (cls j), m κ ∣ Xb j) : Nested Xb cls := fun J hJ => by
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · exact ⟨1, by simp, by simp⟩
  let Z := ∏ κ ∈ (J.image cls)ᶜ, m κ
  have hZ : ∀ j ∈ J, Z ∣ Xb j := fun j hj => (prod_dvd_prod_of_subset _ _ _ fun κ hκ =>
    mem_erase.2 ⟨fun q => mem_compl.1 hκ (q ▸ mem_image_of_mem _ hj), mem_univ _⟩).trans (hdiv j)
  have hZ0 : Z ≠ 0 := ne_zero_of_dvd_ne_zero (hX.1.ne_zero j₀) (hZ _ hj₀)
  have hdeg : Z.natDegree + #J = e := by
    have h5 := sum_card_fiberwise_eq_card_filter univ (J.image cls)ᶜ cls
    have h6 := card_add_card_compl J
    rw [show ({j | cls j ∈ (J.image cls)ᶜ} : Finset _) = Jᶜ from Finset.ext fun j => by
      simpa using ⟨fun h q => h j q rfl, fun h j' q e => h (hJ j' q j e)⟩] at h5
    rw [natDegree_prod _ _ (prod_ne_zero_iff.1 hZ0), sum_congr rfl fun κ _ => hm κ, add_comm]
    convert h6
    simp
  refine ⟨Z, hdeg.le, fun j hj => ?_⟩
  obtain ⟨q, hq⟩ := hZ j hj
  refine ⟨q, (deg_lt_iff _ _).2 (Or.inr ?_), hq⟩
  have h0 := hX.1.ne_zero j
  have h2 := ((deg_lt_iff _ _).1 (hX.2 j)).resolve_left h0
  rw [hq] at h0 h2
  rw [natDegree_mul hZ0 (right_ne_zero_of_mul h0)] at h2
  omega

lemma IsCoprimeSplitting.nested {Xb : Fin e → K[X]} {Γ : Type} [Fintype Γ] {cls : Fin e → Γ}
    (h : IsCoprimeSplitting Xb cls) (hX : IsBasis Xb) : Nested Xb cls :=
  let ⟨Z, _, h⟩ := h
  nested_of_dvd hX Z (fun γ => (h γ).1) fun j =>
    let ⟨q, _, e⟩ := ((h _).2 _).1 (subset_span ⟨j, rfl, rfl⟩); ⟨q, e⟩

lemma IsLagrange.isBasis {Xb : Fin e → K[X]} (h : IsLagrange Xb) : IsBasis Xb := by
  obtain ⟨node, hn, h⟩ := h
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc j => ?_, fun j => ?_⟩
  · have := congrArg (eval (node j)) hc
    rw [eval_finsetSum, sum_eq_single j fun i _ hi => by
      simp [h, Lagrange.eval_basis_of_ne hi (mem_univ _)]] at this
    · simpa [h, Lagrange.eval_basis_self hn.injOn (mem_univ _)] using this
    · simp
  · rw [h, Lagrange.degree_basis hn.injOn (mem_univ _), card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_one_lt j.pos.ne'

lemma IsLagrange.coprime {Xb : Fin e → K[X]} (h : IsLagrange Xb) : IsCoprimeSplitting Xb id := by
  obtain ⟨node, hn, h⟩ := h
  refine ⟨fun j => X - C (node j), fun j j' hj => isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 (hn.ne hj)).isUnit, fun j => ⟨by simp [filter_eq'], fun p => ?_⟩⟩
  obtain ⟨c, hc, hX⟩ : ∃ c : K, c ≠ 0 ∧ Xb j = c • ∏ i ∈ univ.erase j, (X - C (node i)) :=
    ⟨∏ i ∈ univ.erase j, (node j - node i)⁻¹, prod_ne_zero_iff.2 fun i hi => inv_ne_zero
      (sub_ne_zero.2 (hn.ne (ne_of_mem_erase hi).symm)), by
        rw [h, smul_eq_C_mul, map_prod, ← prod_mul_distrib]; rfl⟩
  simp only [grp, id, Set.ofPred_eq_eq_singleton, Set.image_singleton, mem_span_singleton, hX,
    filter_eq', mem_univ, ite_true, card_singleton, Nat.cast_one]
  refine ⟨fun ⟨a, e⟩ => ⟨C (a * c), degree_C_lt, ?_⟩, fun ⟨q, hq, e⟩ => ⟨q.coeff 0 / c, ?_⟩⟩
  · rw [← e, smul_smul, smul_eq_C_mul, mul_comm]; congr!
  · rw [smul_smul, div_mul_cancel₀ _ hc, smul_eq_C_mul, mul_comm,
      ← eq_C_of_degree_le_zero (Nat.WithBot.lt_one_iff_le_zero.1 hq), e]; congr!

lemma coprime_one {Xb : Fin e → K[X]} (hX : IsBasis Xb) : IsCoprimeSplitting Xb fun _ => () := by
  refine ⟨fun _ => X ^ e, fun _ _ h => absurd rfl h, fun _ => ⟨by simp, fun p => ?_⟩⟩
  simp only [grp, Set.ofPred_true, Set.image_univ, filter_true, card_univ, Fintype.card_fin,
    univ_unique, erase_singleton, prod_empty, one_mul, exists_eq_right']
  refine ⟨fun h => mem_degreeLT.1 (span_le.2 (Set.range_subset_iff.2 fun j =>
    mem_degreeLT.2 (hX.2 j)) h), fun h => span_mono ?_ (basis_span (E := K) hX h)⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨j, by simp⟩

lemma isBasis_graded {Xb : ℕ → K[X]} (h : ∀ j, (Xb j).degree = j) (e : ℕ) :
    IsBasis fun j : Fin e => Xb j :=
  ⟨(Polynomial.Sequence.linearIndependent ⟨Xb, h⟩).comp _ Fin.val_injective, fun j => by
    rw [h]; exact_mod_cast j.2⟩
end PolyMultLevels
