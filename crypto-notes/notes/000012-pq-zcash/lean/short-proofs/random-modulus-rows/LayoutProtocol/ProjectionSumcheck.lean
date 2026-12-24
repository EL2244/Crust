import LayoutProtocol.Decoder
/-! The sum-check rounds make v, v_0 true: χ_D, rd, the projection. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

section
variable {F B K W J : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Fintype W] [Fintype J] {μ k₀ : ℕ} (y : Layout F B J μ k₀)

lemma lift_eq (g : F[X]) : y.lift g = aeval (y.σ.map (algebraMap F B)) g := by
  rw [Layout.lift, map_comp, comp_eq_aeval, aeval_map_algebraMap]

lemma lift_deg (g : F[X]) : (y.lift g).natDegree = g.natDegree * μ := by
  rw [Layout.lift, natDegree_map, natDegree_comp, y.deg]

lemma lift_monic (hμ : 1 ≤ μ) {g : F[X]} (h : g.Monic) : (y.lift g).Monic :=
  (h.comp y.monic (by rw [y.deg]; omega)).map _

lemma rd_lift (g : F[X]) (f : B[X]) : y.rd (y.lift g * f) = g * y.rd f := by
  rw [lift_eq]
  induction g using Polynomial.induction_on with
  | C a => rw [aeval_C, ← Algebra.smul_def, map_smul, smul_eq_C_mul]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval _), aeval_X, mul_comm _ (y.σ.map _), mul_assoc, y.rd_σ, h]; ring

lemma rep_deg (θ a : K) : (rep F θ a).degree < finrank F K ∨ rep F θ a = 0 := by
  unfold rep
  split_ifs with h
  exacts [.inl h.choose_spec.1, .inr rfl]

lemma rep_val [Finite K] (θ : Theta F K) (a : K) : aeval θ.1 (rep F θ.1 a) = a := by
  have : Module.Finite F K := Module.Finite.of_finite
  have h : ∃ g : F[X], g.degree < finrank F K ∧ aeval θ.1 g = a := by
    have h1 := (Field.primitive_element_iff_minpoly_natDegree_eq F θ.1).2 θ.2
    have h2 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite F θ.1)
    rw [h1, Algebra.adjoin_singleton_eq_range_aeval] at h2
    obtain ⟨g, hg⟩ : a ∈ (aeval (R := F) θ.1).range := h2 ▸ trivial
    have hm := minpoly.monic (IsIntegral.of_finite F θ.1)
    refine ⟨g %ₘ minpoly F θ.1, ?_, ?_⟩
    · exact (degree_modByMonic_lt _ hm).trans_eq ((degree_eq_natDegree hm.ne_zero).trans (congrArg _ θ.2))
    · rw [minpoly.aeval_modByMonic_minpoly]; exact hg
  rw [rep, dif_pos h]; exact h.choose_spec.2

lemma R'_deg (𝓘 : Finset W) (iM : W) (γ : W → J → K) (θ : Theta F K) (a : 𝓘 → B) (i : W) :
    (y.R' 𝓘 iM γ θ.1 a i).natDegree ≤ finrank F K * μ := by
  refine (natDegree_add_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_) ?_)
  · rcases rep_deg (F := F) θ.1 (γ i j) with h | h
    · rcases (deg_lt_iff _ _).1 (y.β_deg j) with h2 | h2
      · simp [h2]
      rcases (deg_lt_iff _ _).1 h with h | h
      · simp [h, lift_eq]
      refine natDegree_mul_le.trans ?_
      rw [lift_deg]
      have := Nat.mul_le_mul_right μ (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · simp [h, lift_eq]
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [Layout.m, lift_deg, θ.2]

lemma rd_R [Finite K] (𝓘 : Finset W) (iM : W) (γ : W → J → K) (θ : Theta F K) (a : 𝓘 → B) (f : W → B[X])
    (h : B[X]) : aeval θ.1 (y.rd (∑ i, y.R' 𝓘 iM γ θ.1 a i * f i + y.m θ.1 * h)) =
      (comb γ fun i => y.cmp (f i)).eval θ.1 := by
  have hm : ∀ h, aeval θ.1 (y.rd (y.m θ.1 * h)) = 0 := fun h => by
    rw [Layout.m, rd_lift, map_mul, minpoly.aeval, zero_mul]
  rw [map_add, map_add, hm, add_zero, map_sum, map_sum, comb, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [Layout.R', add_mul, mul_comm (C _) (y.m _), mul_assoc, map_add, map_add, hm, add_zero, sum_mul,
    map_sum, map_sum, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm (y.β j), mul_assoc, rd_lift, map_mul, rep_val, eval_mul, eval_C, eval_map_algebraMap]
  rfl

lemma comb_lin (γ γ' : W → J → K) (ξ : K) (w : W → J → F[X]) :
    comb (γ + ξ • γ') w = comb γ w + C ξ * comb γ' w := by
  simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_mul, sum_add_distrib,
    mul_sum, mul_assoc]

lemma comb_deg (γ : W → J → K) {w : W → J → F[X]} {n : ℕ} (h : ∀ i j, (w i j).degree < n) :
    (comb γ w).degree < n :=
  deg_sum_lt _ fun i _ => deg_sum_lt _ fun j _ =>
    deg_mul_lt (d := 0) (natDegree_C _).le (by rw [degree_map]; exact h i j) le_rfl

lemma comb_coeff (γ : W → J → K) (w : W → J → F[X]) (l : K →ₗ[F] F) (n : ℕ) :
    l ((comb γ w).coeff n) = (∑ i, ∑ j, l (γ i j) • w i j).coeff n := by
  simp only [comb, finsetSum_coeff, coeff_C_mul, coeff_map, map_sum, coeff_smul, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma comb_pr (γ : W → J → K) (w : W → J → F[X]) (h : (comb γ w).degree < k₀) :
    comb γ w = comb γ fun i j => y.pr (w i j) := by
  ext n
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro l
  rw [map_sub, comb_coeff, comb_coeff, ← y.pr_fix (∑ i, ∑ j, l (γ i j) • w i j)]
  · simp only [map_sum, map_smul, sub_self]
  · rw [degree_lt_iff_coeff_zero] at h ⊢
    intro m hm
    rw [← comb_coeff, h m hm, map_zero]

/-- χ_D -/
lemma chi [Finite B] {D : B[X]} (hD : D.Monic) : ∃ χ : F[X], ∃ h : B[X], χ.Monic ∧
    χ.natDegree ≤ finrank F B * D.natDegree ∧ y.lift χ = D * h := by
  have : Module.Finite F B := Module.Finite.of_finite
  have := hD.finite_adjoinRoot
  have : Module.Finite F (AdjoinRoot D) := Module.Finite.trans B _
  set a := AdjoinRoot.mk D (y.σ.map (algebraMap F B))
  have h1 : D ∣ y.lift (minpoly F a) := by
    rw [← AdjoinRoot.mk_eq_zero, lift_eq]
    have := aeval_algHom_apply ((Ideal.Quotient.mkₐ F (Ideal.span {D}))) (y.σ.map (algebraMap F B))
      (minpoly F a)
    exact this.symm.trans (minpoly.aeval F a)
  obtain ⟨h, e⟩ := h1
  refine ⟨_, h, minpoly.monic (IsIntegral.of_finite F a), (minpoly.natDegree_le _).trans_eq ?_, e⟩
  rw [← finrank_mul_finrank F B, (AdjoinRoot.powerBasis' hD).finrank, AdjoinRoot.powerBasis'_dim]

lemma true_value (hμ : 1 ≤ μ) {D h : B[X]} {χ : F[X]} (hD : D.Monic) (hχ : χ.Monic) (e : y.lift χ = D * h)
    (P : W → B[X]) (γ : W → J → K) {v : K[X]} (hv : v.degree < k₀)
    (H : χ.map (algebraMap F K) * v = comb γ fun i => y.cmp (h * P i)) :
    v = comb γ (y.pp fun i => P i / D) := by
  have hm := lift_monic y hμ hχ
  have h0 : h ≠ 0 := fun h0 => hm.ne_zero (by rw [e, h0, mul_zero])
  have e1 : ∀ i j, y.cmp (h * P i) j = χ * y.cmp (P i / D) j + y.cmp (h * (P i % D)) j := fun i j => by
    simp only [Layout.cmp]
    rw [← rd_lift, ← map_add, e]
    congr 1
    linear_combination (-y.β j * h) * EuclideanDomain.div_add_mod (P i) D
  have e2 : (comb γ fun i => y.cmp (h * (P i % D))).degree < χ.natDegree := comb_deg _ fun i j =>
    y.cmp_deg j _ _ (by
      rw [mul_comm μ, ← lift_deg y, ← degree_eq_natDegree hm.ne_zero, e, degree_mul, degree_mul, add_comm]
      exact WithBot.add_lt_add_right (degree_eq_bot.not.2 h0) (degree_mod_lt _ hD.ne_zero))
  have e3 : χ.map (algebraMap F K) * (v - comb γ fun i => y.cmp (P i / D)) =
      comb γ fun i => y.cmp (h * (P i % D)) := by
    rw [mul_sub, H]
    simp only [comb, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [e1, Polynomial.map_add, Polynomial.map_mul]; ring
  have e4 : v = comb γ fun i => y.cmp (P i / D) := by
    by_contra hn
    have := degree_le_mul_left (χ.map (algebraMap F K)) (sub_ne_zero.2 hn)
    rw [e3, degree_map, degree_eq_natDegree hχ.ne_zero] at this
    exact absurd e2 (not_lt.2 this)
  rw [e4] at hv ⊢
  exact comb_pr y γ _ hv

lemma cmp_bound [Finite B] (hμ : 1 ≤ μ) {D h : B[X]} {χ : F[X]} (hD : D.Monic) (hχ : χ.Monic)
    (e : y.lift χ = D * h) (hc : χ.natDegree ≤ finrank F B * D.natDegree) {p : ℕ} (hp : D.natDegree ≤ p)
    {P : W → B[X]} (hP : ∀ i, (P i).natDegree ≤ μ * k₀ + p) (γ : W → J → K) {v : K[X]} (hv : v.degree < k₀) :
    (χ.map (algebraMap F K) * v - comb γ fun i => y.cmp (h * P i)).natDegree ≤ k₀ + finrank F B * p := by
  have : Module.Finite F B := Module.Finite.of_finite
  have hb : 0 < finrank F B := finrank_pos
  have hm := lift_monic y hμ hχ
  have h0 : h ≠ 0 := fun h0 => hm.ne_zero (by rw [e, h0, mul_zero])
  have e1 := lift_deg y χ
  rw [e, natDegree_mul hD.ne_zero h0] at e1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
  have : (χ.map (algebraMap F K) * v - comb γ fun i => y.cmp (h * P i)).degree <
      (k₀ + finrank F B * (D.natDegree + r) + 1 : ℕ) := by
    refine deg_sub_lt (deg_mul_lt (natDegree_map_le.trans hc) hv (by rw [mul_add]; omega))
      (comb_deg _ fun i j => y.cmp_deg j _ _ ((deg_lt_iff _ _).2 (.inr (natDegree_mul_le.trans_lt ?_))))
    have a1 := hP i
    have a2 := Nat.mul_le_mul_right μ hc
    have a3 : r ≤ μ * (finrank F B * r) := by
      rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hμ hb)
    have a4 : μ * (k₀ + finrank F B * (D.natDegree + r) + 1) =
      μ * k₀ + finrank F B * D.natDegree * μ + μ * (finrank F B * r) + μ := by ring
    omega
  rcases (deg_lt_iff _ _).1 this with h | h
  · simp [h]
  · omega
end

lemma Pr_fib {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e : β × γ ≃ α) {E : α → Prop} {q : ℝ}
    (hq : 0 ≤ q) (h : ∀ b, Pr (fun c => E (e (b, c))) ≤ q) : Pr E ≤ q := by
  rw [← Pr_equiv e]
  exact Pr_prod_le' hq h

lemma Pr_root {α K : Type} [Fintype α] [Field K] {f : α → K} (hf : Function.Injective f) {P : K[X]}
    (h0 : P ≠ 0) {N : ℕ} (hN : P.natDegree ≤ N) : Pr (fun a => P.eval (f a) = 0) ≤ N / Fintype.card α := by
  refine Pr_le_of_card ?_
  rw [← card_image_of_injective _ hf]
  refine (card_le_degree_of_subset_roots fun b hb => ?_).trans hN
  obtain ⟨a, h1, rfl⟩ := mem_image.1 hb
  exact (mem_roots h0).2 (mem_filter.1 h1).2

lemma Pr_pair {α K : Type} [Fintype α] [Field K] [Fintype K] {f : α → K} (hf : Function.Injective f)
    {P P' : K[X]} {N : ℕ} (hN : P.natDegree ≤ N) (hN' : P'.natDegree ≤ N) :
    Pr (fun c : K × α => ¬ (P = 0 ∧ P' = 0) ∧ (P + C c.1 * P').eval (f c.2) = 0) ≤
      1 / Fintype.card K + N / Fintype.card α := by
  refine (Pr_prod_le (Bad := fun ξ => ¬ (P = 0 ∧ P' = 0) ∧ P + C ξ * P' = 0) (p := 1)
    (q := N / Fintype.card α) zero_le_one (by positivity) (fun _ _ => Pr_le_one _) fun ξ h => ?_).trans ?_
  · by_cases h1 : P = 0 ∧ P' = 0
    · rw [Pr_false fun a ha => ha.1 h1]; positivity
    · exact (Pr_mono fun a ha => ha.2).trans (Pr_root hf (fun e => h ⟨h1, e⟩)
        ((natDegree_add_le _ _).trans (max_le hN ((natDegree_C_mul_le _ _).trans hN'))))
  · rw [mul_one]
    refine add_le_add_left ((Pr_le_of_card (n := 1) (card_le_one.2 fun a ha b hb => ?_)).trans_eq (by simp)) _
    simp only [mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨h1, h2⟩ := ha
    have h3 := hb.2
    have h4 : P' ≠ 0 := fun e => h1 ⟨by simpa [e] using h2, e⟩
    have : (C a - C b) * P' = 0 := by linear_combination h2 - h3
    exact C_injective (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h4))

/-- one round of the sum-check -/
lemma round {K : Type} [Field K] [Fintype K] (D : Finset K) {N : ℕ} {g : K → K}
    (hg : ∃ P : K[X], P.natDegree ≤ N ∧ ∀ a, P.eval a = g a) (P : K[X]) :
    Off (N / (Fintype.card K - #D : ℝ)) fun r : {r // r ∉ D} =>
      P.natDegree ≤ N → P.eval r.1 = g r → ∀ a, P.eval a = g a := by
  obtain ⟨P', h1, h2⟩ := hg
  have hc : (Fintype.card K - #D : ℝ) = Fintype.card {r // r ∉ D} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub (card_le_univ _)]
  rw [hc]
  by_cases h : P.natDegree ≤ N ∧ P ≠ P'
  · refine ⟨_, Pr_root Subtype.val_injective (sub_ne_zero.2 h.2)
      ((natDegree_sub_le _ _).trans (max_le h.1 h1)), fun r hr _ e => absurd ?_ hr⟩
    rw [eval_sub, e, h2, sub_self]
  · refine ⟨fun _ => False, by rw [Pr_false fun _ h => h]; positivity, fun r _ hd _ => ?_⟩
    rw [not_and, not_not] at h
    rw [h hd]; exact h2

lemma sum_poly {K β : Type} [Field K] (D : Finset β) {N : ℕ} {g : β → K → K}
    (hg : ∀ b, ∃ P : K[X], P.natDegree ≤ N ∧ ∀ a, P.eval a = g b a) :
    ∃ P : K[X], P.natDegree ≤ N ∧ ∀ a, P.eval a = ∑ b ∈ D, g b a := by
  choose P h1 h2 using hg
  exact ⟨∑ b ∈ D, P b, natDegree_sum_le_of_forall_le _ _ fun b _ => h1 b, fun a => by
    simp [eval_finsetSum, h2]⟩
end ClaimLayer.LayerProofs
