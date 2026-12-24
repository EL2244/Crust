import PolyMultipliers.TestTightness
/-! A direct proof of the basic bound for the test, step by step, without `test_bound`. -/
open Polynomial Finset Module Submodule Matrix
open scoped Classical
namespace PolyMultLevels
variable {B K E W : Type} [Field B] [Field K] [Field E] [Algebra B K] [Algebra B E] [Fintype W]
  {Dom : Finset B} {T : Finset Dom} {N k r w As : ℕ}

/-- `Λ(f) = ∑_(x ∈ T) f(x) V(x) / Z_T'(x)`. -/
noncomputable def chk (T : Finset Dom) (V : Dom → E) : E[X] →ₗ[E] E :=
  ∑ x ∈ T, (V x / ∏ y ∈ T.erase x, (algebraMap B E x - algebraMap B E y)) • leval (algebraMap B E x)

/-- `𝒦_J`: the `f` of degree at most `r` with `Λ_i(X_j f) = 0` for all `i` and `j ∈ J`. -/
noncomputable def KJ (Λ : W → K[X] →ₗ[K] K) (Xb : Fin (r + 1) → K[X]) (J : Finset (Fin (r + 1))) :
    Submodule K K[X] :=
  degreeLT K (r + 1) ⊓ ⨅ j ∈ J, ⨅ i, LinearMap.ker (Λ i ∘ₗ LinearMap.mulLeft K (Xb j))

lemma mem_KJ {Λ : W → K[X] →ₗ[K] K} {Xb : Fin (r + 1) → K[X]} {J : Finset (Fin (r + 1))} {f : K[X]} :
    f ∈ KJ Λ Xb J ↔ f.degree < (r + 1 : ℕ) ∧ ∀ j ∈ J, ∀ i, Λ i (Xb j * f) = 0 := by
  simp only [KJ, Submodule.mem_inf, mem_degreeLT, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]

lemma chk_apply (V : Dom → E) (f : E[X]) : chk T V f =
    ∑ x ∈ T, ev f x * V x / ∏ y ∈ T.erase x, (algebraMap B E x - algebraMap B E y) := by
  simp only [chk, LinearMap.sum_apply, LinearMap.smul_apply, leval_apply, smul_eq_mul, ev]
  exact sum_congr rfl fun _ _ => by ring

theorem parity_checks (hT : #T = N + (r + 1)) {V : Dom → E} :
    Fits N T (fun _ : Unit => V) ↔ ∀ f : E[X], f.degree < (r + 1 : ℕ) → chk T V f = 0 := by
  have key : ∀ P f : E[X], (∀ x ∈ T, V x = ev P x) → (f * P).degree < (#T : ℕ) →
      chk T V f = (f * P).coeff (N + r) := fun P f h hd => by
    rw [show N + r = #T - 1 by omega, Lagrange.coeff_eq_sum (v := fun x : Dom => algebraMap B E x)
      ((algebraMap B E).injective.comp Subtype.val_injective).injOn hd, chk_apply]
    exact sum_congr rfl fun x hx => by rw [h x hx, ← ev_mul]; rfl
  refine ⟨fun ⟨P, hP⟩ f hf => ?_, fun h => ?_⟩
  · have := deg_mul_lt (D := f) (d := r) (((deg_lt_iff _ _).1 hf).elim (fun e => by simp [e])
      Nat.lt_succ_iff.1) (hP ()).1 le_rfl
    rw [key _ f (hP ()).2 (deg_lt_mono this (by omega)), coeff_eq_zero_of_degree_lt this]
  · obtain ⟨P, hP⟩ := RS_small (le_refl #T) fun _ : Unit => V
    refine ⟨P, fun c => ⟨(deg_lt_iff _ _).2 (or_iff_not_imp_right.2 fun hd => by_contra fun h0 => ?_),
      (hP c).2⟩⟩
    have h1 := ((deg_lt_iff _ _).1 (hP c).1).resolve_left h0
    obtain ⟨m, hm⟩ : ∃ m, N + r = (P c).natDegree + m := ⟨N + r - (P c).natDegree, by omega⟩
    have := key (P c) (X ^ m) (hP c).2 ((deg_lt_iff _ _).2 (.inr (by
      rw [natDegree_X_pow_mul _ h0]; omega)))
    rw [h _ (by rw [degree_X_pow]; exact_mod_cast by omega), hm, coeff_X_pow_mul] at this
    exact h0 (leadingCoeff_eq_zero.1 this.symm)

theorem denom_checks (hT : #T = k + 2 * r + 1) {V : Dom → E} {D : E[X]} :
    Denom k r T (fun _ : Unit => V) D ↔
      D ≠ 0 ∧ D.natDegree ≤ r ∧ ∀ f : E[X], f.degree < (r + 1 : ℕ) → chk T V (D * f) = 0 := by
  rw [denom_iff]
  refine and_congr_right' (and_congr_right' ((parity_checks (N := k + r) (r := r) (T := T) (by omega)
    (V := fun x => ev D x * V x)).trans (forall₂_congr fun f _ => Eq.congr_left ?_)))
  simp only [chk_apply, ev_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem consistent_checks (hT : #T = k + 2 * r + 1) {U₀ : Dom → K} {U : W → Dom → B} {z : W → K[X]} :
    Consistent (k + r) U₀ U z T ↔ ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, chk T (fun x => algebraMap B K (U i x)) (z i * f) = -chk T U₀ f := by
  refine Iff.trans ?_ ((parity_checks (N := k + r) (r := r) (T := T) (by omega)
    (V := fun x => U₀ x + ∑ i, ev (z i) x * algebraMap B K (U i x))).trans
    (forall₂_congr fun f _ => ?_))
  · exact ⟨fun ⟨g, a, b⟩ => ⟨fun _ => g, fun _ => ⟨a, fun x hx => (b x hx).symm⟩⟩,
      fun ⟨P, h⟩ => ⟨P (), (h ()).1, fun x hx => ((h ()).2 x hx).symm⟩⟩
  rw [eq_neg_iff_add_eq_zero, add_comm (∑ i, _)]
  refine Eq.congr_left ?_
  simp only [chk_apply, ev_mul, mul_add, add_div, sum_add_distrib, Finset.mul_sum, sum_div]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

variable {Xb : Fin (r + 1) → K[X]} {U : W → Dom → B}
lemma all_of_basis [Algebra K E] (hX : IsBasis Xb) (Λ : E[X] →ₗ[E] E) {f : E[X]}
    (h : ∀ j, Λ ((Xb j).map (algebraMap K E) * f) = 0) (p : E[X]) (hp : p.degree < (r + 1 : ℕ)) :
    Λ (f * p) = 0 :=
  (span_le (p := LinearMap.ker (Λ ∘ₗ LinearMap.mulLeft E f))).2 (by
    rintro _ ⟨j, rfl⟩; simpa [mul_comm] using h j) (basis_span hX hp)

/-- the dimension bound when `V_λ` has no denominator: the form is nondegenerate -/
theorem dim_of_each [Algebra K E] [IsScalarTower B K E] (hT : #T = k + 2 * r + 1) (hX : IsBasis Xb)
    {l : W → E} (h : ¬ ∃ D, Denom k r T (fun (_ : Unit) x => ∑ i, l i * algebraMap B E (U i x)) D)
    (J : Finset (Fin (r + 1))) :
    finrank K (KJ (fun i => chk T fun x => algebraMap B K (U i x)) Xb J) + #J ≤ r + 1 := by
  set A := KJ (fun i => chk T fun x => algebraMap B K (U i x)) Xb J with hA
  have := Module.Finite.of_basis (degreeLT.basis K (r + 1))
  have : FiniteDimensional K A := finiteDimensional_of_le inf_le_left
  obtain ⟨v, hv, hm⟩ : ∃ v : Fin (finrank K A) → K[X], LinearIndependent K v ∧ ∀ s, v s ∈ A :=
    ⟨A.subtype ∘ finBasis K A, (finBasis K A).linearIndependent.map' _ (ker_subtype _),
      fun s => (finBasis K A s).2⟩
  have hmap : ∀ g : K[X], chk T (fun x => ∑ i, l i * algebraMap B E (U i x)) (g.map (algebraMap K E)) =
      ∑ i, l i * algebraMap K E (chk T (fun x => algebraMap B K (U i x)) g) := fun g => by
    simp only [chk_apply, ev_map, map_sum, map_div₀, _root_.map_mul, map_prod, _root_.map_sub,
      Finset.mul_sum, sum_div, ← IsScalarTower.algebraMap_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  let Ψ : (Fin (finrank K A) → E) →ₗ[E] ↥Jᶜ → E := LinearMap.pi fun j =>
    chk T (fun x => ∑ i, l i * algebraMap B E (U i x)) ∘ₗ LinearMap.mulLeft E
    ((Xb j).map (algebraMap K E)) ∘ₗ Fintype.linearCombination E fun s => (v s).map (algebraMap K E)
  have := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero Ψ).2 fun c hc => by
    refine _root_.funext (Fintype.linearIndependent_iff.1 (map_indep (E := E) hv) c (by_contra fun h0 => h
      ⟨_, (denom_checks hT).2 ⟨h0, Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 (mem_degreeLT.1
        (Submodule.sum_mem _ fun s _ => smul_mem _ _ (mem_degreeLT.2 (by
          rw [degree_map]; exact (mem_KJ.1 (hm s)).1))))), all_of_basis hX _ fun j => ?_⟩⟩))
    by_cases hj : j ∈ J
    · rw [Finset.mul_sum, map_sum]
      refine sum_eq_zero fun s _ => ?_
      rw [mul_smul_comm, _root_.map_smul, ← Polynomial.map_mul, hmap]
      simp [(mem_KJ.1 (hm s)).2 j hj]
    · exact congrFun hc ⟨j, mem_compl.2 hj⟩)
  have h2 := card_add_card_compl J
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at this h2
  omega

/-- the dimension bound for a Lagrange basis, through the lemma on growth -/
theorem dim_of_lagrange (hT : #T = k + 2 * r + 1) (hL : IsLagrange Xb)
    (h : ¬ CommonDenom k r (fun i (_ : Unit) => U i) T) (J : Finset (Fin (r + 1))) :
    finrank K (KJ (fun i => chk T fun x => algebraMap B K (U i x)) Xb J) + #J ≤ r + 1 := by
  have hX := hL.isBasis
  obtain ⟨Z, hd, hZ⟩ := hL.coprime.nested hX J fun j hj j' e => (show j = j' from e) ▸ hj
  by_contra hc
  obtain ⟨D, d1, d2, d3⟩ := growth (l := #J) (ρ := r + 1)
    (A := KJ (fun i => chk T fun x => algebraMap B K (U i x)) Xb J) inf_le_left (by omega)
  have d4 := ((deg_lt_iff _ _).1 d2).resolve_left d1
  obtain ⟨j₀, hj₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have hZ0 : Z ≠ 0 := let ⟨_, _, e⟩ := hZ _ hj₀; left_ne_zero_of_mul (e ▸ hX.1.ne_zero j₀)
  refine h (descend (E := K) (D := Z * D) fun i => (denom_checks hT).2 ⟨mul_ne_zero hZ0 d1,
    natDegree_mul_le.trans (by omega), fun p hp => ?_⟩)
  rw [mul_assoc]
  refine (Submodule.mul_le (P := LinearMap.ker (chk T (fun x => algebraMap B K (U i x)) ∘ₗ
    LinearMap.mulLeft K Z))).2 (fun f hf q hq => ?_) (d3 p hp)
  have := (span_le (p := LinearMap.ker (chk T (fun x => algebraMap B K (U i x)) ∘ₗ
    LinearMap.mulRight K f))).2 (by rintro _ ⟨j, rfl⟩; simpa using (mem_KJ.1 hf).2 j j.2 i)
    (span_mul (E := K) hX.1 J hZ (mem_degreeLT.1 hq))
  simpa [mul_comm f q, mul_assoc] using this

variable [Fintype K]
/-- a linear system is solved with probability at most the density of its vanishing equations -/
lemma Pr_system {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J K) (b : I → K) :
    Pr (fun ξ : J → K => A *ᵥ ξ = b) ≤ Pr fun φ : I → K => Aᵀ *ᵥ φ = 0 := by
  have key : ∀ {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J K),
      Pr (fun ξ : J → K => A *ᵥ ξ = 0) = 1 / (Nat.card K ^ A.rank : ℕ) := fun A =>
    (Pr_ker A.mulVecLin.toAddMonoidHom).trans (by
      rw [Matrix.rank, ← Module.natCard_eq_pow_finrank]; rfl)
  rw [key, rank_transpose, ← key]
  by_cases h : ∃ ξ₀, A *ᵥ ξ₀ = b
  · obtain ⟨ξ₀, rfl⟩ := h
    exact Pr_le_equiv (Equiv.subRight ξ₀) fun ξ e => by simp [mulVec_sub, e]
  · exact (Pr_false (not_exists.1 h)).trans_le (Pr_nonneg _)

lemma Pr_system' {I J α β : Type} [Fintype I] [Fintype J] [Fintype α] [Fintype β] (A : I → J → K)
    (b : I → K) {P : α → Prop} {P' : β → Prop} (e : α ≃ (J → K)) (e' : (I → K) ≃ β)
    (h : ∀ a, P a → ∀ t, ∑ j, A t j * e a j = b t)
    (h' : ∀ φ, (∀ j, ∑ t, A t j * φ t = 0) → P' (e' φ)) : Pr P ≤ Pr P' := by
  refine le_trans ?_ ((Pr_system (Matrix.of A) b).trans ?_)
  · refine Pr_le_equiv e fun a ha => ?_
    funext t
    exact h a ha t
  · refine Pr_le_equiv e' fun φ hφ => h' φ fun j => ?_
    exact congrFun hφ j

lemma Pr_space {A : Submodule K K[X]} (hA : A ≤ degreeLT K (r + 1)) {n : ℕ}
    (h : finrank K A + n ≤ r + 1) :
    Pr (fun φ : Fin (r + 1) → K => ∑ t, C (φ t) * X ^ (t : ℕ) ∈ A) ≤ (1 / Fintype.card K) ^ n := by
  have := Module.Finite.of_basis (degreeLT.basis K (r + 1))
  have := finiteDimensional_of_le hA
  have := Module.finite_of_finite K (M := A)
  have h1 := Nat.card_le_card_of_injective (fun φ : {φ : Fin (r + 1) → K //
    ∑ t, C (φ t) * X ^ (t : ℕ) ∈ A} => (⟨_, φ.2⟩ : A)) fun φ φ' e => Subtype.ext (_root_.funext
      fun t => by simpa [coeff_X_pow, Fin.val_inj] using congrArg (fun p : A => p.1.coeff t) e)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := A), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  have hQ : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine (Pr_le_of_card h1).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, _root_.one_div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (pow_add _ _ _).ge.trans ((Nat.pow_le_pow_right Fintype.card_pos h).trans_eq
    (one_mul _).symm)

omit [Fintype K] in
lemma lin_mon (Λ : K[X] →ₗ[K] K) (g : K[X]) (φ : Fin (r + 1) → K) :
    Λ (g * ∑ t, C (φ t) * X ^ (t : ℕ)) = ∑ t : Fin (r + 1), Λ (g * X ^ (t : ℕ)) * φ t := by
  rw [Finset.mul_sum, map_sum]
  exact sum_congr rfl fun t _ => by rw [← smul_eq_C_mul, mul_smul_comm, _root_.map_smul, smul_eq_mul, mul_comm]

omit [Fintype K] in
lemma lin_sum (Λ : K[X] →ₗ[K] K) (c : Fin (r + 1) → K) (f : K[X]) :
    Λ ((∑ j, C (c j) * Xb j) * f) = ∑ j, Λ (Xb j * f) * c j := by
  rw [Finset.sum_mul, map_sum]
  exact sum_congr rfl fun t _ => by rw [← smul_eq_C_mul, smul_mul_assoc, _root_.map_smul, smul_eq_mul, mul_comm]

omit [Fintype K] in
lemma X_lt (t : Fin (r + 1)) : (X ^ (t : ℕ) : K[X]).degree < (r + 1 : ℕ) := by
  rw [degree_X_pow]; exact_mod_cast t.2

theorem one_uniform (hT : #T = k + 2 * r + 1) (hX : IsBasis Xb) (U₀ : Dom → K)
    (h : ¬ CommonDenom k r (fun i (_ : Unit) => U i) T) :
    Pr (fun c : W → Fin (r + 1) → K => Consistent (k + r) U₀ U (fun i => ∑ j, C (c i j) * Xb j) T) ≤
      (1 / Fintype.card K) ^ (r + 1) := by
  refine le_trans ?_ (Pr_space (r := r) (A := ⊥) bot_le (by simp))
  refine Pr_system' (fun (t : Fin (r + 1)) (p : W × Fin (r + 1)) =>
    chk T (fun x => algebraMap B K (U p.1 x)) (Xb p.2 * X ^ (t : ℕ))) (fun t => -chk T U₀ (X ^ (t : ℕ)))
    (Equiv.curry _ _ _).symm (Equiv.refl _) (fun c hc t => ?_) fun φ hφ => ?_
  · rw [← (consistent_checks hT).1 hc _ (X_lt t), Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [lin_sum]
    rfl
  · rw [Equiv.refl_apply, Submodule.mem_bot]
    by_contra h0
    refine h (descend (E := K) fun i => (denom_checks hT).2 ⟨h0, Nat.lt_succ_iff.1
      ((natDegree_lt_iff_degree_lt h0).2 (degree_sum_fin_lt φ)), all_of_basis hX _ fun j => ?_⟩)
    rw [Algebra.algebraMap_self, Polynomial.map_id, lin_mon]
    exact hφ (i, j)

theorem one_powers (hw : 1 ≤ w) (Λ : Fin w → K[X] →ₗ[K] K) (Λ₀ : K[X] → K)
    (h : ∀ J, finrank K (KJ Λ Xb J) + #J ≤ r + 1) :
    Pr (fun χ : Fin (r + 1) → K × K => ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, Λ i ((∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) * f) = Λ₀ f) ≤
      (w / Fintype.card K) ^ (r + 1) := by
  obtain ⟨c, hc⟩ : ∃ c : (Fin (r + 1) → K) → Fin (r + 1) → Fin w → K, ∀ φ j i,
    c φ j i = Λ i (Xb j * ∑ t, C (φ t) * X ^ (t : ℕ)) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (w - 1 : ℕ) / Fintype.card K := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h1 : ∀ a : Fin w → K, Pr (fun α : K => ∑ i, a i * α ^ (i : ℕ) = 0) ≤
      (if ∀ i, a i = 0 then 1 else 0) + δ := fun a => by
    split_ifs with ha
    · exact (Pr_le_one _).trans (le_add_of_nonneg_right δ0)
    · obtain ⟨i, hi⟩ := not_forall.1 ha
      have hp : (∑ i : Fin w, C (a i) * X ^ (i : ℕ)) ≠ 0 := fun e => hi (by
        simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) e)
      obtain ⟨bad, b1, b2⟩ := roots_bad hp
        (Nat.le_sub_one_of_lt ((natDegree_lt_iff_degree_lt hp).2 (degree_sum_fin_lt _)))
      rw [zero_add, hδ]
      exact Pr_le_of_card ((card_le_card fun α hα => b2 α (by
        simpa [eval_finsetSum] using hα)).trans b1)
  have h2 : ∀ α : Fin (r + 1) → K, Pr (fun ξ : Fin (r + 1) → K => ∀ f : K[X], f.degree < (r + 1 : ℕ) →
      ∑ i, Λ i ((∑ j, C (ξ j * α j ^ (i : ℕ)) * Xb j) * f) = Λ₀ f) ≤
      Pr fun φ : Fin (r + 1) → K => ∀ j, ∑ i, c φ j i * α j ^ (i : ℕ) = 0 := fun α => by
    refine Pr_system' (fun t j : Fin (r + 1) => ∑ i, Λ i (Xb j * X ^ (t : ℕ)) * α j ^ (i : ℕ))
      (fun t => Λ₀ (X ^ (t : ℕ))) (Equiv.refl _) (Equiv.refl _) (fun ξ hξ t => ?_) fun φ hφ j => ?_
    · rw [← hξ _ (X_lt t)]
      simp only [lin_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).trans (sum_congr rfl fun _ _ => by
        rw [Equiv.refl_apply]; ring)
    · rw [← hφ j]
      simp only [hc, lin_mon, Finset.sum_mul, Equiv.refl_apply]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h3 : ∀ φ, Pr (fun α : Fin (r + 1) → K => ∀ j, ∑ i, c φ j i * α j ^ (i : ℕ) = 0) ≤
      ∏ j, ((if ∀ i, c φ j i = 0 then 1 else 0) + δ) := fun φ => by
    have := (Pr_pi fun j (α : K) => ∑ i, c φ j i * α ^ (i : ℕ) = 0).trans_le
      (prod_le_prod₀ (fun _ _ => Pr_nonneg _) fun j _ => h1 _)
    convert this
  have h4 : ∀ J : Finset (Fin (r + 1)), (∑ φ, ∏ j ∈ J, if ∀ i, c φ j i = 0 then (1 : ℝ) else 0) /
      Fintype.card (Fin (r + 1) → K) ≤ (1 / Fintype.card K) ^ #J := fun J => by
    refine le_trans (le_of_eq ?_) (Pr_space (A := KJ Λ Xb J) inf_le_left (h J))
    simp only [Pr_eq_sum, prod_boole, mem_KJ, hc, degree_sum_fin_lt, true_and]
    congr!
  refine le_trans (b := Pr fun p : (Fin (r + 1) → K) × (Fin (r + 1) → K) => ∀ f : K[X],
    f.degree < (r + 1 : ℕ) → ∑ i, Λ i ((∑ j, C (p.2 j * p.1 j ^ (i : ℕ)) * Xb j) * f) = Λ₀ f) ?_ ?_
  · refine Pr_le_equiv ⟨fun χ => (fun j => (χ j).2, fun j => (χ j).1), fun p j => (p.2 j, p.1 j),
      fun _ => rfl, fun _ => rfl⟩ fun χ hχ => ?_
    exact hχ
  rw [Pr_prod]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun α _ => h2 α) (Nat.cast_nonneg _)).trans ?_
  rw [← Pr_prod fun p : (Fin (r + 1) → K) × (Fin (r + 1) → K) =>
    ∀ j, ∑ i, c p.2 j i * p.1 j ^ (i : ℕ) = 0, ← Pr_equiv (Equiv.prodComm _ _), Pr_prod]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun φ _ => h3 φ) (Nat.cast_nonneg _)).trans ?_
  simp only [prod_add, prod_const]
  rw [sum_comm, sum_div]
  refine (sum_le_sum fun J _ => ?_).trans_eq ((sum_pow_mul_eq_add_pow (1 / Fintype.card K : ℝ) δ
    (univ : Finset (Fin (r + 1)))).trans (by
      rw [card_fin, hδ, ← add_div, Nat.cast_pred hw, add_sub_cancel]))
  rw [← Finset.sum_mul, mul_div_right_comm, card_sdiff_of_subset (subset_univ _)]
  exact mul_le_mul_of_nonneg_right (h4 J) (by positivity)

omit [Fintype K] in
/-- a union bound -/
lemma union_bound {Λ M Ch : Type} [Fintype Ch] (u : Λ → M → Dom → E) (Ev : Finset Dom → Ch → Prop)
    (anti : ∀ χ S T, T ⊆ S → Ev S χ → Ev T χ) {p : ℝ} (hp : 0 ≤ p) (hA : k + 2 * r + 1 ≤ As)
    (h : ∀ T l, #T = k + 2 * r + 1 → (¬ ∃ D, Denom k r T (u l) D) → Pr (Ev T) ≤ p) :
    Pr (fun χ => ∃ S, As ≤ #S ∧ Ev S χ ∧ ∃ l, ¬ ∃ D, Denom k r S (u l) D) ≤
      p * (#Dom).choose (k + 2 * r + 1) / (As - (r + 1)).choose (k + r) := by
  refine (Pr_count (powersetCard (k + 2 * r + 1) univ) (fun T χ => Ev T χ ∧ ∃ l,
    ¬ ∃ D, Denom k r T (u l) D) (c := (As - (r + 1)).choose (k + r)) (Nat.choose_pos (by omega))
    ?_).trans ?_
  · rintro χ ⟨S, h1, h2, l, hl⟩
    refine (Nat.choose_le_choose _ (Nat.sub_le_sub_right h1 _)).trans ((many_indep (S := S) (d := k + r)
      (ν := r + 1) (by omega) (no_denom_iff.1 hl)).trans (card_le_card fun T hT => ?_))
    simp only [mem_filter, mem_powersetCard] at hT ⊢
    exact ⟨⟨subset_univ _, by omega⟩, anti _ _ _ hT.1.1 h2, l, no_denom_iff.2 hT.2⟩
  · gcongr
    refine (sum_le_card_nsmul _ _ p fun T hT => ?_).trans_eq (by simp [mul_comm])
    by_cases hl : ∃ l, ¬ ∃ D, Denom k r T (u l) D
    · exact let ⟨l, hl⟩ := hl; (Pr_mono fun _ q => q.1).trans (h T l (mem_powersetCard.1 hT).2 hl)
    · exact (Pr_false fun _ q => hl q.2).trans_le hp

omit [Fintype K] in
lemma common_iff [Nonempty W] : CommonDenom k r (fun i (_ : Unit) => U i) T ↔ ∃ D, Denom k r T U D :=
  ⟨fun ⟨D, h⟩ => by
    choose P h using h
    obtain ⟨i⟩ := ‹Nonempty W›
    exact ⟨D, fun i => P i (), (h i).ne, (h i).degD, fun i => (h i).degP (), fun i => (h i).eq ()⟩,
  fun ⟨D, P, h⟩ => ⟨D, fun i => ⟨fun _ => P i, h.ne, h.degD, fun _ => h.degP i, fun _ => h.eq i⟩⟩⟩

variable (E)
omit [Fintype K] in
lemma basic_if [Nonempty W] {U₀ : Dom → K} {z : W → K[X]} {hyp : Prop} (hA : k + 2 * r + 1 ≤ As)
    (h : ∀ S, As ≤ #S → Consistent (k + r) U₀ U z S → EachDenom E k r (fun i (_ : Unit) => U i) S ∧
      (hyp → CommonDenom k r (fun i (_ : Unit) => U i) S)) : Basic E k r As U₀ U z hyp :=
  fun g hg S hS e => let ⟨a, b⟩ := h S hS ⟨g, hg, e⟩
    ⟨fun l => let ⟨D, P, h⟩ := a l; ⟨D, P (), h.ne, h.degD, h.degP (), h.eq ()⟩, fun hy =>
      let ⟨D, P, h⟩ := common_iff.1 (b hy); ⟨D, P, h, fun _ _ h' => h.cross h' (by omega)⟩⟩

omit [Fintype K] in
lemma rigid_common [Nonempty W] {Ch : Type} [Fintype Ch] {U₀ : Dom → K} {z : Ch → W → K[X]} {hyp : Prop}
    {p : ℝ} (hp : 0 ≤ p) (hA : k + 2 * r + 1 ≤ As) (h : ∀ T, #T = k + 2 * r + 1 →
      ¬ CommonDenom k r (fun i (_ : Unit) => U i) T → Pr (fun χ => Consistent (k + r) U₀ U (z χ) T) ≤ p) :
    Pr (fun χ => ¬ Basic E k r As U₀ U (z χ) hyp) ≤
      p * (#Dom).choose (k + 2 * r + 1) / (As - (r + 1)).choose (k + r) := by
  refine le_trans (Pr_mono fun χ => not_imp_comm.1 fun q => basic_if E hA fun S h1 h2 => ?_)
    (union_bound (fun _ : Unit => U) (fun T χ => Consistent (k + r) U₀ U (z χ) T)
      (fun _ _ _ hT ⟨g, a, b⟩ => ⟨g, a, fun x hx => b x (hT hx)⟩) hp hA
      fun T _ hT q => h T hT (mt common_iff.1 q))
  have := common_iff.2 (by_contra fun e => q ⟨S, h1, h2, (), e⟩)
  exact ⟨this.each E, fun _ => this⟩

theorem direct_uniform [Nonempty W] (hX : IsBasis Xb) (hA : k + 2 * r + 1 ≤ As) (U₀ : Dom → K)
    (U : W → Dom → B) :
    Pr (fun c : W → Fin (r + 1) → K => ¬ Basic E k r As U₀ U (fun i => ∑ j, C (c i j) * Xb j) True) ≤
      (1 / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) :=
  rigid_common E (by positivity) hA fun _ hT => one_uniform hT hX U₀

theorem direct_powers [Algebra K E] [IsScalarTower B K E] [Infinite E] (hw : 1 ≤ w) (hX : IsBasis Xb)
    (hA : k + 2 * r + 1 ≤ As) (U₀ : Dom → K) (U : Fin w → Dom → B) :
    Pr (fun χ : Fin (r + 1) → K × K => ¬ Basic E k r As U₀ U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) (IsLagrange Xb ∨ k + 3 * r ≤ As)) ≤
      (w / Fintype.card K) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1) /
        (As - (r + 1)).choose (k + r) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  by_cases hL : IsLagrange Xb
  · exact rigid_common E (by positivity) hA fun T hT h => (Pr_mono fun _ =>
      (consistent_checks hT).1).trans (one_powers hw _ _ (dim_of_lagrange hT hL h))
  refine le_trans (Pr_mono fun χ => not_imp_comm.1 fun q => basic_if E hA fun S h1 h2 => ?_)
    (union_bound (fun (l : Fin w → E) (_ : Unit) x => ∑ i, l i * algebraMap B E (U i x))
      (fun T (χ : Fin (r + 1) → K × K) => Consistent (k + r) U₀ U
        (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * Xb j) T)
      (fun _ _ _ hT ⟨g, a, b⟩ => ⟨g, a, fun x hx => b x (hT hx)⟩) (by positivity) hA
      fun T _ hT h => (Pr_mono fun _ => (consistent_checks hT).1).trans
        (one_powers hw _ _ (dim_of_each hT hX h)))
  have : EachDenom E k r (fun i (_ : Unit) => U i) S := fun l => by_contra fun e => q ⟨S, h1, h2, l, e⟩
  exact ⟨this, fun h => stepCommon_large ((h.resolve_left hL).trans h1) this⟩
end PolyMultLevels
