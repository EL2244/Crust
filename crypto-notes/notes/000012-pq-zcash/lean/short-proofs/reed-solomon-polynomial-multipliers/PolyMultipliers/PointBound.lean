import PolyMultipliers.FractionSubstitution
/-! A general form of the point bound, its realisations, the bound itself, and how many points a false claim can pass. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B F I R J : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ : ℕ}

lemma fold_deg (y : J → F) {f : J → B₀[X]} {H : ℕ} (h : ∀ j, (f j).degree < H) :
    (fold y f).degree < H :=
  deg_sum_lt _ fun j _ => deg_mul_lt (d := 0) (by simp) (by rw [degree_map]; exact h j) le_rfl

lemma fold_eval (y : J → F) (f : J → B₀[X]) (ζ : F) :
    (fold y f).eval ζ = ∑ j, y j * aeval ζ (f j) := by
  simp [fold, eval_finsetSum, eval_map_algebraMap]

lemma foldRat_div (y : J → F) (m : J → B₀[X]) (N : B₀[X]) :
    foldRat y (fun j => rat (m j) / rat N) = rat (fold y m) / rat (N.map (algebraMap B₀ F)) := by
  simp only [foldRat, subst_X_div, fold]
  simp only [rat, map_sum, map_mul, sum_div, mul_div_assoc]

lemma foldRat_rat (y : J → F) (f : J → B₀[X]) : foldRat y (fun j => rat (f j)) = rat (fold y f) := by
  simpa using foldRat_div y f 1

variable {σ : Split B₀ B I μ} {ζ : F} {y : R × I → F} {d : ℕ} {Φ : B[X] → F} {Mu : R → B[X]}

lemma Split.asmRat_rat (σ : Split B₀ B I μ) (f : I → B₀[X]) :
    σ.asmRat (fun u => rat (f u)) = rat (σ.asm f) := by
  simpa using σ.asmRat_div f 1

lemma Realises.sum (h : Realises σ ζ y d Φ Mu) {ι : Type} (t : Finset ι) (p : ι → B[X]) :
    Φ (∑ i ∈ t, p i) = ∑ i ∈ t, Φ (p i) := map_sum (AddMonoidHom.mk' Φ h.add) p t

lemma Realises.mul_asm (h : Realises σ ζ y d Φ Mu) (M : B[X]) (f : I → B₀[X]) :
    Φ (M * σ.asm f) = ∑ u, Φ (M * σ.b u) * aeval ζ (f u) := by
  rw [Split.asm, mul_sum, h.sum]
  exact sum_congr rfl fun u _ => by rw [mul_comm (Φ _), ← h.semi]; congr 1; ring

lemma Realises.eq_cmp (h : Realises σ ζ y d Φ Mu) (p : B[X]) :
    Φ p = ∑ u, Φ (σ.b u) * aeval ζ (σ.cmp p u) := by
  simpa [σ.asm_cmp] using h.mul_asm 1 (σ.cmp p)

lemma Realises.apply_asm (h : Realises σ ζ y d Φ Mu) (f : R × I → B₀[X]) :
    Φ (∑ i, Mu i * σ.asm fun u => f (i, u)) = (fold y f).eval ζ := by
  simp only [h.sum, h.mul_asm, h.weight, fold_eval, Fintype.sum_prod_type]

lemma rat_eq_iff {E : Type} [Field E] {D g : E[X]} (hD : D ≠ 0) (Mu P : R → E[X]) :
    rat g = ∑ i, rat (Mu i) * (rat (P i) / rat D) ↔ D * g = ∑ i, Mu i * P i := by
  simp only [← mul_div_assoc, ← sum_div]
  rw [eq_div_iff (rat_ne hD), ← rat_inj.eq_iff, mul_comm D]
  simp only [rat, map_sum, map_mul]

theorem second_sound [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H r : ℕ} {D : B[X]}
    {P : R → B[X]} (hD : D ≠ 0) (hr : D.natDegree ≤ r) (hP : ∀ i, (P i).degree < (μ * H + r : ℕ))
    {φ : R × I → RatFunc B₀} (hφ : ∀ i, rat (P i) / rat D = σ.asmRat fun u => φ (i, u))
    (y : R × I → F) {h : F[X]} (hh : h.degree < H) (hne : rat h ≠ foldRat y φ) :
    ∃ bad : Finset F, #bad ≤ H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ ∉ bad, ∀ d Φ Mu,
      Realises σ ζ y d Φ Mu → ∀ g₂, Φ g₂ = h.eval ζ →
        rat g₂ ≠ ∑ i, rat (Mu i) * (rat (P i) / rat D) := by
  obtain ⟨N, D', hN, hd, e, h1, h2⟩ := σ.components hD hr
  let m : R × I → B₀[X] := fun j => σ.cmp (D' * P j.1) j.2
  have eφ : φ = fun j => rat (m j) / rat N :=
    funext fun j => congrFun (σ.asmRat_inj ((hφ j.1).symm.trans (h1 _))) j.2
  have hN' := (hN.map (algebraMap B₀ F)).ne_zero
  have hΔ : N.map (algebraMap B₀ F) * h - fold y m ≠ 0 := fun e0 => hne (by
    rw [eφ, foldRat_div, eq_div_iff (rat_ne hN'), ← sub_eq_zero.1 e0, mul_comm, rat, rat, rat, map_mul])
  have hdeg : (N.map (algebraMap B₀ F) * h - fold y m).degree < (H + Module.finrank B₀ B * r : ℕ) :=
    deg_sub_lt (deg_mul_lt (by rwa [natDegree_map]) hh le_rfl) (fold_deg y fun j => h2 H _ (hP _) _)
  refine ⟨(N.map (algebraMap B₀ F) * h - fold y m).roots.toFinset, ?_, ?_⟩
  · have := ((deg_lt_iff _ _).1 hdeg).resolve_left hΔ
    exact ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (by omega)
  intro ζ hζ d Φ Mu hR g₂ hg hg2
  rw [rat_eq_iff hD] at hg2
  apply hζ
  rw [Multiset.mem_toFinset, mem_roots hΔ, IsRoot, eval_sub, eval_mul, eval_map_algebraMap, ← hg,
    ← hR.semi, ← hR.apply_asm, ← e, mul_comm D, mul_assoc, hg2, mul_sum, sub_eq_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show (fun u => m (i, u)) = σ.cmp (D' * P i) from rfl, σ.asm_cmp]
  ring

variable {Dom : Finset B}
theorem passing_lt {k r d : ℕ} {S : Finset Dom} {U : R → Dom → B} {D g₂ : B[X]} {P Mu : R → B[X]}
    (hF : Frac k r S U D P) (hM : ∀ i, (Mu i).natDegree ≤ d) (hg : g₂.degree < (k + d : ℕ))
    (hne : rat g₂ ≠ ∑ i, rat (Mu i) * (rat (P i) / rat D)) : #(passing S U Mu g₂) < k + d + r := by
  by_contra hc
  apply hne
  rw [rat_eq_iff hF.ne, ← sub_eq_zero]
  refine eq_zero_of_ev (S := passing S U Mu g₂) (deg_sub_lt (deg_mul_lt hF.degD hg (by omega))
    (deg_sum_lt _ fun i _ => deg_mul_lt (hM i) (hF.degP i) (by omega))) fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  simp only [ev_sub, ev_mul, ev_sum, h2, ← hF.eq _ x h1, mul_sum, sub_eq_zero]
  exact sum_congr rfl fun i _ => by ring

theorem second_complete (h : Realises σ ζ y d Φ Mu) {H : ℕ} {f : R → B[X]}
    (hf : ∀ i, (f i).degree < (μ * H : ℕ)) (S : Finset Dom) :
    (fold y fun j => σ.cmp (f j.1) j.2).degree < H ∧ (∑ i, Mu i * f i).degree < (μ * H + d : ℕ) ∧
      Φ (∑ i, Mu i * f i) = (fold y fun j => σ.cmp (f j.1) j.2).eval ζ ∧
      passing S (fun i => ev (f i)) Mu (∑ i, Mu i * f i) = S := by
  refine ⟨fold_deg y fun j => σ.cmp_deg (hf _) _,
    deg_sum_lt _ fun i _ => deg_mul_lt (h.deg i) (hf i) le_rfl, ?_, filter_true_of_mem fun x _ => ?_⟩
  · rw [← h.apply_asm]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show (fun u => σ.cmp (f (i, u).1) (i, u).2) = σ.cmp (f i)
      from rfl, σ.asm_cmp]
  · simp [ev_sum]

/-! ### realisations -/
lemma rep_spec [FiniteDimensional B₀ F] (hζ : IsGenerator B₀ ζ) (y : F) :
    (rep B₀ ζ y).degree < Module.finrank B₀ F ∧ aeval ζ (rep B₀ ζ y) = y := by
  refine Classical.epsilon_spec
    (p := fun q : B₀[X] => q.degree < Module.finrank B₀ F ∧ aeval ζ q = y) ?_
  have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite B₀ ζ)
  have h2 : y ∈ Algebra.adjoin B₀ {ζ} := by rw [← h1, hζ]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨p, rfl⟩ := h2
  have hm := minpoly.monic (IsIntegral.of_finite B₀ ζ)
  refine ⟨p %ₘ minpoly B₀ ζ, (degree_modByMonic_lt p hm).trans_le (minpoly.degree_le _), ?_⟩
  exact minpoly.aeval_modByMonic_minpoly p ζ

lemma rep_unique [FiniteDimensional B₀ F] (hζ : IsGenerator B₀ ζ) {q : B₀[X]}
    (hq : q.degree < Module.finrank B₀ F) : rep B₀ ζ (aeval ζ q) = q := by
  obtain ⟨h1, h2⟩ := rep_spec hζ (aeval ζ q)
  by_contra hne
  have := minpoly.degree_le_of_ne_zero B₀ ζ (sub_ne_zero.2 hne) (by rw [map_sub, h2, sub_self])
  rw [(Field.primitive_element_iff_minpoly_degree_eq B₀ ζ).1 hζ] at this
  exact absurd (deg_sub_lt h1 hq) (not_lt.2 this)

lemma natDegree_le_pred {E : Type} [Field E] {p : E[X]} {n : ℕ} (h : p.degree < n) :
    p.natDegree ≤ n - 1 := by
  rcases (deg_lt_iff _ _).1 h with rfl | h
  · simp
  · omega

theorem realises_product [FiniteDimensional B₀ F] (σ : Split B₀ B I μ) (hζ : IsGenerator B₀ ζ)
    (v : R → F) (κ : I → F) :
    Realises σ ζ (fun j => v j.1 * κ j.2) ((Module.finrank B₀ F - 1) * μ)
      (fun p => ∑ u, κ u * aeval ζ (σ.cmp p u)) (fun i => aeval σ.sg (rep B₀ ζ (v i))) := by
  have hs : ∀ (q : B₀[X]) p, ∑ u, κ u * aeval ζ (σ.cmp (aeval σ.sg q * p) u) =
      aeval ζ q * ∑ u, κ u * aeval ζ (σ.cmp p u) := fun q p => by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨l, hl⟩ := σ.cmp_eq u
    rw [hl, hl, σ.lamOf_semi, map_mul]; ring
  refine ⟨fun p p' => ?_, hs, fun i => ?_, fun i u => ?_⟩
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨l, hl⟩ := σ.cmp_eq u
    rw [hl, hl, hl, σ.lamOf_add, map_add, mul_add]
  · rw [natDegree_aeval, σ.deg]
    exact Nat.mul_le_mul_right _ (natDegree_le_pred (rep_spec hζ _).1)
  · have : (σ.b u : B[X]) = σ.asm (Pi.single u 1) := by
      simp [Split.asm, Pi.single_apply, apply_ite (aeval σ.sg)]
    rw [hs, (rep_spec hζ _).2, this, σ.cmp_asm]
    simp [Pi.single_apply, apply_ite (aeval ζ)]

lemma Split.lam_eq (σ : Split B₀ B I μ) (τ : B →ₗ[B₀] B₀) :
    σ.lam τ = σ.lamOf (τ.comp ((lcoeff B (μ - 1)).restrictScalars B₀)) := rfl

theorem realises_dual [FiniteDimensional B₀ F] (σ : Split B₀ B I μ) (hζ : IsGenerator B₀ ζ)
    {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs) (y : R × I → F) :
    Realises σ ζ y (Module.finrank B₀ F * μ - 1) (fun p => aeval ζ (σ.lam τ p))
      (σ.multiplier bs y ζ) := by
  refine ⟨fun p p' => ?_, fun q p => ?_, fun i => ?_, fun i u => ?_⟩
  · rw [σ.lam_eq, σ.lamOf_add, map_add]
  · rw [σ.lam_eq, σ.lamOf_semi, map_mul]
  · rw [mul_comm]
    exact natDegree_le_pred (deg_sum_lt _ fun u _ => σ.mul_aeval_deg (hb.1 u) (rep_spec hζ _).1)
  · have : ∀ v, σ.lam τ (bs v * aeval σ.sg (rep B₀ ζ (y (i, v))) * σ.b u) =
        rep B₀ ζ (y (i, v)) * if v = u then 1 else 0 := fun v => by
      rw [← hb.2, σ.lam_eq, ← σ.lamOf_semi]; congr 1; ring
    rw [Split.multiplier, sum_mul, σ.lam_eq, σ.lamOf_sum, ← σ.lam_eq]
    simp [this, (rep_spec hζ _).2]

theorem realises_mask [FiniteDimensional B₀ F] (h : Realises σ ζ y d Φ Mu)
    (hd : d ≤ Module.finrank B₀ F * μ) (R' : Type) [Fintype R'] :
    Realises (R := R ⊕ R') σ ζ (fun j => Sum.elim (fun i => y (i, j.2)) (fun _ => 0) j.1)
      (Module.finrank B₀ F * μ) Φ (Sum.elim Mu fun _ => aeval σ.sg (minpoly B₀ ζ)) := by
  refine ⟨h.add, h.semi, ?_, ?_⟩
  · rintro (i | i)
    · exact (h.deg i).trans hd
    · rw [Sum.elim_inr, natDegree_aeval, σ.deg]
      exact Nat.mul_le_mul_right _ (minpoly.natDegree_le _)
  · rintro (i | i) u
    · exact h.weight i u
    · simp [h.semi]

theorem exists_dual (σ : Split B₀ B I μ) {τ : B →ₗ[B₀] B₀} (hτ : τ ≠ 0) : ∃ bs, σ.IsDual τ bs := by
  set l := τ.comp ((lcoeff B (μ - 1)).restrictScalars B₀) with hl
  have hμ := σ.pos
  have low : ∀ p : degreeLT B μ, ∀ v, σ.lam τ (p * σ.b v) = C (l ((p * σ.b v) %ₘ σ.sg)) := by
    intro p v
    have hd : ((p * σ.b v : B[X]) /ₘ σ.sg).degree < (μ - 1 : ℕ) :=
      σ.div_deg (deg_mul_lt (natDegree_le_pred (mem_degreeLT.1 p.2)) (σ.b_deg v) le_rfl)
    conv_lhs => rw [← modByMonic_add_div (p * σ.b v : B[X]) σ.sg]
    rw [σ.lam_eq, σ.lamOf_add, σ.lamOf_sg, σ.lamOf_low _ (σ.mod_deg _),
      σ.lamOf_low _ (deg_lt_mono hd (by omega))]
    simp [hl, coeff_eq_zero_of_degree_lt hd]
  let Ψ : degreeLT B μ →ₗ[B₀] (I → B₀) := LinearMap.pi fun v =>
    l ∘ₗ ((modByMonicHom σ.sg ∘ₗ LinearMap.mulRight B (σ.b v : B[X]) ∘ₗ
      (degreeLT B μ).subtype).restrictScalars B₀)
  have hΨ : ∀ p v, Ψ p v = l ((p * σ.b v) %ₘ σ.sg) := fun _ _ => rfl
  have := Module.Finite.of_basis σ.b
  have inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    have hp0 : (p : B[X]) ≠ 0 := fun e => hne (Subtype.ext e)
    have hz : ∀ q, σ.lam τ (p * q) = 0 := fun q => by
      rw [← σ.asm_cmp q, σ.lam_eq, σ.lamOf_asm, ← σ.lam_eq]
      simp [low, ← hΨ, hp]
    obtain ⟨a, ha⟩ : ∃ a, τ a ≠ 0 := by
      by_contra h
      push Not at h
      exact hτ (LinearMap.ext h)
    have hd := ((deg_lt_iff _ _).1 (mem_degreeLT.1 p.2)).resolve_left hp0
    obtain ⟨e, he⟩ : ∃ e, μ - 1 = p.1.natDegree + e := ⟨μ - 1 - p.1.natDegree, by omega⟩
    have h1 := hz (monomial e (a / p.1.leadingCoeff))
    rw [σ.lam_eq, σ.lamOf_low _ (deg_mul_lt (n := e + 1) le_rfl
      ((degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_self e)) (by omega)),
      C_eq_zero] at h1
    apply ha
    rw [← h1]
    change _ = τ (coeff _ (μ - 1))
    rw [he, coeff_mul_monomial, coeff_natDegree, mul_div_cancel₀ _ (leadingCoeff_ne_zero.2 hp0)]
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_eq_card_basis σ.b, Module.finrank_fintype_fun_eq_card])).1 inj
  choose bs hbs using fun u => surj (Pi.single u 1)
  refine ⟨fun u => bs u, fun u => mem_degreeLT.1 (bs u).2, fun u v => ?_⟩
  rw [low, ← hΨ, hbs]
  simp [Pi.single_apply, apply_ite C, eq_comm]

/-- the point bound for any realisation -/
theorem second_points [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H r : ℕ} {S : Finset Dom}
    {U : R → Dom → B} {D : B[X]} {P : R → B[X]} (hF : Frac (μ * H) r S U D P)
    {φ : R × I → RatFunc B₀} (hφ : ∀ i, rat (P i) / rat D = σ.asmRat fun u => φ (i, u))
    (y : R × I → F) {h : F[X]} (hh : h.degree < H) (hne : rat h ≠ foldRat y φ) :
    ∃ bad : Finset F, #bad ≤ H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ ∉ bad, ∀ d Φ Mu,
      Realises σ ζ y d Φ Mu → ∀ g₂ : B[X], g₂.degree < (μ * H + d : ℕ) → Φ g₂ = h.eval ζ →
        #(passing S U Mu g₂) < μ * H + d + r := by
  obtain ⟨bad, h1, h2⟩ := second_sound σ hF.ne hF.degD hF.degP hφ y hh hne
  exact ⟨bad, h1, fun ζ hζ d Φ Mu hR g₂ hg hc => passing_lt hF hR.deg hg (h2 ζ hζ d Φ Mu hR g₂ hc)⟩

lemma padded_degree_eq [FiniteDimensional B₀ F] (σ : Split B₀ B I μ) (k : ℕ) :
    k + Module.finrank B₀ F * μ - 1 = k + (Module.finrank B₀ F * μ - 1) := by
  have := Nat.mul_pos (Module.finrank_pos (R := B₀) (M := F)) σ.pos
  omega

theorem second_points_dual [FiniteDimensional B₀ B] [FiniteDimensional B₀ F] (σ : Split B₀ B I μ)
    {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs) {H r : ℕ} {S : Finset Dom}
    {U : R → Dom → B} {D : B[X]} {P : R → B[X]} (hF : Frac (μ * H) r S U D P)
    {φ : R × I → RatFunc B₀} (hφ : ∀ i, rat (P i) / rat D = σ.asmRat fun u => φ (i, u))
    (y : R × I → F) {h : F[X]} (hh : h.degree < H) (hne : rat h ≠ foldRat y φ) :
    ∃ bad : Finset F, #bad ≤ H + Module.finrank B₀ B * r - 1 ∧ ∀ ζ ∉ bad, IsGenerator B₀ ζ →
      ∀ g₂ : B[X], g₂.degree < (μ * H + Module.finrank B₀ F * μ - 1 : ℕ) →
        aeval ζ (σ.lam τ g₂) = h.eval ζ →
        #(passing S U (σ.multiplier bs y ζ) g₂) < (μ * H + Module.finrank B₀ F * μ - 1) + r := by
  obtain ⟨bad, h1, h2⟩ := second_points σ hF hφ y hh hne
  rw [padded_degree_eq σ]
  exact ⟨bad, h1, fun ζ hζ hg => h2 ζ hζ _ _ _ (realises_dual σ hg hb y)⟩

theorem second_complete_dual [FiniteDimensional B₀ F] (σ : Split B₀ B I μ)
    {τ : B →ₗ[B₀] B₀} {bs : I → B[X]} (hb : σ.IsDual τ bs) (hζ : IsGenerator B₀ ζ) (y : R × I → F)
    {H : ℕ} {f : R → B[X]} (hf : ∀ i, (f i).degree < (μ * H : ℕ)) (S : Finset Dom) :
    (fold y fun j => σ.cmp (f j.1) j.2).degree < H ∧
      (∑ i, σ.multiplier bs y ζ i * f i).degree < (μ * H + Module.finrank B₀ F * μ - 1 : ℕ) ∧
      aeval ζ (σ.lam τ (∑ i, σ.multiplier bs y ζ i * f i)) =
        (fold y fun j => σ.cmp (f j.1) j.2).eval ζ ∧
      passing S (fun i => ev (f i)) (σ.multiplier bs y ζ) (∑ i, σ.multiplier bs y ζ i * f i) = S := by
  rw [padded_degree_eq σ]
  exact second_complete (realises_dual σ hζ hb y) hf S
end PolyMultLevels
