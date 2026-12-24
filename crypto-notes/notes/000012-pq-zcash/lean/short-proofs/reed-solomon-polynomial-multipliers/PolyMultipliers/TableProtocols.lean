import PolyMultipliers.PointBound
import PolyMultipliers.CompilerLastRound
/-! The inner protocols that end in tables, with the direct fold. -/
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B₀ B F I R J O : Type} [Field B₀] [Field B] [Field F] [Algebra B₀ B] [Algebra B₀ F]
  [Fintype I] [Fintype R] [Fintype J] {μ : ℕ}

lemma fold_coeff (y : J → F) (f : J → B₀[X]) (a : ℕ) :
    (fold y f).coeff a = ∑ j, y j * algebraMap B₀ F ((f j).coeff a) := by
  simp [fold]

/-- fractions that are not all polynomials of degree below `H` give a linear test on the weights -/
lemma exists_test {H : ℕ} {φ : J → RatFunc B₀} (hφ : ¬ ∃ f : Table B₀ J H, ∀ j, φ j = rat (f j)) :
    ∃ l : J → B₀, l ≠ 0 ∧ ∀ (y : J → F) (h : F[X]), h.degree < H → rat h = foldRat y φ →
      ∑ j, y j * algebraMap B₀ F (l j) = 0 := by
  obtain ⟨N, m, hN, hm⟩ := common_denom φ
  have hN' := hN.map (algebraMap B₀ F)
  have key : ∀ (y : J → F) (h : F[X]), rat h = foldRat y φ →
      fold y (fun j => m j /ₘ N) = h ∧ fold y (fun j => m j %ₘ N) = 0 := fun y h e => by
    rw [funext hm, foldRat_div, eq_div_iff (rat_ne hN'.ne_zero), rat, rat, ← map_mul,
      rat_inj.eq_iff, mul_comm] at e
    have e1 := congrArg (divByMonicHom (N.map (algebraMap B₀ F))) e
    have e2 := congrArg (modByMonicHom (N.map (algebraMap B₀ F))) e
    simp only [fold, C_mul', map_sum, map_smul, divByMonicHom_apply, modByMonicHom_apply,
      mul_divByMonic_cancel_left _ hN', self_mul_modByMonic hN'] at e1 e2
    simp only [fold, C_mul', map_divByMonic _ hN, map_modByMonic _ hN]
    exact ⟨e1.symm, e2.symm⟩
  by_cases h1 : ∃ j a, (m j %ₘ N).coeff a ≠ 0
  · obtain ⟨j, a, ha⟩ := h1
    exact ⟨fun j => (m j %ₘ N).coeff a, fun e => ha (congrFun e j), fun y h _ e => by
      rw [← fold_coeff, (key y h e).2, coeff_zero]⟩
  by_cases h2 : ∃ j a, H ≤ a ∧ (m j /ₘ N).coeff a ≠ 0
  · obtain ⟨j, a, hH, ha⟩ := h2
    exact ⟨fun j => (m j /ₘ N).coeff a, fun e => ha (congrFun e j), fun y h hh e => by
      rw [← fold_coeff, (key y h e).1, (degree_lt_iff_coeff_zero _ _).1 hh a hH]⟩
  push Not at h1 h2
  refine (hφ ⟨fun j => ⟨m j /ₘ N, mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 (h2 j))⟩,
    fun j => ?_⟩).elim
  have := modByMonic_add_div (m j) N
  rw [show m j %ₘ N = 0 from Polynomial.ext (h1 j), zero_add] at this
  rw [hm j, div_eq_iff (rat_ne hN.ne_zero), rat, rat, rat, ← map_mul, mul_comm, this]

/-- the fold conditions keep every admissible `h` away from `foldRat (y o) φ` -/
lemma avoid_fold {H : ℕ} {Rel : Table B₀ J H → Prop} {π : Proto O} {y : O → J → F}
    {Adm : O → Set F[X]} (h1 : S1 Rel π y Adm) (h2 : S2 B₀ π y) {φ : J → RatFunc B₀}
    (hφ : ∀ f : Table B₀ J H, (∀ j, φ j = rat (f j)) → ¬ Rel f) :
    π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) φ := by
  by_cases h : ∃ f : Table B₀ J H, ∀ j, φ j = rat (f j)
  · obtain ⟨f, hf⟩ := h
    refine (h1 f (hφ f hf)).mono fun o ho h hh e => ho ?_
    rw [funext hf, foldRat_rat] at e
    rwa [← rat_inj e]
  · obtain ⟨l, hl, h⟩ := exists_test (F := F) h
    exact (h2 l hl).mono fun o ho g _ e => ho (h _ _ (mem_degreeLT.1 g.2) e)

lemma Split.table_eq (σ : Split B₀ B I μ) {H : ℕ} {φ : R → RatFunc B} {f : Table B₀ (R × I) H} :
    σ.table H φ = some f ↔ ∀ i, φ i = rat (σ.asm fun u => f (i, u)) := by
  unfold Split.table
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun e => e ▸ h.choose_spec, fun e => funext fun j => Subtype.ext ?_⟩
    exact congrFun (σ.asm_inj (rat_inj ((h.choose_spec j.1).symm.trans (e j.1)))) j.2
  · exact ⟨fun e => (nomatch e), fun e => (h ⟨f, e⟩).elim⟩

lemma polys_eq {k : ℕ} {φ : R → RatFunc B₀} {f : Table B₀ R k} :
    polys k φ = some f ↔ ∀ i, φ i = rat (f i) := by
  unfold polys
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => funext fun j =>
      Subtype.ext (rat_inj ((h.choose_spec j).symm.trans (e j)))⟩
  · exact ⟨fun e => (nomatch e), fun e => (h ⟨f, e⟩).elim⟩

/-- apply a linear form to the coefficients -/
lemma exists_coeffs (θ : F →ₗ[B₀] B₀) (h : F[X]) : ∃ h' : B₀[X], ∀ a, h'.coeff a = θ (h.coeff a) :=
  ⟨∑ n ∈ h.support, monomial n (θ (h.coeff n)), fun a => by
    simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_support_iff]
    split_ifs with e
    · rfl
    · rw [not_not.1 e, map_zero]⟩

lemma dual_sum (θ : F →ₗ[B₀] B₀) (y : J → F) (v : J → B₀) :
    θ (∑ j, y j * algebraMap B₀ F (v j)) = ∑ j, θ (y j) * v j := by
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma rat_C_mul (c : B₀) (p : B₀[X]) : rat (C c * p) = c • rat p := by
  rw [rat, map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]

/-- if the fold of the fractions is a polynomial of degree below `H`, it is the fold of their
projections -/
lemma Projection.fold_eq {H : ℕ} (π : Projection B₀ H) {φ : J → RatFunc B₀} {y : J → F} {h : F[X]}
    (hh : h.degree < H) (e : rat h = foldRat y φ) : h = fold y fun j => (π.pr (φ j) : B₀[X]) := by
  obtain ⟨N, m, hN, hm⟩ := common_denom φ
  rw [funext hm, foldRat_div, eq_div_iff (rat_ne (hN.map _).ne_zero), rat, rat, ← map_mul,
    rat_inj.eq_iff] at e
  ext a
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff B₀]
  intro θ
  obtain ⟨h', hc⟩ := exists_coeffs θ h
  have hd : h' ∈ degreeLT B₀ H := mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun n hn => by
    rw [hc, (degree_lt_iff_coeff_zero _ _).1 hh n hn, map_zero])
  have e1 : h' * N = ∑ j, C (θ (y j)) * m j := by
    ext n
    have := congrArg (fun p => θ (p.coeff n)) e
    simp only [fold_coeff, dual_sum] at this
    simp only [coeff_mul, map_sum, coeff_map] at this
    simp only [finsetSum_coeff, coeff_C_mul, ← this]
    rw [coeff_mul]
    exact sum_congr rfl fun i _ => by
      rw [hc, mul_comm (h.coeff _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have e2 : rat h' = ∑ j, θ (y j) • φ j := by
    simp only [hm, ← smul_div_assoc, ← rat_C_mul, ← sum_div]
    rw [eq_div_iff (rat_ne hN.ne_zero), rat, rat, ← map_mul, e1, map_sum]
  have e3 := π.fix ⟨h', hd⟩
  rw [e2, map_sum] at e3
  have e4 := congrArg (fun p : degreeLT B₀ H => p.1.coeff a) e3
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, finsetSum_coeff, coeff_smul,
    smul_eq_mul] at e4
  rw [map_sub, fold_coeff, dual_sum, e4, hc, sub_self]

/-- the projection condition alone keeps every admissible `h` away from `foldRat (y o) φ` -/
lemma avoid_proj {H : ℕ} (pr : Projection B₀ H) {Rel : Table B₀ J H → Prop} {π : Proto O}
    {y : O → J → F} {Adm : O → Set F[X]} (h1 : S1 Rel π y Adm) {φ : J → RatFunc B₀}
    (hφ : ¬ Rel fun j => pr.pr (φ j)) :
    π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o → rat h.1 ≠ foldRat (y o) φ :=
  by
  refine (h1 _ hφ).mono fun _ ho h hh e => ho ?_
  rwa [← pr.fold_eq (mem_degreeLT.1 h.2) e]

lemma polyPart_div (m : B₀[X]) {N : B₀[X]} (hN : N.Monic) :
    (rat m / rat N).num /ₘ (rat m / rat N).denom = m /ₘ N := by
  set φ := rat m / rat N with hφ
  obtain ⟨q, hq⟩ : φ.denom ∣ N := (φ.denom_dvd hN.ne_zero).2 ⟨m, hφ⟩
  have hq0 : q ≠ 0 := fun e => hN.ne_zero (by rw [hq, e, mul_zero])
  have hm : m = φ.num * q := by
    have := (RatFunc.num_mul_eq_mul_denom_iff hN.ne_zero).2 hφ
    rw [hq, mul_comm φ.denom, ← mul_assoc] at this
    exact (mul_right_cancel₀ φ.denom_ne_zero this).symm
  refine (div_modByMonic_unique _ (φ.num %ₘ φ.denom * q) hN ⟨?_, ?_⟩).1.symm
  · conv_rhs => rw [hm, ← modByMonic_add_div φ.num φ.denom]
    conv_lhs => rw [hq]
    ring
  · conv_rhs => rw [hq]
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right (degree_ne_bot.2 hq0) (degree_modByMonic_lt _ φ.monic_denom)

/-- the polynomial part, cut at degree `H` -/
theorem projection_at_infinity (B₀ : Type) [Field B₀] (H : ℕ) : ∃ π : Projection B₀ H,
    ∀ φ, (π.pr φ : B₀[X]) = (φ.num /ₘ φ.denom) %ₘ X ^ H := by
  have hd : ∀ p : B₀[X], p %ₘ X ^ H ∈ degreeLT B₀ H := fun p => mem_degreeLT.2 (by
    simpa using degree_modByMonic_lt p (monic_X_pow H))
  refine ⟨⟨⟨⟨fun φ => ⟨_, hd (φ.num /ₘ φ.denom)⟩, fun φ φ' => Subtype.ext ?_⟩,
    fun c φ => Subtype.ext ?_⟩, fun f => Subtype.ext ?_⟩, fun _ => rfl⟩
  · obtain ⟨N, m, hN, hm⟩ := common_denom ![φ, φ']
    have e : φ = rat (m 0) / rat N := hm 0
    have e' : φ' = rat (m 1) / rat N := hm 1
    rw [e, e', ← add_div, rat, rat, ← map_add]
    simp only [Submodule.coe_add, polyPart_div _ hN, add_divByMonic, add_modByMonic]
  · have e : c • φ = rat (C c * φ.num) / rat φ.denom := by
      rw [rat_C_mul, smul_div_assoc, φ.num_div_denom]
    rw [e]
    simp only [polyPart_div _ φ.monic_denom, C_mul', smul_divByMonic, smul_modByMonic,
      RingHom.id_apply, Submodule.coe_smul]
  · have := mem_degreeLT.1 f.2
    simpa [modByMonic_eq_self_iff (monic_X_pow H)]

lemma Split.asmRat_cmpRat [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) (φ : RatFunc B) :
    σ.asmRat (σ.cmpRat φ) = φ := Function.rightInverse_invFun σ.asmRat_surj φ

section
variable [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H r d Θ : ℕ} (hH : 0 < H)
  {π : Proto O} {y : O → R × I → F} {Adm : O → Set F[X]} {Z : Finset F} {Φ : O → F → B[X] → F}
  {Mu : O → F → R → B[X]} (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ))
  (hΘ : μ * H + d + r - 1 ≤ Θ)
include hH hR hΘ

theorem second_core {Wit : Type} {ω : (R → RatFunc B) → Option Wit} {Rel : Wit → Prop}
    (hav : ∀ φ, (¬ ∃ w ∈ ω φ, Rel w) → π.RBR fun o => ∀ h : degreeLT F H, h.1 ∈ Adm o →
      rat h.1 ≠ foldRat (y o) fun j => σ.cmpRat (φ j.1) j.2) :
    SoundForFractions (μ * H) r Θ ω Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) := by
  rintro φ ⟨D, P, hD, hr, hP⟩ hw
  refine (Proto.rbr_bind _ _).2 ((hav φ hw).mono fun o ho h => ?_)
  by_cases hh : h.1 ∈ Adm o
  swap
  · exact Proto.rbr_coin_of_forall fun ζ g₂ => Or.inl fun a => hh a.1
  obtain ⟨bad, b1, b2⟩ := second_sound σ hD hr (fun i => (hP i).1)
    (φ := fun j => σ.cmpRat (φ j.1) j.2) (fun i => (hP i).2.symm.trans (σ.asmRat_cmpRat _).symm)
    (y o) (mem_degreeLT.1 h.2) (ho h hh)
  refine ⟨fun ζ => ζ.1 ∈ bad, ?_, fun ζ hζ g₂ => ?_⟩
  · rw [Pr_mem, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    gcongr
    exact (card_le_card inter_subset_right).trans b1
  · refine or_iff_not_imp_left.2 fun hok => ⟨_, rfl, (wt_linEq (Nat.mul_pos σ.pos hH)
      (mem_degreeLT.1 g₂.2) (hR o ζ ζ.2).deg).trans hΘ, ?_⟩
    rw [atFracs_linEq, sub_ne_zero]
    simp only [subst_X_self, fun i => (hP i).2]
    exact b2 ζ hζ _ _ _ (hR o ζ ζ.2) _ (not_not.1 hok).2

theorem second_fractions {Rel : Table B₀ (R × I) H → Prop} (h1 : S1 Rel π y Adm) (h2 : S2 B₀ π y) :
    SoundForFractions (μ * H) r Θ (σ.table H) Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) :=
  second_core σ hH hR hΘ fun φ hw => avoid_fold h1 h2 fun f hf hrel =>
    hw ⟨f, σ.table_eq.2 fun i => by
      rw [← σ.asmRat_cmpRat (φ i), ← σ.asmRat_rat]; congr 1; funext u; exact hf (i, u), hrel⟩

theorem second_projected (pr : Projection B₀ H) {Rel : Table B₀ (R × I) H → Prop}
    (h1 : S1 Rel π y Adm) :
    SoundForFractions (μ * H) r Θ (fun φ => some fun j => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      (second π Adm H ((H + Module.finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + d) Φ Mu) :=
  second_core σ hH hR hΘ fun _ hw => avoid_proj pr h1 fun hrel => hw ⟨_, rfl, hrel⟩
end

section
variable {k r Θ : ℕ} (hk : 0 < k) (hΘ : k + r - 1 ≤ Θ) {π : Proto O} {y : O → R → F}
  {Adm : O → Set F[X]}
include hk hΘ

theorem direct_core {Wit : Type} {ω : (R → RatFunc B₀) → Option Wit} {Rel : Wit → Prop}
    (hav : ∀ φ, (¬ ∃ w ∈ ω φ, Rel w) → π.RBR fun o => ∀ h : degreeLT F k, h.1 ∈ Adm o →
      rat h.1 ≠ foldRat (y o) φ) : SoundForFractions k r Θ ω Rel (direct π y Adm k) := by
  intro φ _ hw
  refine (Proto.rbr_bind _ _).2 ((hav φ hw).mono fun o ho h => ?_)
  refine or_iff_not_imp_left.2 fun hok => ⟨_, rfl, (wt_linEq (d := 0) hk
    (mem_degreeLT.1 h.2) (by simp)).trans hΘ, ?_⟩
  rw [atFracs_linEq, sub_ne_zero]
  exact ho h (not_not.1 hok)

theorem direct_fractions {Rel : Table B₀ R k → Prop} (h1 : S1 Rel π y Adm) (h2 : S2 B₀ π y) :
    SoundForFractions k r Θ (polys k) Rel (direct π y Adm k) :=
  direct_core hk hΘ fun _ hw => avoid_fold h1 h2 fun f hf hrel => hw ⟨f, polys_eq.2 hf, hrel⟩

theorem direct_projected (pr : Projection B₀ k) {Rel : Table B₀ R k → Prop} (h1 : S1 Rel π y Adm) :
    SoundForFractions k r Θ (fun φ => some fun i => pr.pr (φ i)) Rel (direct π y Adm k) :=
  direct_core hk hΘ fun _ hw => avoid_proj pr h1 fun hrel => hw ⟨_, rfl, hrel⟩
end

variable {Dom : Finset B}
theorem second_inner_complete (σ : Split B₀ B I μ) {H d : ℕ} {π : Proto O} {y : O → R × I → F}
    {Adm : O → Set F[X]} {εζ : ℝ≥0} {Z : Finset F} {Φ : O → F → B[X] → F} {Mu : O → F → R → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o ζ) (Mu o ζ)) (f : Table B₀ (R × I) H)
    (hπ : π.Complete fun o => fold (y o) (fun j => (f j : B₀[X])) ∈ Adm o) :
    (second π Adm H εζ Z (μ * H + d) Φ Mu).Complete fun o => o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom,
      atPoint E x (fun i => ev (σ.asm fun u => f (i, u)) x) = 0 := by
  have hf := fun j => mem_degreeLT.1 (f j).2
  refine (Proto.complete_bind _ _).2 (hπ.mono fun o ho => ⟨⟨_, mem_degreeLT.2 (fold_deg (y o) hf)⟩,
    fun ζ => ⟨⟨∑ i, Mu o ζ i * σ.asm fun u => f (i, u), mem_degreeLT.2 (deg_sum_lt _ fun i _ =>
      deg_mul_lt ((hR o ζ ζ.2).deg i) (σ.asm_deg fun u => hf _) le_rfl)⟩,
      ⟨ho, (hR o ζ ζ.2).apply_asm fun j => f j⟩, ?_⟩⟩)
  rintro E rfl x
  simp [atPoint_linEq, ev_sum]
end PolyMultLevels
