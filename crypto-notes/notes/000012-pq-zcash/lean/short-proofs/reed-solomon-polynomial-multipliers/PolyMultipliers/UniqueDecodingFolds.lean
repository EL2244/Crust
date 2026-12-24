import PolyMultipliers.CompilerAssembly
/-! Unique decoding, the direct fold from the existence of a denominator for each combination alone, and the folding rounds. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {B E M : Type} [Field B] [Field E] [Algebra B E] {Dom : Finset B} {k r : ℕ} {S : Finset Dom}

lemma zeros_le {D : E[X]} (hD : D ≠ 0) (S : Finset Dom) : #{x ∈ S | ev D x = 0} ≤ D.natDegree := by
  by_contra h
  exact hD (eq_zero_of_ev ((deg_lt_iff _ _).2 (Or.inr (not_le.1 h))) fun x hx => (mem_filter.1 hx).2)

/-- a polynomial that vanishes on `S` off a small set is zero -/
lemma eq_zero_off {P : E[X]} {n : ℕ} (hP : P.degree < n) {T : Finset Dom} (hT : #T + n ≤ #S)
    (h : ∀ x ∈ S, x ∉ T → ev P x = 0) : P = 0 :=
  eq_zero_of_ev (S := S \ T) (deg_lt_mono hP (by have := le_card_sdiff T S; omega))
    fun x hx => h x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2

variable {V : M → Dom → E} {f : M → E[X]}
lemma Frac.errors_le {D : E[X]} (h : Frac k r S V D fun c => D * f c) :
    #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r := by
  refine le_trans (card_le_card fun x hx => ?_) ((zeros_le h.ne S).trans h.degD)
  obtain ⟨h1, c, hc⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨h1, by_contra fun h0 => hc ?_⟩
  have := h.eq c x h1
  rw [ev_mul] at this
  exact (mul_left_cancel₀ h0 this).symm

lemma Frac.eq_mul {D : E[X]} {P : M → E[X]} (h : Frac k r S V D P) (hf : ∀ c, (f c).degree < k)
    (he : #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} + (k + r) ≤ #S) : P = fun c => D * f c := by
  funext c
  rw [← sub_eq_zero]
  refine eq_zero_off (deg_sub_lt (h.degP c) (deg_mul_lt h.degD (hf c) le_rfl)) he fun x hx hT => ?_
  have : ev (f c) x = V c x := by_contra fun e => hT (mem_filter.2 ⟨hx, c, e⟩)
  rw [ev_sub, ev_mul, this, h.eq c x hx, sub_self]

lemma frac_of_errors (hf : ∀ c, (f c).degree < k) (he : #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r) :
    ∃ D, Frac k r S V D fun c => D * f c := by
  set T := {x ∈ S | ∃ c, ev (f c) x ≠ V c x}
  have hd : (∏ x ∈ T, (X - C (algebraMap B E x))).natDegree ≤ r := by
    rwa [natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨∏ x ∈ T, (X - C (algebraMap B E x)), (monic_prod_X_sub_C _ _).ne_zero, hd,
    fun c => deg_mul_lt hd (hf c) le_rfl, fun c x hx => ?_⟩
  rw [ev_mul]
  by_cases e : ev (f c) x = V c x
  · rw [e]
  · rw [ev_prod, prod_eq_zero (mem_filter.2 ⟨hx, c, e⟩) (by simp [ev_X]), zero_mul, zero_mul]

theorem berlekamp_welch (hS : k + 2 * r ≤ #S) (hf : ∀ c, (f c).degree < k)
    (he : #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r) :
    (∃ D, Denom k r S V D) ∧ ∀ D P, Frac k r S V D P → ∀ c, P c = D * f c :=
  ⟨(frac_of_errors hf he).imp fun _ h => ⟨_, h⟩, fun _ _ h => congrFun (h.eq_mul hf (by omega))⟩

theorem Frac.agree_of_poly {D : E[X]} {P : M → E[X]} (h : Frac k r S V D P)
    (hf : ∀ c, rat (P c) / rat D = rat (f c)) : #{x ∈ S | ∃ c, ev (f c) x ≠ V c x} ≤ r := by
  have : P = fun c => D * f c := funext fun c => rat_inj (by
    rw [(div_eq_iff (rat_ne h.ne)).1 (hf c), rat, rat, rat, map_mul, mul_comm])
  exact (this ▸ h).errors_le

/-- apply a linear form to the coefficients -/
lemma exists_coeff_map (θ : E →ₗ[B] B) {h : E[X]} (hk : h.degree < k) :
    ∃ h' : B[X], h'.degree < k ∧ ∀ x : Dom, ev h' x = θ (ev h x) := by
  refine ⟨∑ n ∈ h.support, monomial n (θ (h.coeff n)), deg_sum_lt _ fun n hn =>
    (degree_monomial_le _ _).trans_lt ((le_degree_of_ne_zero (mem_support_iff.1 hn)).trans_lt hk),
    fun x => ?_⟩
  rw [ev_sum, ev, eval_eq_sum, Polynomial.sum, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [ev, eval_monomial, ← map_pow, ← map_pow, mul_comm (h.coeff n), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]
  rfl
end

variable {B F Ω R : Type} [Field B] [Field F] [Field Ω] [Algebra B F] [Algebra F Ω] [Algebra B Ω]
  [IsScalarTower B F Ω] [Fintype R] {Dom : Finset B} {k r As : ℕ} {S : Finset Dom} {U : R → Dom → B}

lemma decode_eq (hS : k + 2 * r ≤ #S) {f : Table B R k} :
    decode k r U S = some f ↔ ∀ i, #{x ∈ S | ev (f i : B[X]) x ≠ U i x} ≤ r := by
  unfold decode
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun e => e ▸ h.choose_spec, fun e => funext fun i => Subtype.ext ?_⟩
    have h1 := h.choose_spec i
    have h2 := e i
    rw [← sub_eq_zero]
    refine eq_zero_off (S := S) (deg_sub_lt (mem_degreeLT.1 (h.choose i).2) (mem_degreeLT.1 (f i).2))
      (le_trans (Nat.add_le_add_right ((card_union_le _ _).trans (add_le_add h1 h2)) k) (by omega))
      fun x hx hT => ?_
    simp only [mem_union, mem_filter, hx, true_and, not_or, not_not] at hT
    rw [ev_sub, hT.1, hT.2, sub_self]
  · exact ⟨fun e => (nomatch e), fun e => (h ⟨f, e⟩).elim⟩

/-- If every combination has a denominator, then either the rows decode and every close fold is the
fold of the decoded rows, or the weights of all close folds lie in one hyperplane over `B`. -/
theorem close_dichotomy (hA : k + 2 * r ≤ As)
    (hD : ∀ a : R → Ω, ∃ D, Denom k r S (fun (_ : Unit) x => ∑ i, a i * algebraMap B Ω (U i x)) D) :
    (∃ f : Table B R k, (∀ i, #{x ∈ S | ev (f i : B[X]) x ≠ U i x} ≤ r) ∧
      ∀ (y : R → F) (h : F[X]), h.degree < k →
        As ≤ #{x ∈ S | ev h x = ∑ i, y i * algebraMap B F (U i x)} →
        h = fold y fun i => (f i : B[X])) ∨
    ∃ l : R → B, l ≠ 0 ∧ ∀ (y : R → F) (h : F[X]), h.degree < k →
      As ≤ #{x ∈ S | ev h x = ∑ i, y i * algebraMap B F (U i x)} →
      ∑ i, y i * algebraMap B F (l i) = 0 := by
  let Cl : Set (R → B) := {b | ∃ h : B[X], h.degree < k ∧
    #{x ∈ S | ¬ ev h x = ∑ i, b i * U i x} + As ≤ #S}
  rcases eq_top_or_lt_top (Submodule.span B Cl) with htop | hlt
  · left
    obtain ⟨b, hb, hsp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq B Cl
    choose g hg he using hb
    choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun B).1
      (show Pi.single i 1 ∈ Submodule.span B (Set.range b) by rw [hsp, htop]; trivial)
    have comb : ∀ (γ : _ → Ω) (τ : Finset _),
        #{x ∈ S | ∑ t ∈ τ, γ t * algebraMap B Ω (ev (g t) x - ∑ i, b t i * U i x) ≠ 0} ≤ r := by
      intro γ τ
      induction τ using Finset.induction_on with
      | empty => simp
      | insert t τ ht ih =>
        obtain ⟨D, P, hF⟩ := hD fun i => ∑ t ∈ insert t τ, γ t * algebraMap B Ω (b t i)
        have e : {x ∈ S | ∃ _ : Unit, ev (∑ t ∈ insert t τ, C (γ t) * (g t).map (algebraMap B Ω)) x ≠
            ∑ i, (∑ t ∈ insert t τ, γ t * algebraMap B Ω (b t i)) * algebraMap B Ω (U i x)} =
            {x ∈ S | ∑ t ∈ insert t τ,
              γ t * algebraMap B Ω (ev (g t) x - ∑ i, b t i * U i x) ≠ 0} := by
          refine filter_congr fun x _ => ?_
          simp only [exists_const, ev_sum, ev_mul, ev_C, ev_map, map_sub, map_sum, map_mul, mul_sub,
            sum_sub_distrib, sub_ne_zero, sum_mul, mul_sum, mul_assoc]
          rw [sum_comm]
        have hP := hF.eq_mul (f := fun _ => ∑ t ∈ insert t τ, C (γ t) * (g t).map (algebraMap B Ω))
          (fun _ => deg_sum_lt _ fun t _ =>
            deg_mul_lt (d := 0) (by simp) (by rw [degree_map]; exact hg t) le_rfl) (by
          have h1 := he t
          have h2 := card_union_le {x ∈ S | ¬ ev (g t) x = ∑ i, b t i * U i x}
            {x ∈ S | ∑ t ∈ τ, γ t * algebraMap B Ω (ev (g t) x - ∑ i, b t i * U i x) ≠ 0}
          refine le_trans (Nat.add_le_add_right (le_trans (card_le_card ?_) h2) _) (by omega)
          intro x hx
          have hx := mem_filter.1 (e.subset (by convert hx))
          rw [sum_insert ht] at hx
          by_contra hn
          simp only [mem_union, mem_filter, hx.1, true_and, not_or, not_not] at hn
          exact hx.2 (by rw [hn.1, hn.2]; simp))
        rw [← e]
        convert (hP ▸ hF).errors_le
    have hrow : ∀ i x, ev (∑ t, C (c i t) * g t) x - U i x =
        ∑ t, c i t * (ev (g t) x - ∑ j, b t j * U j x) := fun i x => by
      have : U i x = ∑ j, (∑ t, c i t • b t) j * U j x := by rw [hc]; simp [Pi.single_apply]
      simp only [ev_sum, ev_mul, ev_C, mul_sub, sum_sub_distrib, mul_sum]
      rw [this, sum_comm]
      simp [sum_mul, mul_assoc]
    have hdeg : ∀ i, (∑ t, C (c i t) * g t).degree < k := fun i =>
      deg_sum_lt _ fun t _ => deg_mul_lt (d := 0) (by simp) (hg t) le_rfl
    refine ⟨fun i => ⟨_, mem_degreeLT.2 (hdeg i)⟩, fun i => ?_, fun y h hh hy => ?_⟩
    · refine le_trans (card_le_card fun x hx => ?_) (comb (fun t => algebraMap B Ω (c i t)) univ)
      refine mem_filter.2 ⟨(mem_filter.1 hx).1, fun e => (mem_filter.1 hx).2 ?_⟩
      simp only [← map_mul, ← map_sum, map_eq_zero, ← hrow] at e
      exact sub_eq_zero.1 e
    · have h1 := comb (fun t => ∑ i, algebraMap F Ω (y i) * algebraMap B Ω (c i t)) univ
      rw [← sub_eq_zero]
      refine eq_zero_off (deg_sub_lt hh (fold_deg y hdeg))
        (le_trans (Nat.add_le_add_right h1 k) (le_trans (by omega) hy)) fun x hx hT => ?_
      obtain ⟨h2, h3⟩ := mem_filter.1 hx
      simp only [mem_filter, h2, true_and, not_not, sum_mul, mul_assoc] at hT
      rw [sum_comm] at hT
      simp only [← mul_sum, ← map_mul, ← map_sum, ← hrow] at hT
      simp only [IsScalarTower.algebraMap_apply B F Ω, ← map_mul, ← map_sum, map_eq_zero] at hT
      rw [ev_sub, h3, fold, ev_sum, ← neg_eq_zero, ← hT, neg_sub, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [ev_mul, ev_C, ev_map, map_sub, mul_sub]
  · right
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    refine ⟨fun i => φ (Pi.single i 1), fun e => hφ (LinearMap.pi_ext' fun i => ?_),
      fun y h hh hy => (forall_dual_apply_eq_zero_iff B _).1 fun θ => ?_⟩
    · ext; simpa using congrFun e i
    · obtain ⟨h', h1, h2⟩ := exists_coeff_map (Dom := Dom) θ hh
      have hθ := dual_sum θ y
      have : (fun i => θ (y i)) ∈ Cl := ⟨h', h1, by
        have := card_filter_add_card_filter_not (s := S) fun x => ev h' x = ∑ i, θ (y i) * U i x
        have h3 : As ≤ #{x ∈ S | ev h' x = ∑ i, θ (y i) * U i x} :=
          hy.trans (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, by
            rw [h2, (mem_filter.1 hx).2, hθ]⟩)
        dsimp only
        omega⟩
      have h0 := LinearMap.mem_ker.1 (hker (Submodule.subset_span this))
      rw [hθ, ← h0, pi_eq_sum_univ' (fun i => θ (y i)), map_sum]
      simp

lemma direct_few {W M O St : Type} [Fintype W] [Fintype M] {π : Proto O} {y : O → W × M → F}
    {Adm : O → Set F[X]} {st : St} {U : W → M → Dom → B} {Θ : ℕ}
    (h : π.RBR fun o => ∀ h ∈ Adm o, h.degree < k →
      #{x ∈ S | ev h x = ∑ i, y o i * algebraMap B F (U i.1 i.2 x)} ≤ Θ) :
    (direct π y Adm k).RBR fun o => State.Few ⟨st, U, S, o⟩ Θ := by
  refine (Proto.rbr_bind _ _).2 (h.mono fun o ho h => State.few_of
    (or_iff_not_imp_left.2 fun hh => ⟨_, rfl, ?_⟩))
  simpa only [atPoint_linEq, ev_C] using ho h.1 (not_not.1 hh) (mem_degreeLT.1 h.2)

theorem direct_knowledge_each {K W Ch Q O St : Type} [Field K] [Algebra B K] [Fintype W] [Fintype Ch]
    [Fintype Q] {s N : ℕ} {Off : Set (Fin s → Unit → Dom → K)} {ε₁ εq : ℝ≥0}
    {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}
    {π : St → Proto O} {y : O → W × Unit → F} {Adm : O → Set F[X]}
    {Rel : St → Table B (W × Unit) k → Prop} (hA : k + 2 * r ≤ As)
    (h1 : FirstRound Off z N As (EachDenom Ω k r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm) (s2 : ∀ st, S2 B (π st) y)
    (hq : LastRound pts (As - 1) εq) :
    (compile Off ε₁ z N (fun _ st => direct (π st) y Adm k) εq pts
      fun U S => decode k r (fun i => U i.1 i.2) S).Knowledge Rel := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_core hq (not_not.1 hχ)
    fun st S hS hc hw => direct_few ?_⟩
  rcases close_dichotomy (F := F) (Ω := Ω) (U := fun i : W × Unit => U.2 i.1 i.2) hA (fun a => by
    simpa [Fintype.sum_prod_type] using hc (by omega) fun i => a (i, ())) with ⟨f, hf, h⟩ | ⟨l, hl, h⟩
  · refine (s1 st f fun hr => hw ⟨f, (decode_eq (by omega)).2 hf, hr⟩).mono fun o ho g hg hk => ?_
    by_contra hy
    exact ho (h (y o) g hk (by omega) ▸ hg)
  · refine (s2 st l hl).mono fun o ho g _ hk => ?_
    by_contra hy
    exact ho (h _ _ hk (by omega))
end PolyMultLevels
