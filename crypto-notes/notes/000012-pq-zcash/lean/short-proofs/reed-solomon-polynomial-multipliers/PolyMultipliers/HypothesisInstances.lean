import PolyMultipliers.ShortAgreementDecoding
import PolyMultipliers.CompilerFacts
import PolyMultipliers.RandomOracleKnowledge
/-! Small remarks on protocol trees, and instances that show that the hypotheses can be met. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {O : Type} {good good' : O → Prop}

theorem two_coins {ε ε' : ℝ≥0} {A A' : Type} [Fintype A] [Fintype A'] {next : A → A' → Proto O}
    (h : (Proto.coin ε A fun a => .coin ε' A' (next a)).RBR good) :
    (Proto.coin (ε + ε') (A × A') fun c => next c.1 c.2).RBR good := by
  obtain ⟨bad, b1, b2⟩ := h
  refine ⟨fun c => ¬ (next c.1 c.2).RBR good, ?_, fun _ => not_not.1⟩
  refine (Pr_prod_le (E := fun c : A × A' => ¬ (next c.1 c.2).RBR good) (Bad := bad) zero_le_one ε'.2
    (fun _ _ => Pr_le_one _) fun a ha => ?_).trans (by rw [mul_one]; exact add_le_add b1 le_rfl)
  obtain ⟨bad', c1, c2⟩ := b2 a ha
  exact (Pr_mono fun c hc => by_contra fun hb => hc (c2 c hb)).trans c1

theorem Proto.Sum.rbr {π π' π'' : Proto O} (h : π.Sum π' π'') (h1 : π.RBR good) (h2 : π'.RBR good') :
    π''.RBR fun o => good o ∧ good' o := by
  induction h with
  | done o => exact ⟨h1, h2⟩
  | send _ ih => exact fun m => ih m (h1 m) (h2 m)
  | coin _ ih =>
    obtain ⟨bad, b1, b2⟩ := h1
    obtain ⟨bad', c1, c2⟩ := h2
    exact ⟨_, (Pr_or_le bad bad').trans (add_le_add b1 c1), fun c hc =>
      ih c (b2 c fun h => hc (Or.inl h)) (c2 c fun h => hc (Or.inr h))⟩
end

variable {B₀ F J O Past : Type} [Field B₀] [Field F] [Algebra B₀ F] [Fintype J]

theorem clear_table {H : ℕ} {past : Proto Past} {rest : Past → Proto O} {y : O → J → F}
    {Adm : O → Set F[X]} {Rel : Past → Table B₀ J H → Prop}
    (h : (past.bind fun p => .send (Table B₀ J H) fun f => (rest p).bind fun o =>
      .done ⟨p, fold (y o) (fun j => (f j : B₀[X])) ∈ Adm o, some f⟩).Knowledge Rel) :
    past.RBR fun p => S1 (Rel p) (rest p) y Adm :=
  ((Proto.rbr_bind _ _).1 h).mono fun _ hp f hf => ((Proto.rbr_bind _ _).1 (hp f)).mono
    fun _ ho ha => let ⟨_, e, hr⟩ := ho ha; hf (Option.some_inj.1 e ▸ hr)

/-- the first `H` digits of the expansion at 0 -/
theorem projection_at_zero (B₀ : Type) [Field B₀] (H : ℕ) : ∃ π : Projection B₀ H, ∀ φ,
    (π.pr φ : B₀[X]) = ∑ a ∈ range H, monomial a ((φ : LaurentSeries B₀).coeff a) := by
  have hd : ∀ c : ℕ → B₀, ∑ a ∈ range H, monomial a (c a) ∈ degreeLT B₀ H := fun c =>
    mem_degreeLT.2 (deg_sum_lt _ fun a ha =>
      (degree_monomial_le _ _).trans_lt (by exact_mod_cast mem_range.1 ha))
  refine ⟨⟨⟨⟨fun φ => ⟨_, hd fun a => (φ : LaurentSeries B₀).coeff a⟩, fun φ φ' => Subtype.ext ?_⟩,
    fun c φ => Subtype.ext ?_⟩, fun f => Subtype.ext ?_⟩, fun _ => rfl⟩
  · simp [sum_add_distrib]
  · have e : ((c • φ : RatFunc B₀) : LaurentSeries B₀) = c • (φ : LaurentSeries B₀) := by
      rw [RatFunc.smul_eq_C_mul, map_mul, ← HahnSeries.C_mul_eq_smul]
      congr 1
      exact (RatFunc.coe_coe (C c)).symm.trans (by simp)
    simp [e, smul_sum, smul_monomial]
  · ext n
    have := (degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 f.2) n
    have e : ((rat f.1 : RatFunc B₀) : LaurentSeries B₀) = ((f.1 : PowerSeries B₀) : LaurentSeries B₀) :=
      (RatFunc.coe_coe _).symm
    simp only [LinearMap.coe_mk, AddHom.coe_mk, e, LaurentSeries.coeff_coe_powerSeries, coeff_coe,
      finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
    exact ite_eq_left_iff.2 fun h => (this (not_lt.1 h)).symm

/-- one round of powers meets the hypothesis `Folds` -/
theorem folds_powers (a w : ℕ) (ε : ℝ≥0) (Al : Finset F) :
    Folds a (fun (ξ : Al) (i : Fin w) => (ξ : F) ^ (i : ℕ)) (.coin ε Al .done)
      (.coin (ε + a * (w - 1 : ℕ) / #Al) Al .done) 1 (fun i => .X 0 ^ (i : ℕ)) ∧
    LinearIndependent B₀ fun i : Fin w => (.X 0 ^ (i : ℕ) : MvPolynomial (Fin 1) F) := by
  refine ⟨.fold (w - 1) (fun i => (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_) fun ξ => ?_, ?_⟩
  · simp; omega
  · simpa using Folds.done (a := a) (y := fun (ξ : Al) (i : Fin w) => (ξ : F) ^ (i : ℕ)) ξ
  · have := ((MvPolynomial.basisMonomials (Fin 1) F).linearIndependent.comp
      (fun i : Fin w => Finsupp.single 0 (i : ℕ)) fun i j e =>
        Fin.ext (Finsupp.single_injective _ e)).restrict_scalars' B₀
    simpa [Function.comp_def, MvPolynomial.X_pow_eq_monomial] using this

/-- a query list that holds an accepted proof: two columns, two rounds -/
example : Accepts (Col := ℕ) (Lab := ℕ) (Ext := Bool) (Str := Bool)
    [(.chain 1 5 true, 6, true), (.first 4 3 false, 5, false), (.init, 4, false),
      (.node 0 1 2, 3, false), (.leaf 20, 2, false), (.leaf 10, 1, false)]
    ⟨.coin 0 Bool fun c => .send Bool fun m => .coin 0 Bool fun q => .done (c, m, q),
      fun a => some a.2, fun _ => (some, fun _ => (fun a => some a.2, fun _ => ()))⟩
    (fun x : Bool => [x]) (fun tr => {tr.2.2}) (fun tr cols => cols tr.2.2 = 20) 3
    (false, true, true) := by
  refine ⟨⟨2, 6, .chain (a := (6, true)) (s := true) (.first (a₀ := (4, false)) (a := (5, false))
    (s := false) (by simp) (by simp) rfl) (by simp) rfl⟩, fun _ => 20, ?_, rfl⟩
  rintro _ rfl
  exact .node (a := (3, false)) (l := 1) (r := 2) (by simp) (.leaf (a := (2, false)) (by simp))
end PolyMultLevels
