import ProjectedQuotients.CheckerSoundness
import ProjectedQuotients.LongSampleNames
/-! From a certified row to the conclusion of `long_sample` and `general_sample_names`. -/
open Polynomial Finset Module
open scoped Classical
namespace ProjQuotientTest
open PolyMultLevels (Pr Ex IsGenerator)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]

theorem nongen_card : #{ξ : K | ¬ IsGenerator B ξ} ≤ 2 * Fintype.card B ^ (finrank B K / 2) := by
  have hQ : 2 ≤ Fintype.card B := Fintype.one_lt_card
  calc _ ≤ #((range (finrank B K / 2 + 1)).biUnion fun m =>
        (X ^ Fintype.card B ^ m - X : K[X]).roots.toFinset) := by
        refine card_le_card fun ξ hξ => ?_
        have hi : IsIntegral B ξ := .of_finite B ξ
        obtain ⟨t, ht⟩ := minpoly.degree_dvd hi
        have h1 : t ≠ 1 := by
          rintro rfl
          refine (mem_filter.1 hξ).2 (IntermediateField.eq_of_le_of_finrank_eq le_top ?_)
          rw [IntermediateField.adjoin.finrank hi, IntermediateField.finrank_top', ht, mul_one]
        have h0 : t ≠ 0 := by rintro rfl; exact (finrank_pos (R := B) (M := K)).ne' ht
        have hp := minpoly.natDegree_pos hi
        have h2 : 2 * (minpoly B ξ).natDegree ≤ finrank B K := by
          rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        have h3 := aeval_eq_zero_of_dvd_aeval_eq_zero
          ((minpoly.irreducible hi).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.1 dvd_rfl) (minpoly.aeval B ξ)
        refine mem_biUnion.2 ⟨_, mem_range.2 (show (minpoly B ξ).natDegree < _ by omega), ?_⟩
        rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero K hp.ne' hQ)]
        simpa using h3
    _ ≤ ∑ m ∈ range (finrank B K / 2 + 1), Fintype.card B ^ m := by
        refine card_biUnion_le.trans (sum_le_sum fun m _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          ((natDegree_sub_le _ _).trans ?_)))
        simpa using Nat.one_le_pow _ _ (by omega)
    _ ≤ _ := by
        have := Nat.geomSum_lt hQ (s := range (finrank B K / 2)) fun k => mem_range.1
        rw [sum_range_succ]; omega

lemma Pr_restrict {Ψ : Type} [Fintype Ψ] (𝒜 : Finset K) (E : K × Ψ → Prop) :
    Pr E ≤ Pr (fun o : 𝒜 × Ψ => E (o.1.1, o.2)) + #𝒜ᶜ / Fintype.card K := by
  rw [PolyMultLevels.Pr_prod, PolyMultLevels.Pr_prod, ← sum_add_sum_compl 𝒜, add_div, ← sum_coe_sort 𝒜]
  refine add_le_add ?_ ?_
  · rcases 𝒜.eq_empty_or_nonempty with rfl | h
    · simp
    · refine div_le_div_of_nonneg_left (sum_nonneg fun _ _ => PolyMultLevels.Pr_nonneg _) ?_ ?_
      · simpa using h
      · exact_mod_cast Fintype.card_subtype_le _
  · gcongr
    simpa using sum_le_card_nsmul 𝒜ᶜ _ (1 : ℝ) fun a _ => PolyMultLevels.Pr_le_one _

variable {x : ι → B} {U : ι → W → B}

/-- `long_sample` with `ξ` uniform in all of `K` -/
theorem long_sample_field {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K} {δ ε' ε'' : ℝ} {d n s As r r₀ c' : ℕ} (O : Finset W)
    (hn : Fintype.card ι ≤ n) (hA : d + 1 + r ≤ As) (hc' : 2 ≤ c') (he : max r 1 < finrank B K) (h0 : 0 ≤ δ)
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ δ) (h1 : 0 < ε') (h2 : 0 < ε'') :
    Names (R := fun o : K × Ψ => AEval B K o.1) d x U (fun o i => AEval.of B K o.1 (ψ o.2 i)) s As r r₀ c' O
      (epsLong (Fintype.card B) n d s As r ε' ε'' #{ξ : K | IsGenerator B ξ} δ +
        2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K)
      (epsG (Fintype.card B) n d s As r r₀ c' ε' ε'') := by
  refine (Pr_restrict {ξ : K | IsGenerator B ξ} _).trans (add_le_add
    (long_sample O hn hA hc' he (fun ξ h => (mem_filter.1 h).2) h0 hδ h1 h2) ?_)
  rw [compl_filter, Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card

lemma gen_card : Fintype.card B ^ finrank B K ≤
    #{ξ : K | IsGenerator B ξ} + 2 * Fintype.card B ^ (finrank B K / 2) := by
  have : #{ξ : K | IsGenerator B ξ} + #{ξ : K | ¬ IsGenerator B ξ} = #(univ : Finset K) := by
    convert card_filter_add_card_filter_not (s := (univ : Finset K)) (IsGenerator B)
  have := nongen_card (B := B) (K := K)
  rw [← Module.card_eq_pow_finrank (K := B) (V := K), ← card_univ]
  omega

namespace Row
variable {ρ : Row} (h : ρ.Holds) (hQ : Fintype.card B = ρ.Q) (hn : Fintype.card ι ≤ ρ.n) (O : Finset W)
include h hQ hn

theorem long {c₀ : ℕ} (hl : ρ.law = .long c₀) (hK : finrank B K = ρ.c) {Ψ : Type} [Fintype Ψ] {ψ : Ψ → W → K}
    (hδ : ∀ b : W → K, b ≠ 0 → Pr (fun y => ∑ i, b i * ψ y i = 0) ≤ c₀ / Fintype.card K) :
    Names (R := fun o : K × Ψ => AEval B K o.1) ρ.d x U (fun o i => AEval.of B K o.1 (ψ o.2 i))
      ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  obtain ⟨f, h1, h2, -⟩ := h
  rw [hl] at h1
  have := f.hc
  have := h1.1
  have g := gen_card (B := B) (K := K)
  refine (long_sample_field O hn f.hA f.hc' (by omega) (by positivity) hδ f.h1 f.h2).mono ?_ (hQ ▸ h2)
  rw [Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  rw [hQ, hK] at g ⊢
  exact h1.2 _ g

theorem general {Ω : Type} [Fintype Ω] {R : Ω → Type} [∀ o, AddCommGroup (R o)] [∀ o, Module B (R o)]
    [∀ o, Module B[X] (R o)] [∀ o, IsScalarTower B B[X] (R o)] [∀ o, Finite (R o)] {ψ : ∀ o, W → R o}
    (hg : ∀ o, Gap B (R o) ρ.c) {col sp : ℕ → ℝ} (hc : ∀ db, Col B ψ db ρ.ω (col db))
    (hs : ∀ ν, Sp ρ.d x U ψ (ρ.j ν) ν (sp ν)) (h1 : ρ.epsG1 col sp ≤ dy ρ.t₁) :
    Names ρ.d x U ψ ρ.s ρ.A ρ.r ρ.r₀ ρ.c' O (dy ρ.t₁) (dy ρ.tγ) := by
  obtain ⟨f, -, h2, -⟩ := h
  have c0 := f.h1.trans_le f.h3
  have := f.hc
  refine (general_sample_names O hn f.hA f.hc f.hc' hg f.h1 f.h2 f.h3 (omega_nonneg c0) f.hω (Or.inr ?_) (fun _ _ _ _ => hc _)
    fun ν hν => ⟨(f.hj ν hν).1, (f.hj ν hν).2, hs ν⟩).mono (hQ ▸ h1) (hQ ▸ h2)
  rw [hQ]
  exact ⟨f.hn, f.h4, (omega_spec (Nat.two_pow_pos _) (by omega) c0).ge⟩
end Row
end ProjQuotientTest
