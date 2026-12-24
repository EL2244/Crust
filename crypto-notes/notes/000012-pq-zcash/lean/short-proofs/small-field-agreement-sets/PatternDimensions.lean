import PatternLemma
/-! Dimension counts for the pattern lemma. -/
open Finset
open scoped Classical
namespace ShortAgreementSets
variable {F : Type*} [Field F] {σ : Type*} [Fintype σ]

lemma card_deg_le (D : ℕ) : ∃ M : Finset (σ →₀ ℕ), #M ≤ (D + Fintype.card σ).choose (Fintype.card σ) ∧
    ∀ m : σ →₀ ℕ, m.sum (fun _ e => e) ≤ D → m ∈ M := by
  refine ⟨(finsuppAntidiag (univ : Finset (Option σ)) D).image Finsupp.some,
    card_image_le.trans ?_, fun m hm => mem_image.2
      ⟨Finsupp.optionElim (D - m.sum fun _ e => e) m, ?_, by simp⟩⟩
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option,
      show Fintype.card σ + 1 + D - 1 = D + Fintype.card σ by omega, Nat.choose_symm_add]
  · rw [Finsupp.sum_fintype _ _ (by simp)] at hm ⊢
    simp only [mem_finsuppAntidiag, subset_univ, and_true, Fintype.sum_option,
      Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]
    omega

lemma mem_span_mono {τ : Type*} (M : Finset (τ →₀ ℕ)) (p : MvPolynomial τ F) (h : p.support ⊆ M) :
    p ∈ Submodule.span F ((M.image fun m => MvPolynomial.monomial m (1 : F) : Finset _) :
      Set (MvPolynomial τ F)) := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [← mul_one (p.coeff m), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ (h hm))))

/-- polynomials all of whose monomials have weights u ≤ i a and v ≤ i b -/
noncomputable def bi {τ : Type*} (u v : (τ →₀ ℕ) →+ ℕ) (a b : ℕ) : Filt F (MvPolynomial τ F) where
  P i := MvPolynomial.restrictSupport F {m | u m ≤ i * a ∧ v m ≤ i * b}
  mono i j h p hp m hm := ⟨(hp hm).1.trans (Nat.mul_le_mul_right _ h),
    (hp hm).2.trans (Nat.mul_le_mul_right _ h)⟩
  one m hm := by
    have : m = 0 := by
      have h : m ∈ (1 : MvPolynomial τ F).support := hm
      simpa using h
    simp [this]
  mul {i j p q} hp hq m hm := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 (MvPolynomial.support_mul p q hm)
    have h1 := hp hx; have h2 := hq hy
    simp only [Set.mem_setOf_eq, map_add, add_mul] at *
    omega

/-- total degree of an exponent -/
noncomputable def tot (τ : Type*) : (τ →₀ ℕ) →+ ℕ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℕ

lemma tot_apply {τ : Type*} (m : τ →₀ ℕ) : tot τ m = m.sum fun _ e => e := Finsupp.liftAddHom_apply _ _

lemma mem_bi {τ : Type*} {u v : (τ →₀ ℕ) →+ ℕ} {a b i : ℕ} {p : MvPolynomial τ F} :
    p ∈ (bi u v a b).P i ↔ ∀ m ∈ p.support, u m ≤ i * a ∧ v m ≤ i * b := Iff.rfl

lemma exists_space {τ : Type*} (M : Finset (τ →₀ ℕ)) : ∃ N : Submodule F (MvPolynomial τ F),
    Module.Finite F N ∧ Module.finrank F N ≤ #M ∧ ∀ p, p.support ⊆ M → p ∈ N :=
  ⟨_, Module.Finite.span_of_finite _ (finite_toSet _),
    (finrank_span_finset_le_card _).trans card_image_le, mem_span_mono M⟩

variable {ι : Type*} [Fintype ι] (S : Finset F) {k r s d : ℕ} (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S)
include hk hS

/-- **Patterns, total degree.** -/
theorem patterns_total (pt : ι → σ → F) (W : F → MvPolynomial σ F) (hW : ∀ x, (W x).totalDegree ≤ d)
    (j0 : σ) (f : ι → Polynomial F) (hf : ∀ a, (f a).degree < k) (T : ι → Finset F)
    (hT : ∀ a, T a = S.filter fun x => MvPolynomial.eval (pt a) (W x) = (f a).eval x)
    (hc : ∀ a, #S ≤ #(T a) + r) (hs : ∀ a, #{b | T b = T a} ≤ s)
    (h0 : ∀ a b, T a = T b → pt a j0 = pt b j0 → a = b) :
    Fintype.card ι ≤ ((#S - r) * r * d + (s - 1) + Fintype.card σ).choose (Fintype.card σ) := by
  obtain ⟨M, hM, hM'⟩ := card_deg_le (σ := σ) ((#S - r) * r * d + (s - 1))
  obtain ⟨N, hN, hN1, hN2⟩ := exists_space (F := F) M
  refine (patterns S hk hS (fun a => MvPolynomial.aeval (pt a)) W (MvPolynomial.X j0) f hf T hT hc hs
    (by simpa using h0) (bi (tot σ) 0 d 0) (bi (tot σ) 0 1 0) (fun x => mem_bi.2 fun m hm => ?_)
    (mem_bi.2 fun m h => ?_) N fun p hp q hq => hN2 _ fun m hm => hM' m ?_).trans (hN1.trans hM)
  · simpa [tot_apply] using (MvPolynomial.le_totalDegree hm).trans (hW x)
  · rw [MvPolynomial.support_X, mem_singleton] at h
    simp [h, tot_apply]
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 (MvPolynomial.support_mul p q hm)
    have h1 := (mem_bi.1 hp x hx).1; have h2 := (mem_bi.1 hq y hy).1
    rw [← tot_apply, map_add]; omega

/-- **Patterns, two degrees**: degree at most d in the first parameter, at most 1 in the others together. -/
theorem patterns_bi (hs1 : 1 ≤ s) (pt : ι → Option σ → F) (W : F → MvPolynomial (Option σ) F)
    (hW : ∀ x, ∀ m ∈ (W x).support, m none ≤ d ∧ m.some.sum (fun _ e => e) ≤ 1)
    (f : ι → Polynomial F) (hf : ∀ a, (f a).degree < k) (T : ι → Finset F)
    (hT : ∀ a, T a = S.filter fun x => MvPolynomial.eval (pt a) (W x) = (f a).eval x)
    (hc : ∀ a, #S ≤ #(T a) + r) (hs : ∀ a, #{b | T b = T a} ≤ s)
    (h0 : ∀ a b, T a = T b → pt a none = pt b none → a = b) :
    Fintype.card ι ≤ ((#S - r) * r * d + s) *
      ((#S - r) * r + Fintype.card σ).choose (Fintype.card σ) := by
  obtain ⟨M, hM, hM'⟩ := card_deg_le (σ := σ) ((#S - r) * r)
  let v : (Option σ →₀ ℕ) →+ ℕ := (tot σ).comp
    { toFun := Finsupp.some, map_zero' := Finsupp.some_zero, map_add' := Finsupp.some_add }
  have hv : ∀ m, v m = m.some.sum fun _ e => e := fun m => tot_apply _
  clear_value v
  obtain ⟨N, hN, hN1, hN2⟩ := exists_space (F := F) ((range ((#S - r) * r * d + s) ×ˢ M).image
      fun z => Finsupp.optionElim z.1 z.2)
  refine (patterns S hk hS (fun a => MvPolynomial.aeval (pt a)) W (MvPolynomial.X none) f hf T hT hc hs
    (by simpa using h0) (bi (Finsupp.applyAddHom none) v d 1) (bi (Finsupp.applyAddHom none) v 1 0)
    (fun x => mem_bi.2 fun m hm => ?_) (mem_bi.2 fun m h => ?_) N
    fun p hp q hq => hN2 _ fun m hm => ?_).trans (hN1.trans (card_image_le.trans ?_))
  · simpa [hv] using hW x m hm
  · rw [MvPolynomial.support_X, mem_singleton] at h
    simp [h, hv]
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 (MvPolynomial.support_mul p q hm)
    have h1 := mem_bi.1 hp x hx; have h2 := mem_bi.1 hq y hy
    simp only [Finsupp.applyAddHom_apply] at h1 h2
    refine mem_image.2 ⟨((x + y) none, (x + y).some), mem_product.2 ⟨mem_range.2 ?_, hM' _ ?_⟩,
      Finsupp.optionElim_some _⟩
    · simp only [Finsupp.add_apply]; omega
    · rw [← hv, map_add]; omega
  · rw [card_product, card_range]; exact Nat.mul_le_mul_left _ hM
#print axioms patterns_total
#print axioms patterns_bi
end ShortAgreementSets
