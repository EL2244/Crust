import Foundations.Math.F2

/-! Multivariate polynomial functions of bounded degree, and their splitting by degree at a sum of points. -/

noncomputable section

namespace Pke

open Finset

/-- `f` is a polynomial function of degree below `d`. -/
def DegLT {K σ : Type} [Field K] (f : (σ → K) → K) (d : ℕ) : Prop :=
  f ∈ Submodule.span K {g | ∃ e < d, ∃ i : Fin e → σ, g = fun x => ∏ l, x (i l)}

variable {K σ τ : Type} [Field K] {f g : (σ → K) → K} {d e : ℕ}

/-- If a property holds for monomials and is preserved under linear combinations, it holds for polynomial
functions. -/
theorem DegLT.induction {p : ((σ → K) → K) → Prop} (h : DegLT f d)
    (monomial : ∀ e < d, ∀ i : Fin e → σ, p fun x => ∏ l, x (i l)) (zero : p fun _ => 0)
    (add : ∀ f g, p f → p g → p fun x => f x + g x) (const_mul : ∀ c f, p f → p fun x => c * f x) : p f := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e, lt, i, rfl⟩ := h
    exact monomial e lt i
  | zero => exact zero
  | add _ _ _ _ hf hg => exact add _ _ hf hg
  | smul c _ _ hf => exact const_mul c _ hf

theorem DegLT.monomial (lt : e < d) (i : Fin e → σ) : DegLT (fun x : σ → K => ∏ l, x (i l)) d :=
  Submodule.subset_span ⟨e, lt, i, rfl⟩

theorem DegLT.zero : DegLT (fun _ : σ → K => 0) d := Submodule.zero_mem _

theorem DegLT.add (hf : DegLT f d) (hg : DegLT g d) : DegLT (fun x => f x + g x) d := Submodule.add_mem _ hf hg

theorem DegLT.const_mul (c : K) (h : DegLT f d) : DegLT (fun x => c * f x) d := Submodule.smul_mem _ c h

theorem DegLT.mono (h : DegLT f d) (le : d ≤ e) : DegLT f e :=
  h.induction (p := (DegLT · e)) (fun _ lt => .monomial (lt.trans_le le)) .zero (fun _ _ => .add)
    fun c _ => .const_mul c

theorem DegLT.const (c : K) : DegLT (fun _ : σ → K => c) (d + 1) := by
  simpa using (DegLT.monomial (K := K) (σ := σ) d.succ_pos Fin.elim0).const_mul c

theorem DegLT.var (i : σ) : DegLT (fun x : σ → K => x i) 2 := by
  simpa using DegLT.monomial (K := K) Nat.one_lt_two fun _ => i

theorem DegLT.sum {ι : Type} (T : Finset ι) {f : ι → (σ → K) → K} (h : ∀ i ∈ T, DegLT (f i) d) :
    DegLT (fun x => ∑ i ∈ T, f i x) d := by
  simpa only [DegLT, ← Finset.sum_fn] using Submodule.sum_mem _ h

/-- The degree bound of a product is the sum of the degree bounds of the factors. -/
theorem DegLT.mul (hf : DegLT f (d + 1)) (hg : DegLT g (e + 1)) : DegLT (fun x => f x * g x) (d + e + 1) := by
  refine hf.induction (p := fun f => DegLT (fun x => f x * g x) _) (fun k hk i => ?_) ?_ ?_ ?_
  · refine hg.induction (p := fun g => DegLT (fun x => (∏ l, x (i l)) * g x) _) (fun m hm j => ?_) ?_ ?_ ?_
    · simpa [Fin.prod_univ_add] using DegLT.monomial (K := K) (by omega : k + m < d + e + 1) (Fin.append i j)
    · simpa using DegLT.zero
    · exact fun _ _ h₁ h₂ => by simpa only [mul_add] using h₁.add h₂
    · exact fun c _ h₁ => by simpa only [mul_left_comm c] using h₁.const_mul c
  · simpa using DegLT.zero
  · exact fun _ _ h₁ h₂ => by simpa only [add_mul] using h₁.add h₂
  · exact fun c _ h₁ => by simpa only [mul_assoc] using h₁.const_mul c

theorem DegLT.prod {ι : Type} (T : Finset ι) {f : ι → (σ → K) → K} {n : ι → ℕ}
    (h : ∀ i ∈ T, DegLT (f i) (n i + 1)) : DegLT (fun x => ∏ i ∈ T, f i x) (∑ i ∈ T, n i + 1) := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T ha ih =>
    simp only [prod_cons, sum_cons]
    exact (h a (mem_cons_self ..)).mul (ih fun i hi => h i (mem_cons_of_mem hi))

/-- Multiplying fewer than `d` functions of degree at most one gives degree below `d`. -/
theorem DegLT.prod_of_card_lt {ι : Type} {T : Finset ι} (lt : #T < d) {f : ι → (σ → K) → K}
    (h : ∀ i, DegLT (f i) 2) : DegLT (fun x => ∏ i ∈ T, f i x) d :=
  (DegLT.prod T (n := fun _ => 1) fun i _ => h i).mono (by simpa using lt)

/-- The degree bound is preserved when functions of degree at most one are substituted for the variables. -/
theorem DegLT.comp (h : DegLT f d) {φ : (τ → K) → σ → K} (hφ : ∀ i, DegLT (fun x => φ x i) 2) :
    DegLT (fun x => f (φ x)) d :=
  h.induction (p := fun f => DegLT (fun x => f (φ x)) d)
    (fun _ lt i => .prod_of_card_lt (by simpa using lt) fun l => hφ (i l)) .zero (fun _ _ => .add)
    fun c _ => .const_mul c

theorem DegLT.eq_of_one (h : DegLT f 1) (x y : σ → K) : f x = f y := by
  refine h.induction (p := fun f => f x = f y) (fun e lt i => ?_) rfl (fun _ _ => congrArg₂ _) fun _ _ => congrArg _
  obtain rfl := Nat.lt_one_iff.1 lt
  exact prod_congr rfl fun l _ => l.elim0

theorem degLT_aeval [Algebra F2 K] {p : MvPolynomial σ F2} (h : p.totalDegree < d) :
    DegLT (fun x : σ → K => MvPolynomial.aeval x p) d := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine .sum _ fun s hs => .const_mul _ (.mono (.prod _ (n := s) fun i _ => ?_) ?_)
  · simpa using DegLT.prod_of_card_lt (T := range (s i)) (d := s i + 1) (by simp) fun _ => DegLT.var (K := K) i
  · exact (MvPolynomial.le_totalDegree hs).trans_lt h

variable [Fintype K]

/-- There are weights on the elements of the field whose power sums take given values, because the
Vandermonde matrix is invertible. -/
theorem exists_weights (c : ℕ → K) : ∃ κ : K → K, ∀ j < Fintype.card K, ∑ θ, κ θ * θ ^ j = c j := by
  let v := (Fintype.equivFin K).symm
  have unit : IsUnit (Matrix.vandermonde v) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.det_vandermonde_ne_zero_iff.2 v.injective).isUnit
  obtain ⟨κ, hκ⟩ := Matrix.vecMul_surjective_iff_isUnit.2 unit fun j => c j
  refine ⟨κ ∘ v.symm, fun j lt => ?_⟩
  rw [← v.sum_comp]
  simpa [Matrix.vecMul, dotProduct] using congrFun hκ ⟨j, lt⟩

/-- Summing a monomial along a line with these weights multiplies by `c j` the part that has degree `j` in the
direction of the line. -/
theorem sum_weights_prod {κ : K → K} {c : ℕ → K} (hκ : ∀ j ≤ e, ∑ θ, κ θ * θ ^ j = c j) (i : Fin e → σ)
    (a b : σ → K) : ∑ θ, κ θ * ∏ l, (θ • a + b) (i l) =
      ∑ T : Finset (Fin e), c #T * ((∏ l ∈ T, a (i l)) * ∏ l ∈ Tᶜ, b (i l)) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_add, prod_mul_distrib, prod_const, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← hκ _ (by simpa using T.card_le_univ), sum_mul]
  exact sum_congr rfl fun θ _ => by ring

/-- A polynomial function at a sum of points splits into two summands. One uses weights whose power sums are 1
for exponents below `d` and 0 from `d` on, the other uses the complementary weights. -/
theorem exists_weights_split {d : ℕ} (le : 2 * d ≤ Fintype.card K) : ∃ κ₀ κ₁ : K → K,
    ∀ (σ : Type) (Φ : (σ → K) → K), DegLT Φ (2 * d) →
      (∀ b : σ → K, DegLT (fun u => ∑ θ, κ₀ θ * Φ (θ • u + b)) d ∧ DegLT (fun u => ∑ θ, κ₁ θ * Φ (θ • b + u)) d) ∧
      ∀ b₀ b₁, Φ (b₀ + b₁) = ∑ θ, κ₀ θ * Φ (θ • b₁ + b₀) + ∑ θ, κ₁ θ * Φ (θ • b₁ + b₀) := by
  obtain ⟨κ₀, low⟩ := exists_weights (K := K) fun j => if j < d then 1 else 0
  obtain ⟨κ₁, high⟩ := exists_weights (K := K) fun j => if j < d then 0 else 1
  refine ⟨κ₀, κ₁, fun σ Φ hΦ => ?_⟩
  refine hΦ.induction (p := fun Φ => (∀ b : σ → K, DegLT (fun u => ∑ θ, κ₀ θ * Φ (θ • u + b)) d ∧
    DegLT (fun u => ∑ θ, κ₁ θ * Φ (θ • b + u)) d) ∧
    ∀ b₀ b₁, Φ (b₀ + b₁) = ∑ θ, κ₀ θ * Φ (θ • b₁ + b₀) + ∑ θ, κ₁ θ * Φ (θ • b₁ + b₀)) (fun e he ι => ?_) ?_ ?_ ?_
  · simp only [sum_weights_prod fun j (hj : j ≤ e) => low j (by omega),
      sum_weights_prod fun j (hj : j ≤ e) => high j (by omega)]
    refine ⟨fun b => ⟨.sum _ fun T _ => ?_, .sum _ fun T _ => ?_⟩, fun b₀ b₁ => ?_⟩
    · split_ifs with hT
      · simpa only [one_mul, mul_comm] using (DegLT.prod_of_card_lt hT fun l => .var (ι l)).const_mul _
      · simpa using DegLT.zero
    · split_ifs with hT
      · simpa using DegLT.zero
      · have : #Tᶜ < d := by
          rw [card_compl, Fintype.card_fin]
          omega
        simpa only [one_mul] using (DegLT.prod_of_card_lt this fun l => .var (ι l)).const_mul _
    · rw [add_comm b₀]
      simp only [Pi.add_apply, Fintype.prod_add, ← sum_add_distrib]
      exact sum_congr rfl fun T _ => by split_ifs <;> simp
  · simpa using DegLT.zero
  · intro f g hf hg
    simp only [mul_add, sum_add_distrib]
    exact ⟨fun b => ⟨(hf.1 b).1.add (hg.1 b).1, (hf.1 b).2.add (hg.1 b).2⟩,
      fun _ _ => by rw [hf.2, hg.2, add_add_add_comm]⟩
  · intro c f hf
    simp only [mul_left_comm _ c, ← mul_sum]
    exact ⟨fun b => ⟨(hf.1 b).1.const_mul c, (hf.1 b).2.const_mul c⟩, fun _ _ => by rw [hf.2, mul_add]⟩

end Pke
