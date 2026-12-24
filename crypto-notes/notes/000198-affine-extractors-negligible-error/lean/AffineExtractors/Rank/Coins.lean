import AffineExtractors.Formula
import AffineExtractors.Rank.Slicing

/-!
# Forms in disjoint variables are independent coins

For polynomials in disjoint sets of variables, `ρ` obeys the same rules as the probability that a product or a sum of
independent bits is 1 (Lemma 7.5). So a read-once formula can be analysed as if it were applied to coins. The formula
`Ψ` is designed to keep a coin good while it raises the degree (Lemma 7.7).
-/

namespace AffineExtractors

open Finset MvPolynomial

variable {σ 𝕃 : Type} [Fintype σ] [Field 𝕃] {ι : Type*} {S S' : Set σ} {p p' : ℝ} {Q Q' : MvPolynomial σ 𝕃}

/-! ## Products and sums -/

/-- Polynomials in disjoint variables can be moved side by side. The move does not change `ρ`, since both it and its
inverse are slices. -/
theorem exists_sideBySide [CharP 𝕃 2] (disjoint : Disjoint Q.vars Q'.vars) :
    ∃ f : σ → σ ⊕ σ, rename f Q = rename .inl Q ∧ rename f Q' = rename .inr Q' ∧
      ∀ P : MvPolynomial σ 𝕃, ρ (rename f P) = ρ P := by
  classical
  let f (i : σ) : σ ⊕ σ := if i ∈ Q.vars then .inl i else .inr i
  have inverse : Sum.elim id id ∘ f = id := funext fun i => by by_cases h : i ∈ Q.vars <;> simp [f, h]
  have agree {P : MvPolynomial σ 𝕃} {g : σ → σ ⊕ σ} (h : ∀ i ∈ P.vars, f i = g i) : rename f P = rename g P := by
    rw [rename_eq_aeval, rename_eq_aeval]
    exact eval₂Hom_congr' rfl (fun i hi _ => congrArg X (h i hi)) rfl
  refine ⟨f, agree fun i hi => ite_eq_left hi, agree fun i hi => ite_eq_right (disjoint_right.1 disjoint hi),
    fun P => le_antisymm (ρ_rename_le f P) ?_⟩
  simpa only [rename_rename, inverse, rename_id_apply] using ρ_rename_le (Sum.elim id id) (rename f P)

/-- **Lemma 7.5(i).** -/
theorem ρ_mul [CharP 𝕃 2] (disjoint : Disjoint Q.vars Q'.vars) : ρ (Q * Q') = ρ Q * ρ Q' := by
  obtain ⟨f, left, right, same⟩ := exists_sideBySide disjoint
  rw [← same, map_mul, left, right, ρ_mul_sideBySide]

/-- **Lemma 7.5(ii).** -/
theorem ρ_add [CharP 𝕃 2] (disjoint : Disjoint Q.vars Q'.vars) (h : Q.coeff 0 = 0) (h' : Q'.coeff 0 = 0) :
    1 - 2 * ρ (Q + Q') = (1 - 2 * ρ Q) * (1 - 2 * ρ Q') := by
  obtain ⟨f, left, right, same⟩ := exists_sideBySide disjoint
  rw [← same, map_add, left, right, ρ_add_sideBySide Q Q' h h']

/-! ## Coins -/

/-- `Q` is a coin on the variables `S` that shows 1 with probability at least `p`, where `ρ` stands for probability. -/
structure IsCoin (S : Set σ) (p : ℝ) (Q : MvPolynomial σ 𝕃) : Prop where
  supported : Q ∈ supported 𝕃 S
  no_constant : Q.coeff 0 = 0
  le_rank : p ≤ ρ Q

namespace IsCoin

theorem mono (h : IsCoin S p Q) (hS : S ⊆ S') (hp : p' ≤ p) : IsCoin S' p' Q :=
  ⟨supported_mono hS h.supported, h.no_constant, hp.trans h.le_rank⟩

theorem C_mul (h : IsCoin S p Q) {c : 𝕃} (hc : c ≠ 0) : IsCoin S p (C c * Q) where
  supported := mul_mem (Subalgebra.algebraMap_mem _ c) h.supported
  no_constant := by rw [coeff_C_mul, h.no_constant, mul_zero]
  le_rank := h.le_rank.trans (ρ_C_mul hc Q).ge

theorem disjoint_vars (h : IsCoin S p Q) (h' : IsCoin S' p' Q') (disjoint : ∀ i ∈ S, i ∉ S') :
    Disjoint Q.vars Q'.vars :=
  disjoint_left.2 fun i hi hi' => disjoint i (mem_supported.1 h.supported hi) (mem_supported.1 h'.supported hi')

variable [CharP 𝕃 2]

theorem var (i : σ) : IsCoin {i} (1 / 2) (X i : MvPolynomial σ 𝕃) :=
  ⟨X_mem_supported.2 rfl, coeff_zero_X i, (ρ_X i).ge⟩

/-- The AND of two coins. -/
theorem mul (h : IsCoin S p Q) (h' : IsCoin S' p' Q') (disjoint : ∀ i ∈ S, i ∉ S') (nonneg : 0 ≤ p' := by norm_num) :
    IsCoin (S ∪ S') (p * p') (Q * Q') where
  supported := mul_mem (supported_mono le_sup_left h.supported) (supported_mono le_sup_right h'.supported)
  no_constant := (map_mul constantCoeff Q Q').trans (mul_eq_zero_of_left h.no_constant _)
  le_rank := (mul_le_mul h.le_rank h'.le_rank nonneg (ρ_nonneg Q)).trans (ρ_mul (h.disjoint_vars h' disjoint)).ge

/-- The XOR of two coins: their biases multiply. -/
theorem add (h : IsCoin S p Q) (h' : IsCoin S' p' Q') (disjoint : ∀ i ∈ S, i ∉ S') :
    IsCoin (S ∪ S') ((1 - (1 - 2 * p) * (1 - 2 * p')) / 2) (Q + Q') where
  supported := add_mem (supported_mono le_sup_left h.supported) (supported_mono le_sup_right h'.supported)
  no_constant := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h.no_constant, h'.no_constant, add_zero]
  le_rank := by
    have : (1 - 2 * ρ Q) * (1 - 2 * ρ Q') ≤ (1 - 2 * p) * (1 - 2 * p') := by
      apply mul_le_mul <;> linarith [h.le_rank, h'.le_rank, ρ_le_half h.no_constant, ρ_le_half h'.no_constant]
    linarith [ρ_add (h.disjoint_vars h' disjoint) h.no_constant h'.no_constant]

/-- The XOR of many coins is almost fair. -/
theorem sum {I : Finset ι} {S : ι → Set σ} {Q : ι → MvPolynomial σ 𝕃} (h : ∀ j ∈ I, IsCoin (S j) p (Q j))
    (disjoint : ∀ j ∈ I, ∀ j' ∈ I, ∀ i ∈ S j, i ∈ S j' → j = j') :
    IsCoin {i | ∃ j ∈ I, i ∈ S j} ((1 - (1 - 2 * p) ^ #I) / 2) (∑ j ∈ I, Q j) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨zero_mem _, rfl, by simpa using ρ_nonneg _⟩
  | insert j I new ih =>
    simp only [forall_mem_insert] at h disjoint
    rw [sum_insert new, card_insert_of_notMem new]
    refine (h.1.add (ih h.2 fun j hj => (disjoint.2 j hj).2) ?_).mono (fun i => by simp) (le_of_eq (by ring))
    exact fun i hi ⟨j', hj', hi'⟩ => new (disjoint.1.2 j' hj' i hi hi' ▸ hj')

/-- **Lemma 7.7.** The formula turns good coins into a good coin. The AND of two good coins shows 1 with probability at
least `0.16`, and the XOR of five of these is back above `0.4`. -/
theorem formula (R : ℕ) {S : ℕ → Set σ} {Q : ℕ → MvPolynomial σ 𝕃} (h : ∀ e < leaves R, IsCoin (S e) 0.4 (Q e))
    (disjoint : ∀ e < leaves R, ∀ e' < leaves R, ∀ i ∈ S e, i ∈ S e' → e = e') :
    IsCoin {i | ∃ e < leaves R, i ∈ S e} 0.4 (Ψ R Q) := by
  -- The subformula that starts at leaf `a` is a coin on the variables of an interval of leaves.
  let on (a b : ℕ) : Set σ := {i | ∃ e < leaves R, i ∈ S e ∧ a ≤ e ∧ e < b}
  have inside {a b a' b' : ℕ} (le : a' ≤ a ∧ b ≤ b') : on a b ⊆ on a' b' :=
    fun i ⟨e, he, hi, _⟩ => ⟨e, he, hi, by omega⟩
  have overlap {a b a' b' : ℕ} {i : σ} : i ∈ on a b → i ∈ on a' b' → a' < b :=
    fun ⟨e, he, hi, _⟩ ⟨e', he', hi', _⟩ => by have := disjoint e he e' he' i hi hi'; omega
  suffices ∀ r a, a + leaves r ≤ leaves R → IsCoin (on a (a + leaves r)) 0.4 (Ψ r fun e => Q (a + e)) by
    simpa only [zero_add] using (this R 0 (by omega)).mono (fun i ⟨e, he, hi, _⟩ => by exact ⟨e, he, hi⟩) le_rfl
  intro r
  induction r using halving_induction with
  | leaf r hr =>
    simp only [leaves_leaf hr, Ψ_leaf hr]
    exact fun a ha => (h a ha).mono (fun i hi => ⟨a, ha, hi, by omega⟩) le_rfl
  | node r hr left right =>
    simp only [leaves_node hr, Ψ_node hr, ← add_assoc]
    generalize hw : leaves ((r + 1) / 2) + leaves (r / 2) = w
    intro a ha
    have fits {j} (hj : j ∈ range 5) : w * j + w ≤ w * 5 := Nat.mul_le_mul_left w (mem_range.1 hj)
    refine (sum (S := fun j => on (a + w * j) (a + (w * j + w))) (p := 0.16) (fun j hj => ?_) ?_).mono
      (fun i ⟨j, hj, hi⟩ => inside (by have := fits hj; omega) hi) (by norm_num)
    · have := fits hj
      exact ((left _ (by omega)).mul (right _ (by omega)) fun i hi hi' => (overlap hi hi').false).mono
        (Set.union_subset (inside (by omega)) (inside (by omega))) (by norm_num)
    · have le {j j' : ℕ} (lt : a + w * j < a + (w * j' + w)) : j ≤ j' :=
        Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := w) (Nat.lt_of_add_lt_add_left lt))
      exact fun j _ j' _ i hi hi' => le_antisymm (le (overlap hi' hi)) (le (overlap hi hi'))

end IsCoin

end AffineExtractors
