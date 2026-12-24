import AndGates.Average.Linear
import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.Polynomial.Roots
import Shared.Probability.Basic

/-!
# List recovery of folded Reed–Solomon codes (Lemma 5.6)

Few strings have many of their symbols in given short lists.

1. `exists_vanishing`: some nonzero polynomial `Q` of low degree vanishes on all the lists.
2. `substitute_eq_zero`: if many symbols of `x` are in the lists, then `Q(x(Z), x(θ Z), …)` is the zero polynomial.
3. `card_solutions_lt`: this equation has few solutions `x`.
-/

noncomputable section

namespace AndGates

open Finset Polynomial

namespace ListRecovery

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n D : ℕ} {Q : MvPolynomial (Fin n) K}

/-- The polynomials of degree less than `D` in each of `n` variables form a space of dimension `D ^ n`. So one of them
vanishes on any smaller set. -/
theorem exists_vanishing (pos : 0 < D) (T : Finset (Fin n → K)) (few : #T < D ^ n) :
    ∃ Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ (∀ s ∈ Q.support, ∀ j, s j < D) ∧ ∀ y ∈ T, Q.eval y = 0 := by
  let values : MvPolynomial.restrictDegree (Fin n) K (D - 1) →ₗ[K] T → K :=
    .pi fun y => (MvPolynomial.aeval y.1).toLinearMap.domRestrict _
  obtain ⟨Q, zero, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| values.ker_ne_bot_of_finrank_lt <| by
    simpa [MvPolynomial.finrank_restrictDegree, Nat.sub_add_cancel pos]
  exact ⟨Q, by simpa using ne, fun s hs j => Nat.lt_of_le_sub_one pos ((MvPolynomial.mem_restrictDegree ..).1 Q.2 s hs j),
    fun y hy => congrFun zero ⟨y, hy⟩⟩

/-- The polynomial `Q(p(Z), p(θ Z), p(θ² Z), …)`. -/
def substitute (Q : MvPolynomial (Fin n) K) (θ : K) (p : K[X]) : K[X] := Q.aeval fun j => p.comp (C (θ ^ j.val) * X)

theorem aeval_substitute (Q : MvPolynomial (Fin n) K) (θ : K) (p : K[X]) (z : R) :
    aeval z (substitute Q θ p) = Q.aeval fun j => aeval (algebraMap K R θ ^ j.val * z) p := by
  simp [substitute, MvPolynomial.comp_aeval_apply, aeval_comp]

/-- That polynomial is zero if it has more roots than its degree allows. -/
theorem substitute_eq_zero (low : ∀ s ∈ Q.support, ∀ j, s j < D) {θ : K} {p : K[X]} (Z : Finset K)
    (many : n * D * p.natDegree < #Z) (roots : ∀ z ∈ Z, Q.eval (fun j => p.eval (θ ^ j.val * z)) = 0) :
    substitute Q θ p = 0 := by
  have total : Q.totalDegree ≤ n * D := Finset.sup_le fun s hs => by
    simpa [Finsupp.sum_fintype] using sum_le_card_nsmul univ s D fun j _ => (low s hs j).le
  have degree : (substitute Q θ p).natDegree ≤ n * D * p.natDegree := Q.aeval_natDegree_le total _ fun _ =>
    natDegree_comp_le.trans (mul_le_of_le_one_right' ((natDegree_C_mul_le ..).trans natDegree_X_le))
  by_contra ne
  have := card_le_natDegree_of_eval_eq_zero ne (Z := Z) fun z hz => (aeval_substitute Q θ p z).trans (roots z hz)
  omega

/-! ## The equation has few solutions

Let `N` be the size of `K`, and let `ζ` be a root of `Z ^ (N - 1) - θ` in an extension. Then `p(ζ)` determines `p`,
and it is a root of the polynomial `Q(Y, Y ^ N, Y ^ N², …)`. -/

variable {Ω : Type} [Field Ω] [Algebra K Ω]

/-- The polynomial `Q(Y, Y ^ N, Y ^ N², …)` is not zero, and its degree is less than `N ^ n`. -/
theorem card_roots_lt (ne : Q ≠ 0) {N : ℕ} (low : ∀ s ∈ Q.support, ∀ j, s j < N) (T : Finset Ω)
    (roots : ∀ y ∈ T, Q.aeval (fun j => y ^ N ^ j.val) = 0) : #T < N ^ n := by
  -- The exponents of a monomial become the digits of a number in base `N`, so no two monomials are merged.
  let number (s : Q.support) : Fin (N ^ n) := finFunctionFinEquiv fun j => ⟨s.1 j, low s s.2 j⟩
  have injective : Function.Injective number := fun s s' same =>
    Subtype.ext (Finsupp.ext fun j => congrArg Fin.val (congrFun (finFunctionFinEquiv.injective same) j))
  obtain ⟨s⟩ := (MvPolynomial.support_nonempty.2 ne).to_subtype
  let p : Polynomial Ω := ∑ s, monomial (number s) (algebraMap K Ω (Q.coeff s))
  have nonzero : p ≠ 0 := fun h => MvPolynomial.mem_support_iff.1 s.2 <| by
    simpa [p, coeff_monomial, Fin.val_inj, injective.eq_iff] using congrArg (coeff · (number s)) h
  have degree : p.natDegree ≤ N ^ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun s _ => (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (number s).2)
  have := card_le_natDegree_of_eval_eq_zero nonzero (Z := T) fun y hy => by
    rw [← roots y hy, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← sum_coe_sort Q.support]
    simp only [p, number, finFunctionFinEquiv_apply, eval_finsetSum, eval_monomial, ← pow_mul', prod_pow_eq_pow_sum]
  have := (number s).2
  omega

variable [Fintype K] {θ : K} {ζ : Ω}

/-- The conjugates of `ζ` are the elements `θ ^ j * ζ`. -/
theorem aeval_conjugate (root : ζ ^ (Fintype.card K - 1) = algebraMap K Ω θ) (p : K[X]) (j : ℕ) :
    aeval (algebraMap K Ω θ ^ j * ζ) p = aeval ζ p ^ Fintype.card K ^ j := by
  have frobenius : FiniteField.frobeniusAlgHom K Ω ζ = algebraMap K Ω θ * ζ := by
    rw [FiniteField.frobeniusAlgHom_apply, ← root, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (Fintype.card K), pow_mul, ← ih, ← FiniteField.frobeniusAlgHom_apply, ← aeval_algHom_apply, map_mul,
      map_pow, AlgHom.commutes, frobenius, pow_succ, mul_assoc]

/-- So the degree of `ζ` is at least the order of `θ`. -/
theorem aeval_ne_zero (root : ζ ^ (Fintype.card K - 1) = algebraMap K Ω θ) {p : K[X]} (ne : p ≠ 0)
    (degree : p.natDegree < orderOf θ) : aeval ζ p ≠ 0 := by
  classical
  intro zero
  have hθ : θ ≠ 0 := by rintro rfl; simp at degree
  have hζ : ζ ≠ 0 := ne_zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card) (root ▸ (_root_.map_ne_zero _).2 hθ)
  have := card_le_natDegree_of_eval_eq_zero (p := p.map (algebraMap K Ω)) (by simpa using ne)
    (Z := (range (orderOf θ)).image fun j => algebraMap K Ω θ ^ j * ζ) <| forall_mem_image.2 fun j _ => by
      rw [eval_map, ← aeval_def, aeval_conjugate root, zero, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  rw [card_image_of_injOn, card_range, natDegree_map] at this
  · omega
  · exact fun i hi j hj h => pow_injOn_Iio_orderOf (mem_range.1 hi) (mem_range.1 hj)
      ((algebraMap K Ω).injective (by simpa [hζ] using h))

end ListRecovery

namespace Construction

open ListRecovery

variable {q m χ e γ τ : ℕ} (P : Construction q m χ e)

/-- Few strings `x` satisfy the equation `Q(x(Z), x(θ Z), …) = 0`. -/
theorem card_solutions_lt {n : ℕ} {Q : MvPolynomial (Fin n) P.K} (ne : Q ≠ 0) (low : ∀ s ∈ Q.support, ∀ j, s j < 2 ^ χ)
    (S : Finset (Vec q)) (solves : ∀ x ∈ S, substitute Q P.θ (P.K.toPolynomial x) = 0) : #S < 2 ^ (n * χ) := by
  classical
  obtain ⟨ζ, root⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap P.K (AlgebraicClosure P.K) P.θ)
    (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := P.K)))
  let atRoot : Vec q →+ AlgebraicClosure P.K := .mk' (fun x => aeval ζ (P.K.toPolynomial x)) (by simp)
  have injective : Function.Injective atRoot := (injective_iff_map_eq_zero _).2 fun x => not_imp_not.1 fun hx =>
    aeval_ne_zero root (P.K.toPolynomial_ne_zero hx) ((P.K.natDegree_toPolynomial_lt hx).trans_le P.order)
  rw [← card_image_of_injective S injective, pow_mul', ← P.K.card_eq]
  refine card_roots_lt ne (P.K.card_eq ▸ low) _ (forall_mem_image.2 fun x hx => ?_)
  have := aeval_substitute Q P.θ (P.K.toPolynomial x) ζ
  simp only [solves x hx, map_zero, aeval_conjugate root] at this
  exact this.symm

/-- **Lemma 5.6.** Let each position `z` have a list of fewer than `2 ^ ((χ - γ) e' - χ)` symbols. Then fewer than
`2 ^ (e' χ)` strings have at least a fraction `2 ^ (-τ)` of their symbols in these lists. -/
theorem list_recovery (list : e * (q ⌈/⌉ χ) * 2 ^ τ ≤ 2 ^ γ) (hγ : γ ≤ χ) {e' : ℕ} (he : e' ≤ e)
    (lists : P.K → Finset (Fin e → P.K)) (short : ∀ z, #(lists z) * 2 ^ χ < 2 ^ ((χ - γ) * e')) (S : Finset (Vec q))
    (often : ∀ x ∈ S, 1 / 2 ^ τ ≤ (unif P.K).pr fun z => P.symbol z x ∈ lists z) : #S < 2 ^ (e' * χ) := by
  classical
  have total : ∑ z, #(lists z) < (2 ^ (χ - γ)) ^ e' := by
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ χ) ?_
    simpa [← sum_mul, P.K.card_eq, pow_mul, mul_comm (2 ^ χ)] using sum_lt_sum_of_nonempty univ_nonempty fun z _ => short z
  obtain ⟨Q, ne, low, vanishes⟩ := exists_vanishing (Nat.two_pow_pos _) ((univ.biUnion lists).image (· ∘ Fin.castLE he))
    ((card_image_le.trans card_biUnion_le).trans_lt total)
  refine P.card_solutions_lt ne (fun s hs j => (low s hs j).trans_le (by gcongr <;> omega)) S fun x hx => ?_
  refine substitute_eq_zero low {z | P.symbol z x ∈ lists z} (Nat.lt_of_mul_lt_mul_right (a := 2 ^ τ) ?_) fun z hz => ?_
  · have degree : e * (P.K.toPolynomial x).natDegree * 2 ^ τ < 2 ^ γ := by
      obtain rfl | hx := eq_or_ne x 0
      · simp
      · have := Nat.pos_of_mul_pos_right P.L.pos
        exact lt_of_lt_of_le (by gcongr; exact P.K.natDegree_toPolynomial_lt hx) list
    calc e' * 2 ^ (χ - γ) * (P.K.toPolynomial x).natDegree * 2 ^ τ
        ≤ 2 ^ (χ - γ) * (e * (P.K.toPolynomial x).natDegree * 2 ^ τ) := by simp only [← mul_assoc, mul_comm e']; gcongr
      _ < 2 ^ (χ - γ) * 2 ^ γ := by gcongr
      _ = 2 ^ χ := by rw [← pow_add, Nat.sub_add_cancel hγ]
      _ ≤ #{z | P.symbol z x ∈ lists z} * 2 ^ τ := by
          have := often x hx
          rw [pr_unif, P.K.card_eq, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at this
          exact_mod_cast this
  · simp only [P.K.eval_toPolynomial]
    exact vanishes _ (mem_image.2 ⟨P.symbol z x, mem_biUnion.2 ⟨z, mem_filter.1 hz⟩, rfl⟩)

end Construction

end AndGates
