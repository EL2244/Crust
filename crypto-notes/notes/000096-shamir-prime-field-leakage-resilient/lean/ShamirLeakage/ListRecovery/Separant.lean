import Shared.Algebra.MvPolynomial.Derivative
import ShamirLeakage.ListRecovery.Taylor

/-!
# Solutions of a differential equation have few parameters (Lemma 17.5, steps 1 and 2)

Differentiating the equation `Q(φ, φ', …, φ^(j)) = 0` gives `Δ · φ^(j+1)` as a polynomial in `φ, …, φ^(j)`, where `Δ`,
the separant, is the derivative of `Q` in its last variable. So `Δ · d` raises the degree of any polynomial in
`φ, …, φ^(j)` by a bounded amount, and where `Δ` is nonzero all the higher derivatives are fractions of low degree in
these parameters. The solutions with `Δ = 0` satisfy an equation of lower degree. Iterating the derivation takes the
place of the paper's recurrence for Taylor coefficients.
-/

namespace ShamirLeakage.ListRecovery

open Finset MvPolynomial

variable {F K Ω σ : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K} {B D : ℕ}

/-- The first `n` derivatives of the elements of `𝒮` are polynomials of degree `s` in `m` parameters, divided by a
common denominator of the same kind. -/
def Parametrized (d : Derivation F K K) (m n s : ℕ) (𝒮 : Finset K) : Prop :=
  ∃ (v : 𝒮 → Fin m → K) (Δ : 𝒮 → K), (∀ φ, Δ φ ≠ 0) ∧ HasDegreeLEIn v Δ s ∧
    ∀ j < n, HasDegreeLEIn v (fun φ => Δ φ * d^[j] φ) s

/-- The chain rule. The polynomial `Q'` is `Q` with its coefficients differentiated. -/
theorem chain_rule [Fintype σ] (d : Derivation F K K) (Q : MvPolynomial σ K) :
    ∃ Q' : MvPolynomial σ K, Q'.totalDegree ≤ Q.totalDegree ∧
      ∀ Y, d (eval Y Q) = eval Y Q' + ∑ i, eval Y (pderiv i Q) * d (Y i) := by
  classical
  suffices ∃ Q' : MvPolynomial σ K, (∀ t, Q'.coeff t = d (Q.coeff t)) ∧
      ∀ Y, d (eval Y Q) = eval Y Q' + ∑ i, eval Y (pderiv i Q) * d (Y i) from
    this.imp fun Q' h => ⟨totalDegree_le_of_support_subset fun t ht => mem_support_iff.2 fun zero =>
      mem_support_iff.1 ht (by rw [h.1, zero, map_zero]), h.2⟩
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨C (d a), fun t => by simp [coeff_C, apply_ite d], by simp⟩
  | add P Q hP hQ =>
    obtain ⟨P', cP, hP⟩ := hP
    obtain ⟨Q', cQ, hQ⟩ := hQ
    exact ⟨P' + Q', by simp [cP, cQ], fun Y => by simp only [map_add, hP, hQ, add_mul, sum_add_distrib]; ring⟩
  | mul_X Q j hQ =>
    obtain ⟨Q', cQ, hQ⟩ := hQ
    refine ⟨Q' * X j, fun t => by simp only [coeff_mul_X', cQ, apply_ite d, map_zero], fun Y => ?_⟩
    simp only [pderiv_mul, pderiv_X_eq_ite]
    simp [hQ, apply_ite (eval Y), add_mul, sum_add_distrib, mul_right_comm _ (Y j), ← sum_mul]
    ring

section Degrees

variable {v : Ω → σ → K} {Δ f : Ω → K} {s : ℕ}
  (low : HasDegreeLEIn v Δ B) (closed : ∀ i, HasDegreeLEIn v (fun ω => Δ ω * d (v ω i)) (B + 1))
include low closed

/-- If `Δ · d` raises the degree of each parameter by at most `B`, it does so for every polynomial in them. -/
theorem degree_step (hf : HasDegreeLEIn v f s) : HasDegreeLEIn v (fun ω => Δ ω * d (f ω)) (s + B) := by
  induction hf using HasDegreeLEIn.induction with
  | const a s => exact (low.mul_const _).mono (Nat.le_add_left _ _)
  | add f g s _ _ hf hg => exact (hf.add hg).congr fun ω => by rw [map_add, mul_add]
  | mul_coord f s i hf ih =>
    exact (((ih.mul (.coord i)).mono (by omega)).add ((hf.mul (closed i)).mono (by omega))).congr fun ω => by
      rw [d.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem degree_iterate (hf : HasDegreeLEIn v f s) (j : ℕ) :
    HasDegreeLEIn v (fun ω => Δ ω ^ (2 * j) * d^[j] (f ω)) (s + 2 * j * B) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    refine (((low.mul (degree_step low closed ih)).mono (by linarith)).sub
      ((((degree_step low closed low).mul ih).const_mul ((2 * j : ℕ) : K)).mono (by linarith))).congr fun ω => ?_
    have power (k : ℕ) : Δ ω * d (Δ ω ^ k) = k * d (Δ ω) * Δ ω ^ k := by
      cases k <;> simp only [d.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] <;> ring
    rw [Function.iterate_succ_apply', d.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination Δ ω * d^[j] (f ω) * power (2 * j)

end Degrees

/-- **Step 2.** The solutions at which the separant does not vanish are parametrized by their low derivatives. -/
theorem parametrized_of_separant {Q : MvPolynomial (Fin (D + 1)) K} (degree : Q.totalDegree ≤ B)
    {j : Fin (D + 1)} (last : ∀ i ∈ Q.vars, i ≤ j) {𝒮 : Finset K}
    (solves : ∀ φ ∈ 𝒮, eval (fun i : Fin (D + 1) => d^[i] φ) Q = 0)
    (separant : ∀ φ ∈ 𝒮, eval (fun i : Fin (D + 1) => d^[i] φ) (pderiv j Q) ≠ 0) (n : ℕ) :
    Parametrized d (D + 1) n (2 * n * B + 1) 𝒮 := by
  -- The parameters are the derivatives up to order `j`, with the last one repeated.
  let v (φ : 𝒮) (i : Fin (D + 1)) : K := d^[min i.val j.val] φ
  have agree (φ : 𝒮) (i) (hi : i ∈ Q.vars) : v φ i = d^[i] φ := congrArg (d^[·] φ) (min_eq_left (last i hi))
  let Δ (φ : 𝒮) := eval (v φ) (pderiv j Q)
  have low_pderiv (i) : HasDegreeLEIn v (fun φ => eval (v φ) (pderiv i Q)) B :=
    .of_eval ((totalDegree_pderiv_le i Q).trans (by omega))
  have shift (i) (hi : i < j) : HasDegreeLEIn v (fun φ => d (v φ i)) 1 :=
    (HasDegreeLEIn.coord ⟨i + 1, by omega⟩).congr fun φ => by
      simp only [v, min_eq_left (show i.val + 1 ≤ j.val from hi), min_eq_left (show i.val ≤ j.val from hi.le),
        Function.iterate_succ_apply']
  have top : HasDegreeLEIn v (fun φ => Δ φ * d (v φ j)) (B + 1) := by
    obtain ⟨Q', degree', chain⟩ := chain_rule d Q
    have others (i) (hi : i ∈ univ.erase j) :
        HasDegreeLEIn v (fun φ => eval (v φ) (pderiv i Q) * d (v φ i)) (B + 1) := by
      by_cases occurs : i ∈ Q.vars
      · exact (low_pderiv i).mul (shift i (lt_of_le_of_ne (last i occurs) (ne_of_mem_erase hi)))
      · exact (HasDegreeLEIn.const 0).congr fun φ => by simp [pderiv_eq_zero_of_notMem_vars occurs]
    refine ((HasDegreeLEIn.of_eval (p := Q') (by omega)).add (.sum others)).neg.congr fun φ => ?_
    have := chain (v φ)
    rw [eval_congr_vars (agree φ), solves φ φ.2, map_zero, ← add_sum_erase _ _ (mem_univ j)] at this
    simp only [Δ]
    linear_combination this
  have closed (i) : HasDegreeLEIn v (fun φ => Δ φ * d (v φ i)) (B + 1) := by
    rcases lt_or_ge i j with hi | hi
    · exact (low_pderiv j).mul (shift i hi)
    · exact top.congr fun φ => by simp only [v, min_self, min_eq_right (show j.val ≤ i.val from hi)]
  refine ⟨v, fun φ => Δ φ ^ (2 * n), fun φ => pow_ne_zero _ ?_, ((low_pderiv j).pow _).mono (by omega), fun i hi => ?_⟩
  · refine ne_of_eq_of_ne (eval_congr_vars fun i hi => agree φ i ?_) (separant φ φ.2)
    obtain ⟨t, ht, hi⟩ := (mem_vars_iff_mem_support i).1 hi
    exact (mem_vars_iff_mem_support i).2
      ⟨_, add_single_mem_support_of_pderiv ht, by simp [Finsupp.mem_support_iff.1 hi]⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi.le
    refine ((((low_pderiv j).pow (2 * r)).mul (degree_iterate (low_pderiv j) closed (.coord 0) i)).mono
      (by linarith)).congr fun φ => ?_
    rw [show v φ 0 = φ by simp [v]]
    simp only [Δ]
    ring

/-- A nonconstant polynomial of degree below the characteristic has a nonzero separant. -/
theorem exists_separant {Q : MvPolynomial (Fin (D + 1)) K} (char : IsUnit (Q.totalDegree.factorial : K))
    (nonconstant : Q.totalDegree ≠ 0) : ∃ j, (∀ i ∈ Q.vars, i ≤ j) ∧ pderiv j Q ≠ 0 := by
  have occurs : Q.vars.Nonempty := by
    rwa [nonempty_iff_ne_empty, Ne, vars_eq_empty_iff_eq_C, ← totalDegree_eq_zero_iff_eq_C]
  obtain ⟨j, hj, last⟩ := exists_max_image Q.vars id occurs
  obtain ⟨t, ht, hj⟩ := (mem_vars_iff_mem_support j).1 hj
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + Finsupp.single j 1 :=
    le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj)))
  have exponent := (char.natCast_factorial_of_le ((Finsupp.le_sum_id _ j).trans (le_totalDegree ht))).ne_zero
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at exponent
  refine ⟨j, last, MvPolynomial.ne_zero_iff.2 ⟨t, ?_⟩⟩
  rw [coeff_pderiv]
  exact mul_ne_zero (mem_support_iff.1 ht) (left_ne_zero_of_mul exponent)

/-- **Step 1.** The solutions of an equation of degree `B` fall into `B` parametrized sets. -/
theorem card_solutions_le (char : IsUnit (B.factorial : K)) {n N : ℕ} {𝒮 : Finset K}
    (bound : ∀ 𝒯 ⊆ 𝒮, Parametrized d (D + 1) n (2 * n * B + 1) 𝒯 → #𝒯 ≤ N)
    {Q : MvPolynomial (Fin (D + 1)) K} (nonzero : Q ≠ 0) (degree : Q.totalDegree ≤ B)
    (solves : ∀ φ ∈ 𝒮, eval (fun i : Fin (D + 1) => d^[i] φ) Q = 0) : #𝒮 ≤ Q.totalDegree * N := by
  classical
  induction hQ : Q.totalDegree using Nat.strong_induction_on generalizing Q 𝒮 with | _ r ih
  subst hQ
  by_cases constant : Q.totalDegree = 0
  · rw [totalDegree_eq_zero_iff_eq_C.1 constant] at nonzero solves
    rw [eq_empty_of_forall_notMem (s := 𝒮) fun φ hφ => nonzero (by simpa using solves φ hφ)]
    exact Nat.zero_le _
  obtain ⟨j, last, separant⟩ := exists_separant (char.natCast_factorial_of_le degree) constant
  have lower : (pderiv j Q).totalDegree < Q.totalDegree := (totalDegree_pderiv_le j Q).trans_lt (by omega)
  let singular (φ : K) := eval (fun i : Fin (D + 1) => d^[i] φ) (pderiv j Q) = 0
  have few_singular := ih _ lower (𝒮 := 𝒮.filter singular) (fun 𝒯 h => bound 𝒯 (h.trans (filter_subset _ _)))
    separant (by omega) (fun φ hφ => (mem_filter.1 hφ).2) rfl
  have few_regular := bound {φ ∈ 𝒮 | ¬singular φ} (filter_subset _ _) <| parametrized_of_separant degree last
    (fun φ hφ => solves φ (mem_filter.1 hφ).1) (fun φ hφ => (mem_filter.1 hφ).2) n
  rw [← card_filter_add_card_filter_not (s := 𝒮) singular]
  exact (Nat.add_le_add few_singular few_regular).trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lower)

end ShamirLeakage.ListRecovery
