import BivariateDegrees
open Polynomial Finset
open scoped Classical
namespace CorrAgreeCount

theorem eval_eval_eq {R : Type} [CommRing R] (x : R) (t : R[X]) (Q : R[X][X]) :
    eval x (eval t Q) = evalEval x (eval x t) Q := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, evalEval_add]
  | monomial n a => simp [evalEval]

theorem pow_dvd_evalEval {R : Type} [CommRing R] (u x V : R) (m : ℕ) (Q : R[X][X])
    (h : ∀ b l, u ^ (m - b) ∣ (Q.coeff b).coeff l) (hV : u ∣ V) : u ^ m ∣ evalEval x V Q := by
  unfold evalEval
  rw [eval_eq_sum_range (p := Q), eval_finset_sum]
  refine dvd_sum fun b _ => ?_
  have h1 : u ^ (m - b) ∣ eval x (Q.coeff b) := by
    rw [eval_eq_sum_range]
    exact dvd_sum fun l _ => (h b l).mul_right _
  rw [eval_mul, eval_pow, eval_C]
  refine dvd_trans (pow_dvd_pow u (show m ≤ (m - b) + b by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul h1 (pow_dvd_pow_of_dvd hV b)

theorem dvd_of_taylor {F : Type} [Field F] (α : F) (k : ℕ) (q : F[X])
    (h : ∀ a < k, (taylor α q).coeff a = 0) : (X - C α) ^ k ∣ q := by
  obtain ⟨r, hr⟩ := X_pow_dvd_iff.2 h
  refine ⟨taylor (-α) r, ?_⟩
  have := congrArg (taylor (-α)) hr
  rw [taylor_taylor, taylor_mul, taylor_pow, taylor_X] at this
  simpa [sub_eq_add_neg] using this

theorem eq_zero_of_dvd {F ι : Type} [Field F] (w : ι → F) (hw : Function.Injective w) (S : Finset ι) (m : ℕ)
    (q : F[X]) (h : ∀ i ∈ S, (X - C (w i)) ^ m ∣ q) (hd : q.degree < (m * #S : ℕ)) : q = 0 := by
  by_contra h0
  have : ∏ i ∈ S, (X - C (w i)) ^ m ∣ q :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => (pairwise_coprime_X_sub_C hw hij).pow) h
  have h2 := natDegree_le_of_dvd this h0
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at h2
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at h2
  rw [degree_eq_natDegree h0, Nat.cast_lt, mul_comm] at hd
  omega

theorem taylor_mono_coeff {R : Type} [CommRing R] (y : R[X]) (hy : y.natDegree ≤ 1) (j l b l' : ℕ) (e : R)
    (h : j + l < b + l') : ((taylor y (monomial j (monomial l e))).coeff b).coeff l' = 0 := by
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow]
  by_cases hb : j < b
  · simp [Nat.choose_eq_zero_of_lt hb]
  apply coeff_eq_zero_of_natDegree_lt
  have h1 : (monomial l e).natDegree ≤ l := natDegree_monomial_le e
  have h2 : (y ^ (j - b)).natDegree ≤ (j - b) * 1 := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hy)
  have h3 := natDegree_mul_le (p := monomial l e) (q := y ^ (j - b) * (j.choose b : R[X]))
  have h4 := natDegree_mul_le (p := y ^ (j - b)) (q := (j.choose b : R[X]))
  rw [natDegree_natCast] at h4
  omega

theorem mono_smul {F : Type} [Field F] (j l i : ℕ) (e : F) :
    (monomial j (monomial l (monomial i e)) : F[X][X][X]) = C (C (C e)) * monomial j (monomial l (monomial i 1)) := by
  simp [C_mul_monomial]

/-- Interpolation step of the mutual correlated agreement proof. Q is in F[X][Z][Y]; subtraction is truncated. -/
theorem interp {F ι : Type} [Field F] [Fintype ι] (w : ι → F) (hw : Function.Injective w) (f g : ι → F)
    (m B H c D A : ℕ) (hc : c ≤ m * A)
    (hcount : Fintype.card ι * ∑ b ∈ range m, (m - b) * (H + 1 - b) < ∑ j ∈ range (B + 1), (c - D * j) * (H + 1 - j)) :
    ∃ Q : F[X][X][X], Q ≠ 0 ∧ Q.natDegree ≤ B ∧ dW Q ≤ H ∧ ∀ (z : F) (p : F[X]), p.natDegree ≤ D →
      A ≤ #{i | p.eval (w i) = f i + z * g i} → evalEval (C z) p Q = 0 := by
  let y : ι → F[X][X] := fun r => C (C (g r)) * X + C (C (f r))
  obtain ⟨e, e0, he⟩ := exists_sol (R := F)
    (ι := Σ j : Fin (B + 1), Fin (c - D * j) × Fin (H + 1 - j))
    (κ := ι × Σ b : Fin m, Fin (m - b) × Fin (H + 1 - b))
    (by
      simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun b => (m - b) * (H + 1 - b)),
        Fin.sum_univ_eq_sum_range (fun j => (c - D * j) * (H + 1 - j))]
      exact hcount)
    (fun k x => (taylor (w k.1) (((taylor (y k.1)
      (monomial x.1 (monomial x.2.2 (monomial x.2.1 (1 : F))))).coeff k.2.1).coeff k.2.2.2)).coeff k.2.2.1)
  refine ⟨∑ x : (Σ j : Fin (B + 1), Fin (c - D * j) × Fin (H + 1 - j)),
    monomial x.1 (monomial x.2.2 (monomial x.2.1 (e x))), ?_, ?_, ?_, ?_⟩
  · intro h0
    apply e0
    funext x
    have := congrArg (fun Q : F[X][X][X] => ((Q.coeff x.1).coeff x.2.2).coeff x.2.1) h0
    simp only [finset_sum_coeff, coeff_zero] at this
    rw [sum_eq_single x] at this
    · simpa using this
    · rintro ⟨j, i, l⟩ _ hne
      obtain ⟨j', i', l'⟩ := x
      simp only [coeff_monomial]
      split_ifs with h1
      · obtain rfl : j = j' := Fin.ext h1
        simp only [coeff_monomial]
        split_ifs with h2
        · obtain rfl : l = l' := Fin.ext h2
          rw [coeff_monomial, if_neg]
          intro h3
          obtain rfl : i = i' := Fin.ext h3
          exact hne rfl
        · simp
      · simp
    · simp
  · refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_monomial_le _).trans ?_
    have := x.1.2; omega
  · refine dW_le_iff.2 fun k => ?_
    rw [finset_sum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    rw [coeff_monomial]
    split_ifs
    · refine (natDegree_monomial_le _).trans ?_
      have := x.2.2.2; omega
    · simp
  · intro z p hp hA
    refine eq_zero_of_dvd w hw {i | p.eval (w i) = f i + z * g i} m _ ?_ ?_
    · intro r hr
      have hr := (mem_filter.1 hr).2
      generalize hQ : (∑ x : (Σ j : Fin (B + 1), Fin (c - D * j) × Fin (H + 1 - j)),
        monomial x.1 (monomial x.2.2 (monomial x.2.1 (e x))) : F[X][X][X]) = Q
      have e1 : evalEval (C z) p Q = evalEval (C z) (p - C (p.eval (w r))) (taylor (y r) Q) := by
        conv_rhs => unfold evalEval
        rw [taylor_eval, eval_eval_eq, hr]
        congr 1
        simp [y]; ring
      rw [e1]
      refine pow_dvd_evalEval _ _ _ _ _ (fun b l => dvd_of_taylor _ _ _ fun a ha => ?_) X_sub_C_dvd_sub_C_eval
      subst hQ
      simp only [map_sum, finset_sum_coeff]
      by_cases hl : l < H + 1 - b
      · rw [← he (r, ⟨⟨b, by omega⟩, ⟨a, ha⟩, ⟨l, hl⟩⟩)]
        refine sum_congr rfl fun x _ => ?_
        rw [mono_smul]
        simp only [taylor_mul, taylor_C, coeff_C_mul]
      · refine sum_eq_zero fun x _ => ?_
        rw [taylor_mono_coeff _ natDegree_linear_le]
        · simp
        · have := x.2.2.2; omega
    · unfold evalEval
      simp only [eval_finset_sum]
      refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun x _ => ?_)
      refine lt_of_le_of_lt degree_le_natDegree (Nat.cast_lt.2 ?_)
      simp only [eval_monomial, eval_mul, eval_pow, eval_C]
      have h1 : (monomial x.2.1 (e x)).natDegree ≤ x.2.1 := natDegree_monomial_le _
      have h2 : (p ^ (x.1 : ℕ)).natDegree ≤ x.1 * D := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp)
      have h3 := natDegree_mul_le (p := monomial x.2.1 (e x) * C z ^ (x.2.2 : ℕ)) (q := p ^ (x.1 : ℕ))
      have h4 := natDegree_mul_le (p := monomial x.2.1 (e x)) (q := C z ^ (x.2.2 : ℕ))
      have h5 : (C z ^ (x.2.2 : ℕ)).natDegree = 0 := by rw [← C_pow, natDegree_C]
      have h6 := x.2.1.2
      have h7 := Nat.mul_le_mul_left m hA
      rw [mul_comm] at h2
      omega
#print axioms interp
end CorrAgreeCount
