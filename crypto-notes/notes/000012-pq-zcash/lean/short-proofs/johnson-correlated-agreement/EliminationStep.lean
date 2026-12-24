import BivariateDegrees
open Polynomial Finset
namespace CorrAgreeCount
section
variable {R : Type} [CommRing R]
noncomputable def mk {u v : ℕ} (c : Fin u × Fin v → R) : R[X][X] :=
  ∑ x, monomial x.1.val (monomial x.2.val (c x))

theorem mk_coeff {u v : ℕ} (c : Fin u × Fin v → R) (y : Fin u × Fin v) :
    ((mk c).coeff y.1).coeff y.2 = c y := by
  unfold mk
  rw [finset_sum_coeff, finset_sum_coeff, sum_eq_single y]
  · simp
  · intro x _ hx
    rw [coeff_monomial]
    split_ifs with h1
    · rw [coeff_monomial, if_neg]
      intro h2
      exact hx (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · simp
  · simp

theorem mk_deg {u v : ℕ} (c : Fin u × Fin v → R) : (mk c).degree < u := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  unfold mk
  rw [finset_sum_coeff]
  refine sum_eq_zero fun x _ => ?_
  rw [coeff_monomial, if_neg]
  have := x.1.2
  omega

theorem mk_dW {u v : ℕ} (c : Fin u × Fin (v + 1) → R) : dW (mk c) ≤ v := by
  refine dW_le_iff.2 fun k => ?_
  unfold mk
  rw [finset_sum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans (by have := x.2.2; omega)
  · simp

theorem mk_mul {u v : ℕ} (c : Fin u × Fin v → R) (G : R[X][X]) (k l : ℕ) :
    ((mk c * G).coeff k).coeff l
      = ∑ x, c x * ((monomial x.1.val (monomial x.2.val (1 : R)) * G).coeff k).coeff l := by
  unfold mk
  rw [sum_mul, finset_sum_coeff, finset_sum_coeff]
  refine sum_congr rfl fun x _ => ?_
  rw [← coeff_C_mul, ← coeff_C_mul, ← mul_assoc, C_mul_monomial, C_mul_monomial, mul_one]

theorem coeff_mul_zero {p G : R[X][X]} {u b k : ℕ} (hp : p.degree < u) (hG : G.natDegree ≤ b)
    (hk : u + b ≤ k) : (p * G).coeff k = 0 := by
  by_cases h0 : p = 0
  · simp [h0]
  have := (natDegree_lt_iff_degree_lt h0).2 hp
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega))
end

/-- Elimination step of the mutual correlated agreement proof, over any domain R. -/
theorem elim {R : Type} [CommRing R] [IsDomain R] {G N : R[X][X]} (hG : Prime G) (hb : 1 ≤ G.natDegree)
    (hN : ¬ G ∣ N) {h a β : ℕ} (gh : dW G ≤ h) (na : dW N ≤ a) (nb : N.natDegree ≤ β) (S : Finset R)
    (hS : ∀ w ∈ S, ∃ u, evalEval w u G = 0 ∧ evalEval w u N = 0) : #S ≤ h * β + G.natDegree * a := by
  classical
  obtain ⟨b, hbe⟩ : ∃ b, G.natDegree = b + 1 := ⟨G.natDegree - 1, by omega⟩
  rw [hbe]
  set d := h * β + (b + 1) * a with hd
  obtain ⟨c, hc0, hc⟩ := exists_sol (R := R)
    (ι := (Fin β × Fin (d - h + 1)) ⊕ (Fin (b + 1) × Fin (h * β + b * a + 1)))
    (κ := Fin (b + β) × Fin (d + 1))
    (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rcases β with _ | β
      · rw [hd]; nlinarith
      · have : d - h = h * β + (b + 1) * a := by rw [hd, Nat.mul_succ]; omega
        rw [this, hd]; nlinarith)
    (fun k => Sum.elim
      (fun x => ((monomial x.1.val (monomial x.2.val (1 : R)) * G).coeff (k.1 + 1)).coeff k.2)
      (fun x => ((monomial x.1.val (monomial x.2.val (1 : R)) * N).coeff (k.1 + 1)).coeff k.2))
  set p := mk fun x => c (Sum.inl x) with hp
  set q := mk fun x => c (Sum.inr x) with hq
  have pd : p.degree < β := mk_deg _
  have qd : q.degree < (b + 1 : ℕ) := mk_deg _
  have hW : dW (p * G + q * N) ≤ d := by
    refine dW_add_le ?_ ?_
    · rcases Nat.eq_zero_or_pos β with h0 | h0
      · have : p = 0 := by
          subst h0
          ext1 k
          exact (degree_lt_iff_coeff_zero _ _).1 pd k (by omega)
        simp [this, dW]
      · have h1 : h ≤ d := by rw [hd]; nlinarith
        have := mk_dW fun x => c (Sum.inl x)
        have := dW_mul_le p G
        rw [← hp] at *
        omega
    · have := mk_dW fun x => c (Sum.inr x)
      have := dW_mul_le q N
      rw [← hq] at *
      rw [hd, Nat.succ_mul]; omega
  have hr : p * G + q * N = C ((p * G + q * N).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_cases h1 : k ≤ b + β
    · ext l
      by_cases h2 : l ≤ d
      · have := hc (⟨k - 1, by omega⟩, ⟨l, by omega⟩)
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, show k - 1 + 1 = k by omega] at this
        rw [coeff_add, coeff_add, hp, hq, mk_mul, mk_mul, this, coeff_zero]
      · rw [coeff_zero]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (dW_le_iff.1 hW k) (by omega))
    · rw [coeff_add, coeff_mul_zero pd hbe.le (by omega), coeff_mul_zero qd nb (by omega), add_zero]
  set r := (p * G + q * N).coeff 0 with hrd
  have r0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr
    have h1 : G ∣ q * N := ⟨-p, by linear_combination hr⟩
    have h2 : q = 0 := by
      refine eq_zero_of_dvd_of_degree_lt ((hG.dvd_or_dvd h1).resolve_right hN) ?_
      rw [degree_eq_natDegree hG.ne_zero, hbe]; exact qd
    have h3 : p = 0 := by
      rw [h2, zero_mul, add_zero] at hr
      exact (mul_eq_zero.1 hr).resolve_right hG.ne_zero
    apply hc0
    funext x
    rcases x with x | x
    · have := mk_coeff (fun x => c (Sum.inl x)) x
      rw [← hp, h3] at this; simpa using this.symm
    · have := mk_coeff (fun x => c (Sum.inr x)) x
      rw [← hq, h2] at this; simpa using this.symm
  refine le_trans (card_le_degree_of_subset_roots (p := r) ?_) (dW_le_iff.1 hW 0)
  intro w hw
  obtain ⟨u, h1, h2⟩ := hS w hw
  rw [mem_roots r0]
  have := congrArg (evalEval w u) hr
  rw [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, evalEval_C] at this
  simpa using this.symm
#print axioms elim
end CorrAgreeCount
