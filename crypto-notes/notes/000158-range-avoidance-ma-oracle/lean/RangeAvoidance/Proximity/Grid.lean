import Shared.Algebra.Codes.PolishchukSpielman
import Shared.Algebra.Polynomial.Lagrange
import Shared.Probability.Uniform

/-!
# Rows against columns

Each row and each column of a grid comes with a polynomial of low degree. If they agree at most points of the grid, then
most rows belong to one polynomial in two variables. These are Steps 2 to 4 in the proof of Lemma 10.6. The
Polishchuk–Spielman lemma (Lemma 10.3) is proved in the shared library.
-/

noncomputable section

namespace RangeAvoidance

open Polynomial Polynomial.Bivariate Finset

theorem ex_pr_comm {A B : Type} (μ : Law A) (ν : Law B) (E : A → B → Prop) :
    (μ.ex fun a => ν.pr (E a)) = ν.ex fun b => μ.pr (E · b) := by
  classical
  simp only [Law.pr_eq]
  exact Law.ex_comm ..

variable {F U V : Type} [Field F] [Fintype U] [Fintype V] {α : U → F} {γ : V → F} {dX dY : ℕ}

/-- Some polynomial in two variables has the given columns. -/
theorem exists_with_columns (hα : Function.Injective α) {W : U → F[X]} {d : ℕ} (hW : ∀ u, (W u).natDegree ≤ d) :
    ∃ M : F[X][X], M.natDegree ≤ d ∧ (swap M).natDegree ≤ Fintype.card U - 1 ∧ ∀ u, atX (α u) M = W u := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : F[X][X], ∀ j,
      M.coeff j = if j < d + 1 then Lagrange.interpolate univ α fun u => (W u).coeff j else 0 :=
    ⟨_, coeff_sum_fin_monomial (n := d + 1) fun j => Lagrange.interpolate univ α fun u => (W u).coeff j⟩
  refine ⟨M, natDegree_le_iff_coeff_eq_zero.2 fun j lt => by rw [hM, ite_eq_right (by omega)],
    natDegree_le_iff_coeff_eq_zero.2 fun i lt => Polynomial.ext fun j => ?_, fun u => Polynomial.ext fun j => ?_⟩
  · rw [coeff_swap, hM, coeff_zero]
    split
    · exact coeff_eq_zero_of_natDegree_lt ((Lagrange.natDegree_interpolate_le _).trans_lt lt)
    · exact coeff_zero _
  · rw [coeff_atX, hM]
    split
    · exact Lagrange.eval_interpolate_at_node _ hα.injOn (mem_univ u)
    · rw [eval_zero, coeff_eq_zero_of_natDegree_lt ((hW u).trans_lt (by omega))]

variable {R : V → F[X]} {Q : U → F[X]}

/-- A polynomial `E` that vanishes wherever rows and columns disagree locates the errors: all columns on which `E` is not
zero belong to one polynomial `P`. -/
theorem exists_quotient (hα : Function.Injective α) (hγ : Function.Injective γ) (hU : 8 * (dX + 1) ≤ Fintype.card U)
    (hV : 8 * (dY + 1) ≤ Fintype.card V) (hR : ∀ v, (R v).natDegree ≤ dX) (hQ : ∀ u, (Q u).natDegree ≤ dY) {E : F[X][X]}
    (hE : E ≠ 0) (hEX : (swap E).natDegree ≤ Fintype.card U / 4) (hEY : E.natDegree ≤ Fintype.card V / 4)
    (locates : ∀ u v, (R v).eval (α u) ≠ (Q u).eval (γ v) → (atX (α u) E).eval (γ v) = 0) :
    ∃ P : F[X][X], (swap P).natDegree ≤ dX ∧ P.natDegree ≤ dY ∧ ∀ u, atX (α u) E ≠ 0 → atX (α u) P = Q u := by
  classical
  obtain ⟨M, hMY, hMX, column⟩ := exists_with_columns hα (W := fun u => atX (α u) E * Q u) fun u =>
    natDegree_mul_le.trans (Nat.add_le_add ((natDegree_atX_le _ _).trans hEY) (hQ u))
  have low {p : F[X]} (h : p.natDegree < Fintype.card U) : p.degree < #(univ : Finset U) :=
    mem_degreeLT.1 (mem_degreeLT_of_natDegree_lt h)
  have row (v : V) : atX (γ v) (swap M) = atX (γ v) (swap E) * R v := by
    have := natDegree_atX_le (γ v) (swap M)
    have := natDegree_atX_le (γ v) (swap E)
    have := hR v
    refine eq_of_degrees_lt_of_eval_index_eq univ hα.injOn (low (by omega)) (low (natDegree_mul_le.trans_lt (by omega)))
      fun u _ => ?_
    rw [eval_mul, eval_atX_swap, eval_atX_swap, column, eval_mul]
    by_cases same : (R v).eval (α u) = (Q u).eval (γ v)
    · rw [same]
    · rw [locates u v same, zero_mul, zero_mul]
  have cardA : #(univ.image α) = Fintype.card U := card_image_of_injective _ hα
  have cardB : #(univ.image γ) = Fintype.card V := card_image_of_injective _ hγ
  have rows : ∀ y ∈ univ.image γ, ∃ q : F[X], q.natDegree ≤ dX ∧ atX y (swap M) = atX y (swap E) * q := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := mem_image.1 hy
    exact ⟨R v, hR v, row v⟩
  have degX := DividesOnLines.natDegree_le ⟨_, le_rfl, rows⟩ (by rw [swap_swap_apply]; omega)
  obtain ⟨P, rfl, hPX, hPY⟩ := polishchuk_spielman (A := univ.image α) hE hEX hEY (by omega) hMY
    (fun x hx => let ⟨u, _, eq⟩ := mem_image.1 hx; ⟨Q u, hQ u, eq ▸ column u⟩) rows (by
      rw [cardA, cardB]
      have h₁ : 2 * (Fintype.card U / 4 + dX) < Fintype.card U := by omega
      have h₂ : 2 * (Fintype.card V / 4 + dY) < Fintype.card V := by omega
      linarith [Nat.mul_lt_mul_of_pos_right h₁ (show 0 < Fintype.card V by omega),
        Nat.mul_lt_mul_of_pos_right h₂ (show 0 < Fintype.card U by omega)])
  exact ⟨P, hPX, hPY, fun u ne => mul_left_cancel₀ ne ((_root_.map_mul _ _ _).symm.trans (column u))⟩

variable [Nonempty U] [Nonempty V]

/-- The fraction of the grid on which the rows `R` and the columns `Q` disagree. -/
def disagreement (α : U → F) (γ : V → F) (R : V → F[X]) (Q : U → F[X]) : ℝ :=
  (unif V).ex fun v => (unif U).pr fun u => (R v).eval (α u) ≠ (Q u).eval (γ v)

/-- If rows and columns seldom disagree, three quarters of the columns belong to one polynomial. -/
theorem exists_most_columns (hα : Function.Injective α) (hγ : Function.Injective γ) (hU : 8 * (dX + 1) ≤ Fintype.card U)
    (hV : 8 * (dY + 1) ≤ Fintype.card V) (hR : ∀ v, (R v).natDegree ≤ dX) (hQ : ∀ u, (Q u).natDegree ≤ dY)
    (few : disagreement α γ R Q ≤ 1 / 16) :
    ∃ P : F[X][X], (swap P).natDegree ≤ dX ∧ P.natDegree ≤ dY ∧ (unif U).pr (fun u => atX (α u) P ≠ Q u) ≤ 1 / 4 := by
  classical
  let Z : Finset (V × U) := univ.filter fun z => (R z.1).eval (α z.2) ≠ (Q z.2).eval (γ z.1)
  have posU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have hZ : 16 * #Z ≤ Fintype.card (V × U) := by
    rw [disagreement, ← pr_unif_prod fun z : V × U => (R z.1).eval (α z.2) ≠ (Q z.2).eval (γ z.1), pr_unif,
      div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at few
    exact_mod_cast (by linarith : (16 : ℝ) * #Z ≤ Fintype.card (V × U))
  -- There are more monomials than points of disagreement, so some polynomial vanishes at all these points.
  obtain ⟨c, hE, zero⟩ := exists_vanishing (S := range (Fintype.card U / 4 + 1) ×ˢ range (Fintype.card V / 4 + 1))
    (Z := Z.image fun z => (α z.2, γ z.1)) (card_image_le.trans_lt (by
      rw [card_product, card_range, card_range]
      rw [Fintype.card_prod] at hZ
      linarith [Nat.mul_lt_mul'' (show Fintype.card U < 4 * (Fintype.card U / 4 + 1) by omega)
        (show Fintype.card V < 4 * (Fintype.card V / 4 + 1) by omega)]))
  have hEX := natDegree_swap_ofCoeffs_le (c := c) fun _ hm => Nat.le_of_lt_succ (mem_range.1 (mem_product.1 hm).1)
  obtain ⟨P, hPX, hPY, same⟩ := exists_quotient hα hγ hU hV hR hQ hE hEX
    (natDegree_ofCoeffs_le fun _ hm => Nat.le_of_lt_succ (mem_range.1 (mem_product.1 hm).2))
    fun u v ne => zero (α u, γ v) (mem_image.2 ⟨(v, u), mem_filter.2 ⟨mem_univ _, ne⟩, rfl⟩)
  refine ⟨P, hPX, hPY, ?_⟩
  have count := card_le_of_atX_eq_zero hE (S := (univ.filter fun u => atX (α u) P ≠ Q u).image α) fun x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    exact not_not.1 (mt (same u) (mem_filter.1 hu).2)
  rw [card_image_of_injective _ hα] at count
  have : (4 : ℝ) * #(univ.filter fun u => atX (α u) P ≠ Q u) ≤ Fintype.card U := by
    have : 4 * #(univ.filter fun u => atX (α u) P ≠ Q u) ≤ Fintype.card U := by omega
    exact_mod_cast this
  rw [pr_unif, div_le_iff₀ posU]
  linarith

/-- A row that does not belong to that polynomial disagrees with half of the columns, so there are few such rows. -/
theorem few_other_rows (hα : Function.Injective α) (hU : 8 * (dX + 1) ≤ Fintype.card U) (hR : ∀ v, (R v).natDegree ≤ dX)
    {P : F[X][X]} (hP : (swap P).natDegree ≤ dX) (most : (unif U).pr (fun u => atX (α u) P ≠ Q u) ≤ 1 / 4) :
    (unif V).pr (fun v => R v ≠ atX (γ v) (swap P)) ≤ 2 * disagreement α γ R Q := by
  classical
  rw [disagreement, ← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun v => mul_nonneg zero_le_two (Law.pr_nonneg ..)) fun v ne => ?_
  have roots : (unif U).pr (fun u => (R v).eval (α u) = (atX (γ v) (swap P)).eval (α u)) ≤ 1 / 8 := by
    have count := (card_filter_eval_comp_eq_zero_le (sub_ne_zero.2 ne) (s := univ) hα.injOn).trans
      ((natDegree_sub_le _ _).trans (max_le (hR v) ((natDegree_atX_le _ _).trans hP)))
    simp only [eval_sub, sub_eq_zero] at count
    have : (8 : ℝ) * #(univ.filter fun u => (R v).eval (α u) = (atX (γ v) (swap P)).eval (α u)) ≤ Fintype.card U := by
      exact_mod_cast (by omega)
    rw [pr_unif, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    linarith
  have := (unif U).pr_le_add (E := fun u => ¬(R v).eval (α u) = (atX (γ v) (swap P)).eval (α u))
    (F := fun u => atX (α u) P ≠ Q u) (G := fun u => (R v).eval (α u) ≠ (Q u).eval (γ v)) fun u h =>
      (ne_or_eq _ _).imp_right fun eq => by rwa [eval_atX_swap, eq] at h
  rw [Law.pr_not] at this
  linarith

/-- **Rows against columns.** Two grids `f false` and `f true` have the same columns `Q`. If each is within `δ` of its rows and
of these columns, then all but `4 δ` of the rows of each belong to one polynomial. -/
theorem exists_most_rows {γ : Bool → V → F} {R : Bool → V → F[X]} {f : Bool → U → V → F} {δ : ℝ}
    (hα : Function.Injective α) (hγ : Function.Injective (γ false)) (hU : 8 * (dX + 1) ≤ Fintype.card U)
    (hV : 8 * (dY + 1) ≤ Fintype.card V) (hR : ∀ s v, (R s v).natDegree ≤ dX) (hQ : ∀ u, (Q u).natDegree ≤ dY)
    (rows : ∀ s, ((unif V).ex fun v => (unif U).pr fun u => f s u v ≠ (R s v).eval (α u)) ≤ δ)
    (columns : ∀ s, ((unif U).ex fun u => (unif V).pr fun v => f s u v ≠ (Q u).eval (γ s v)) ≤ δ) (small : δ ≤ 1 / 32) :
    ∃ P : F[X][X], (swap P).natDegree ≤ dX ∧ P.natDegree ≤ dY ∧
      ∀ s, (unif V).pr (fun v => R s v ≠ atX (γ s v) (swap P)) ≤ 4 * δ := by
  have few (s : Bool) : disagreement α (γ s) (R s) Q ≤ δ + δ := by
    refine le_trans ?_ (add_le_add (rows s) ((ex_pr_comm ..).ge.trans (columns s)))
    rw [← Law.ex_add]
    exact Law.ex_mono _ fun v => Law.pr_le_add _ fun u ne => (ne_or_eq _ _).imp_right fun eq => by rwa [← eq] at ne
  obtain ⟨P, hPX, hPY, most⟩ := exists_most_columns hα hγ hU hV (hR false) hQ (by linarith [few false])
  exact ⟨P, hPX, hPY, fun s => (few_other_rows hα hU (hR s) hPX most).trans (by linarith [few s])⟩

/-- The degree of `P(X, q(X))`. -/
theorem natDegree_eval_le {P : F[X][X]} {q : F[X]} {d : ℕ} (hX : (swap P).natDegree ≤ dX) (hY : P.natDegree ≤ dY)
    (hq : q.natDegree ≤ d) : (P.eval q).natDegree ≤ dX + dY * d := by
  rw [eval_eq_sum_range]
  exact natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans (Nat.add_le_add
    ((natDegree_coeff_le P j).trans hX) (natDegree_pow_le.trans (Nat.mul_le_mul (by have := mem_range.1 hj; omega) hq)))

end RangeAvoidance
