import List123.Nullstellensatz
import List123.PermanentAsCoefficient
import List123.Statements

/-!
# The bounds are exact

Three weights are needed, the bounds `2k - 1` and `r² - r + 1` are exact, and characteristic zero is essential. The examples
also show that the conclusions of the three main theorems are not true for any trivial reason.
-/

open Finset

namespace List123

/-! ## An isolated edge, and the triangle -/

theorem isolated_edges_fail : IsolatedEdgesFail := by
  intro V _ G _ y hne u v adj
  have leaf {u v : V} (adj : G.Adj u v) (h : G.degree u < 2) : vertexSum G y u = y s(u, v) := by
    have : {v} = G.neighborFinset u := eq_of_subset_of_card_le (by simpa using adj) (Nat.le_of_lt_succ h)
    rw [vertexSum, ← this, sum_singleton]
  by_contra! h
  exact hne u v adj (by rw [leaf adj h.1, leaf adj.symm h.2, Sym2.eq_swap])

theorem noIsolatedEdge_triangle : NoIsolatedEdge (⊤ : SimpleGraph (Fin 3)) := by
  unfold NoIsolatedEdge
  decide

theorem triangle_needs_three : TriangleNeedsThree := by
  classical
  intro L y hy hne
  have sums (u) : vertexSum ⊤ y u = y s(u, 0) + y s(u, 1) + y s(u, 2) - y s(u, u) := by
    have : (⊤ : SimpleGraph (Fin 3)).neighborFinset u = univ.erase u := by ext; simp [eq_comm]
    rw [vertexSum, this, sum_erase_eq_sub (mem_univ u), Fin.sum_univ_three]
  have swap (u v) : y s(u, v) = y s(v, u) := congrArg y Sym2.eq_swap
  -- If two edges had the same weight, then the ends of the third would have the same sum.
  refine two_lt_card.2 ⟨_, hy s(0, 1) (by simp), _, hy s(0, 2) (by simp), _, hy s(1, 2) (by simp),
    fun h => hne 1 2 (by decide) ?_, fun h => hne 0 2 (by decide) ?_, fun h => hne 0 1 (by decide) ?_⟩
  all_goals
    rw [sums, sums]
    linarith [swap 0 1, swap 0 2, swap 1 2]

/-! ## The example of Linial and Radhakrishnan -/

variable (K : Type*) [Field K]

/-- There are `n` pairs of variables. The first form is the sum of all the variables, and each pair has its difference. -/
def pairedForms (n : ℕ) : Matrix (Fin (n + 1)) (Fin n × Bool) K :=
  .of (Fin.cons (fun _ => 1) fun k => Pi.single (k, true) 1 - Pi.single (k, false) 1)

variable {K} {n : ℕ}

theorem occurring_pairedForms_of_zero_mem {J : Finset (Fin (n + 1))} (h : 0 ∈ J) : occurring (pairedForms K n) J = univ :=
  eq_univ_of_forall fun _ => mem_occurring.2 ⟨0, h, by simp [pairedForms]⟩

/-- Any proper subset of the forms has two variables for each form. -/
theorem two_mul_card_le_occurring_pairedForms {J : Finset (Fin (n + 1))} (hJ : J ≠ univ) :
    2 * #J ≤ #(occurring (pairedForms K n) J) := by
  by_cases h : 0 ∈ J
  · have : #J < n + 1 := by simpa using card_lt_card (ssubset_univ_iff.2 hJ)
    simp only [occurring_pairedForms_of_zero_mem h, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · obtain ⟨J, -, rfl⟩ := (subset_image_iff (s := univ) (f := Fin.succ) (t := J)).1 fun j hj =>
      mem_image.2 ⟨j.pred (ne_of_mem_of_not_mem hj h), mem_univ _, Fin.succ_pred _ _⟩
    calc 2 * #(J.image Fin.succ) ≤ #(J ×ˢ (univ : Finset Bool)) := by simpa [mul_comm] using card_image_le
      _ ≤ _ := card_le_card fun ⟨k, b⟩ hk =>
        mem_occurring.2 ⟨k.succ, mem_image_of_mem _ (mem_product.1 hk).1, by cases b <;> simp [pairedForms]⟩

/-- If the two bits of each of `n` pairs differ, then their total is `n`. -/
theorem not_canBeMet_pairedForms [DecidableEq K] :
    ¬ CanBeMet (pairedForms K n) (Fin.cons n fun _ => 0) fun _ => {0, 1} := by
  rintro ⟨y, hy, hne⟩
  have pair (k : Fin n) : y (k, true) + y (k, false) = 1 := by
    have differ : y (k, true) - y (k, false) ≠ 0 := by
      simpa [pairedForms, dotProduct, sub_mul, Pi.single_apply] using hne k.succ
    simp only [mem_insert, mem_singleton] at hy
    rcases hy (k, true) with h | h <;> rcases hy (k, false) with h' | h' <;> simp [h, h'] at differ ⊢
  exact hne 0 (by simp [pairedForms, dotProduct, Fintype.sum_prod_type, pair])

theorem criterion_is_sharp : CriterionIsSharp := by
  classical
  intro K _ m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have spare (J) : spareValues (pairedForms K n) (fun _ => {0, 1}) J = #(occurring (pairedForms K n) J) := by
    simp [spareValues]
  refine ⟨_, inferInstance, pairedForms K n, _, _, fun _ => card_pair zero_ne_one, ?_, fun J hJ => ?_,
    not_canBeMet_pairedForms⟩
  · simp [spare, occurring_pairedForms_of_zero_mem, mul_add, mul_comm n]
  · rw [spare]
    exact (Nat.sub_le _ 1).trans (two_mul_card_le_occurring_pairedForms hJ)

/-- The same example shows that the bound in Theorem 6.1 is exact. A nonzero permanent with all the rows would be a squarefree
monomial, and then the conditions could be met. -/
theorem nonzero_permanent_is_sharp (n : ℕ) : ∃ A : Matrix (Fin (n + 1)) (Fin n × Bool) K,
    #(occurring A univ) = 2 * n ∧ (∀ J ≠ univ, 2 * #J ≤ #(occurring A J)) ∧ ¬ HasFullPermanentRank A := by
  classical
  refine ⟨pairedForms K n, by simp [occurring_pairedForms_of_zero_mem, mul_comm n],
    fun _ => two_mul_card_le_occurring_pairedForms, fun ⟨cols, per⟩ => ?_⟩
  have squarefree : HasMonomialDividing (∏ j, rowForm (pairedForms K n) j) fun _ => 1 := by
    refine ⟨picked cols, by rwa [coeff_prod_rowForm_eq_permanent], fun i => ?_⟩
    rw [picked_apply]
    exact card_le_one.2 fun j hj j' hj' => cols.injective ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm)
  obtain ⟨y, hy, hne⟩ := squarefree.exists_ne (Fin.cons n fun _ => 0) (fun _ => {0, 1}) (by simp)
  exact not_canBeMet_pairedForms ⟨y, hy, fun j => hne j (mem_univ j)⟩

/-! ## Characteristic `p` -/

variable {p : ℕ} [CharP K p]

/-- In the all-ones matrix of order `p + 1`, the determinant takes at most one row. The permanent that remains is `p!` or
`(p + 1)!`, and both vanish. -/
theorem not_splits_allOnes (hp : 0 < p) : ¬ Splits (Matrix.of fun _ _ : Fin (p + 1) => (1 : K)) := by
  rintro ⟨k, l, rows, cols, det, per⟩
  have order : k + l = p + 1 := by simpa using Fintype.card_congr rows
  have hk : k ≤ 1 := by
    by_contra h
    exact det (Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp) rfl)
  have : (l.factorial : K) = 0 := (CharP.cast_eq_zero_iff K p _).2 (Nat.dvd_factorial hp (by omega))
  exact per (by simpa [Matrix.permanent, Fintype.card_perm] using this)

/-- A sum of bits cannot avoid all the `p` residues, however many bits there are. -/
theorem not_canBeMet_allOnes [DecidableEq K] (hp : 0 < p) :
    ¬ CanBeMet (Matrix.of fun (_ : Fin p) (_ : Fin n) => (1 : K)) (fun j => (j : ℕ)) fun _ => {0, 1} := by
  rintro ⟨y, hy, hne⟩
  have bit (i) : ∃ b : ℕ, y i = b := (mem_insert.1 (hy i)).elim (fun h => ⟨0, by simpa⟩) fun h => ⟨1, by simpa using h⟩
  choose b hb using bit
  exact hne ⟨(∑ i, b i) % p, Nat.mod_lt _ hp⟩ (by simp [dotProduct, hb, ← CharP.cast_eq_mod K p])

/-- Theorem 6.1 is false too: with `p` rows of ones, however long, every full permanent is `p!`. -/
theorem not_hasFullPermanentRank_allOnes (hp : 0 < p) :
    ¬ HasFullPermanentRank (Matrix.of fun (_ : Fin p) (_ : Fin n) => (1 : K)) := by
  rintro ⟨cols, per⟩
  have : (p.factorial : K) = 0 := (CharP.cast_eq_zero_iff K p _).2 (Nat.dvd_factorial hp le_rfl)
  exact per (by simpa [Matrix.permanent, Fintype.card_perm] using this)

theorem fails_modulo_primes : FailsModuloPrimes := by
  classical
  intro K _ p _ hp
  refine ⟨fun h => not_splits_allOnes (K := K) hp.pos (h _ _ ⟨1, fun _ => one_ne_zero⟩), fun h => ?_⟩
  refine not_canBeMet_allOnes (K := K) (n := 2 * p) hp.pos (h _ _ _ _ _ (by simp) fun J ⟨j, hj⟩ => ?_)
  have all : occurring (Matrix.of fun (_ : Fin p) (_ : Fin (2 * p)) => (1 : K)) J = univ :=
    eq_univ_of_forall fun _ => mem_occurring.2 ⟨j, hj, one_ne_zero⟩
  have : #J ≤ p := by simpa using card_le_univ J
  calc 2 * #J - 1 ≤ 2 * p := by omega
    _ = _ := by simp [spareValues, all]

/-! ## The example of Bennett et al. -/

open Configuration in
/-- The vertices are the incident point–line pairs, and each point and each line gives an edge. The sum at a pair is the weight
of its point plus the weight of its line. Any two points lie on a line, so all the points have different weights. -/
theorem strong_weighting_is_sharp : StrongWeightingIsSharp := by
  classical
  rintro P L _ _ _ _ r rfl
  have := Fintype.ofFinite P
  have := Fintype.ofFinite L
  let H : P ⊕ L → Finset {x : P × L // x.1 ∈ x.2} :=
    Sum.elim (fun p => univ.filter fun x => x.1.1 = p) fun l => univ.filter fun x => x.1.2 = l
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, H, ?_, fun u v h => ?_, fun S y hy hne => ?_⟩
  · rintro (p | l)
    · rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card, ← card_univ]
      refine (card_bij (fun l _ => ⟨(p, l.1), l.2⟩) (by simp [H]) (by simp) ?_).symm
      rintro ⟨⟨q, l⟩, h⟩ hq
      obtain rfl : q = p := by simpa [H] using hq
      exact ⟨⟨l, h⟩, mem_univ _, rfl⟩
    · rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card, ← card_univ]
      refine (card_bij (fun p _ => ⟨(p.1, l), p.2⟩) (by simp [H]) (by simp) ?_).symm
      rintro ⟨⟨p, m⟩, h⟩ hm
      obtain rfl : m = l := by simpa [H] using hm
      exact ⟨⟨p, h⟩, mem_univ _, rfl⟩
  · exact Subtype.ext (Prod.ext (by simpa [H] using (h (.inl v.1.1)).2) (by simpa [H] using (h (.inr v.1.2)).2))
  · have sum (x) : hyperSum H y x = y (.inl x.1.1) + y (.inr x.1.2) := by
      simp [hyperSum, H, sum_filter, Fintype.sum_sum_type]
    have inj : Function.Injective fun p => y (.inl p) := fun p q h => by_contra fun ne =>
      hne (.inr (HasLines.mkLine ne)) ⟨(p, _), (HasLines.mkLine_ax ne).1⟩ (by simp [H])
        ⟨(q, _), (HasLines.mkLine_ax ne).2⟩ (by simp [H]) (by simp [ne]) (by simpa [sum] using h)
    have := card_le_card_of_injOn (s := univ) _ (fun p _ => hy (.inl p)) inj.injOn
    rw [card_univ, ProjectivePlane.card_points P L] at this
    rw [add_sq]
    omega

end List123
