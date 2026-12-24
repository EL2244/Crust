import Nechiporuk.Permanent.SquareZero

/-!
# A sum of permanents over Boolean variables is one permanent (Lemma 9.6)

We take Valiant's lemma in the form in which each *row* depends on one Boolean variable: row `i` comes from `M true` or
from `M false`, according to the value of its variable. Every row gets a switch that chooses between its two versions. The
switches of one variable stand in a ring, which forces them to agree. The ring takes the place of the paper's rosette, and
the switch that of its iff-coupling. As there, the gadget needs the constant 1/2.
-/

noncomputable section

namespace Nechiporuk.Permanent

open Finset Function

variable {V W R : Type} [Fintype V] [DecidableEq V] [CommRing R]

/-! ## Rings -/

/-- Every finite set can be arranged in a ring. -/
private theorem exists_ring (T : Type) [Fintype T] :
    ∃ next : Equiv.Perm T, ∀ e : T → Bool, (∀ t, e (next t) = e t) → ∀ t t', e t = e t' := by
  obtain ⟨next, cycle, -⟩ := (Set.countable_univ (α := T)).exists_cycleOn
  refine ⟨next, fun e agree t t' => ?_⟩
  obtain ⟨n, rfl⟩ := cycle.exists_pow_eq' Set.finite_univ (Set.mem_univ t) (Set.mem_univ t')
  exact (congrFun (iterate_invariant (funext agree) n) t).symm

omit [DecidableEq V] in
/-- Put the rows of each variable in a ring. Then the switches come from an assignment to the variables exactly if each
agrees with the next. -/
theorem exists_rings (var : V → W) :
    ∃ next : Equiv.Perm V, ∀ e : V → Bool, (∀ i, e (next i) = e i) ↔ ∃ value : W → Bool, value ∘ var = e := by
  classical
  choose ring agree using fun w => exists_ring {i // var i = w}
  refine ⟨(Equiv.sigmaFiberEquiv var).permCongr (Equiv.sigmaCongrRight ring), fun e => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨fun w => ∃ i, var i = w ∧ e i, funext fun i => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ?_)⟩
    refine ⟨fun ⟨j, same, hj⟩ => ?_, fun hi => ⟨i, rfl, hi⟩⟩
    have local_agreement (w : W) : ∀ t, e (ring w t) = e t := by rintro ⟨t, rfl⟩; exact h t
    exact (agree (var i) (e ·) (local_agreement _) ⟨i, rfl⟩ ⟨j, same⟩).trans hj
  · rintro ⟨value, rfl⟩ i
    exact congrArg value (ring (var i) ⟨i, rfl⟩).2

omit [DecidableEq V] in
/-- A switch takes its own token if it is on, and the next one's token if it is off. No token is taken twice exactly if every
switch agrees with the next. -/
theorem tokens_injective_iff (next : Equiv.Perm V) (e : V → Bool) :
    (Injective fun i => if e i then i else next i) ↔ ∀ i, e (next i) = e i := by
  have := next.injective
  refine ⟨fun h i => ?_, fun h i j => by grind⟩
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 h (next i)
  have := @h i (next i)
  grind

/-! ## The matrix -/

/-- The matrix whose row `i` comes from `M (e i)`. -/
def switch (M : Bool → Matrix V V R) (e : V → Bool) : Matrix V V R := .of fun i j => M (e i) i j

/-- Valiant's matrix. The first two rows of blocks hold both versions of each row, and give each a spare column to which
it can retire. The last two are the switches. A switch blocks one of the two spare columns, and takes a token from the
last block. -/
def valiantMatrix (half : R) (next : Equiv.Perm V) (M : Bool → Matrix V V R) : Matrix (Fin 4 × V) (Fin 4 × V) R :=
  .of fun p q =>
    let diag (a : R) := if p.2 = q.2 then a else 0
    let ring : R := if next p.2 = q.2 then 1 else 0
    !![M true p.2 q.2,  diag 1,    0,            0;
       M false p.2 q.2, 0,         diag 1,       0;
       0,               diag half, diag (-half), diag 1 + ring;
       0,               diag half, diag half,    diag 1 - ring] p.1 q.1

/-- Its permanent is the sum over the settings in which every switch agrees with the next. -/
theorem permanent_valiantMatrix {half : R} (two : 2 * half = 1) (next : Equiv.Perm V) (M : Bool → Matrix V V R) :
    (valiantMatrix half next M).permanent = ∑ e with ∀ i, e (next i) = e i, (switch M e).permanent := by
  refine permanent_eq_of_prod_rows fun Z _ _ x square => ?_
  let row (b : Bool) (i : V) : Z := ∑ j, M b i j • x (0, j)
  let spare (b : Bool) (i : V) : Z := if b then x (1, i) else x (2, i)
  -- The two rows of a switch multiply to a difference of two squares, in which only the mixed terms are left.
  have four_rows (i : V) : ∏ a, ∑ q, valiantMatrix half next M (a, i) q • x q =
      ∑ b, row b i * (row (!b) i + spare (!b) i) * spare b i * x (3, if b then i else next i) := by
    have pair : (half • x (1, i) + -(half • x (2, i)) + (x (3, i) + x (3, next i))) *
        (half • x (1, i) + half • x (2, i) + (x (3, i) - x (3, next i))) =
        x (1, i) * x (3, i) + x (2, i) * x (3, next i) := by
      have two' : 2 * algebraMap R Z half = 1 := by rw [← map_one (algebraMap R Z), ← two, two_mul, two_mul, map_add]
      simp only [Algebra.smul_def]
      linear_combination algebraMap R Z half ^ 2 * (square (1, i) - square (2, i)) + square (3, i) - square (3, next i) +
        (x (1, i) * x (3, i) + x (2, i) * x (3, next i)) * two'
    simp [valiantMatrix, Fin.prod_univ_four, Fintype.sum_prod_type, Fin.sum_univ_four, add_smul, sub_smul, sum_add_distrib,
      row, spare]
    generalize ∑ j, M true i j • x (0, j) = first, ∑ j, M false i j • x (0, j) = second
    linear_combination (first + x (1, i)) * (second + x (2, i)) * pair +
      (second + x (2, i)) * x (3, i) * square (1, i) + (first + x (1, i)) * x (3, next i) * square (2, i)
  -- The chosen rows use up the original columns, so the other versions must retire.
  have retire (e : V → Bool) (s : Finset V) :
      (∏ j, x (0, j)) * ∏ i ∈ s, (row (e i) i + spare (e i) i) = (∏ j, x (0, j)) * ∏ i ∈ s, spare (e i) i := by
    have full (j : V) : (∏ j, x (0, j)) * x (0, j) = 0 := by
      rw [← prod_erase_mul _ _ (mem_univ j), mul_assoc, square, mul_zero]
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons i s _ ih =>
      have : (∏ j, x (0, j)) * row (e i) i = 0 := by simp [row, mul_sum, full]
      rw [prod_cons, prod_cons]
      linear_combination spare (e i) i * ih + (∏ i ∈ s, (row (e i) i + spare (e i) i)) * this
  rw [Fintype.prod_prod_type_right, prod_congr rfl fun i _ => four_rows i, Fintype.prod_sum, sum_filter, sum_smul]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_mul_distrib, ← tokens_injective_iff]
  split_ifs with agree
  · have chosen : ∏ i, row (e i) i = _ := prod_rows (fun j => square (0, j)) (switch M e)
    have spares : (∏ i, spare (!e i) i) * ∏ i, spare (e i) i = (∏ i, x (1, i)) * ∏ i, x (2, i) := by
      simp only [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by cases e i <;> simp [spare, mul_comm]
    rw [(Finite.injective_iff_bijective.1 agree).prod_comp fun i => x (3, i), chosen, smul_mul_assoc, retire (!e ·),
      smul_mul_assoc, smul_mul_assoc, mul_assoc (∏ j, x (0, j)), spares, Fintype.prod_prod_type, Fin.prod_univ_four,
      ← mul_assoc]
  · rw [prod_comp_eq_zero (x := fun j => x (3, j)) (fun j => square _) agree, mul_zero, zero_smul]

/-- **Lemma 9.6 (Valiant).** Let row `i` depend on the variable `var i`, and let every variable have a row. The sum of the
permanents over all assignments is the permanent of a matrix of four times the order. -/
theorem valiant [Fintype W] [DecidableEq W] {half : R} (two : 2 * half = 1) {var : V → W} (onto : Surjective var) :
    ∃ next, ∀ M, (valiantMatrix half next M).permanent = ∑ value : W → Bool, (switch M (value ∘ var)).permanent := by
  obtain ⟨next, rings⟩ := exists_rings var
  refine ⟨next, fun M => (permanent_valiantMatrix two next M).trans (sum_bij (fun value _ => value ∘ var) ?_ ?_ ?_ ?_).symm⟩
  · exact fun value _ => mem_filter.2 ⟨mem_univ _, (rings _).2 ⟨value, rfl⟩⟩
  · exact fun _ _ _ _ same => onto.injective_comp_right same
  · exact fun e he => ((rings e).1 (mem_filter.1 he).2).imp fun _ h => ⟨mem_univ _, h⟩
  · exact fun _ _ => rfl

omit [Fintype V] in
/-- Each entry of `M true` and `M false` stands in one place of Valiant's matrix, and the other entries are constants. -/
theorem valiantMatrix_congr {half : R} {next : Equiv.Perm V} {M M' : Bool → Matrix V V R} {p q : Fin 4 × V}
    (h : ∀ b : Bool, p.1 = (if b then 0 else 1) → q.1 = 0 → M b p.2 q.2 = M' b p.2 q.2) :
    valiantMatrix half next M p q = valiantMatrix half next M' p q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨c, j⟩ := q
  fin_cases a <;> fin_cases c <;> first | rfl | exact h true rfl rfl | exact h false rfl rfl

end Nechiporuk.Permanent
