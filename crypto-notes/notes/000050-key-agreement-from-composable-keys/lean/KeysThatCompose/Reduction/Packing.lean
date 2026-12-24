import KeysThatCompose.Reduction.Scan

/-!
# Whoever sees a mark notices a swap (Sections 4 and 10.4)

Exchanging the first two letters in every block reverses the cycle, so

    swap, mark  =  mark, swap, mark, mark.

Without the swap, the left side is one mark and the right side is none. A distinguisher that sees the mark is therefore
bound to notice the swap on one side or the other. The two sides start from different tuples, so each tuple uses the
distinguishers of all tuples that differ from it by a few marks. Then tuples that see many marks and still miss the swap
lie far apart, and a packing argument shows that they are rare.
-/

noncomputable section
namespace KeysThatCompose.Reduction
open Finset

variable {n : ℕ} {X : Type} [MulAction (Key n) X] {D : Distinguishers n X ℝ} {δ : ℝ}

/-! ## Marks and the swap -/

/-- The swap of the first two letters. -/
def firstSwap (n : ℕ) : Key n := if h : 2 < n then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

theorem firstSwap_val (large : 2 < n) (p : Fin n) : (firstSwap n p).val = if p.val < 2 then 1 - p.val else p.val := by
  simp only [firstSwap, dite_eq_left large, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
  grind

theorem cycle_val (large : 2 < n) (p : Fin n) : (cycle n p).val = if p.val < 3 then (p.val + 1) % 3 else p.val := by
  rw [cycle, dite_eq_left large, Equiv.Perm.threeCycle_apply (by simp) (by simp) (by simp)]
  simp only [Fin.ext_iff, apply_ite Fin.val]
  grind

theorem three_marks (large : 2 < n) (x : X) : cycle n • cycle n • cycle n • x = x := by
  have : cycle n * (cycle n * cycle n) = 1 := Equiv.ext fun p => Fin.ext <| by
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, cycle_val large]
    grind
  simp only [← mul_smul, this, one_smul]

theorem swap_mark (large : 2 < n) (x : X) : firstSwap n • cycle n • x = cycle n • cycle n • firstSwap n • x := by
  have : firstSwap n * cycle n = cycle n * (cycle n * firstSwap n) := Equiv.ext fun p => Fin.ext <| by
    simp only [Equiv.Perm.mul_apply, cycle_val large, firstSwap_val large]
    grind
  simp only [← mul_smul, this]

/-- One mark on each coordinate in `J`. -/
def marks (J : Finset (Coordinate n)) : Tuple n (Key n) := fun k => if k ∈ J then cycle n else 1

/-- Tuples that differ only by marks before `i` look alike to the distinguisher for `i`. -/
theorem IgnoresMasks.congr (h : IgnoresMasks D) (w : Tuple n X) {i : Coordinate n} {y y' : Tuple n X}
    (differ : ∀ k, y' k = y k ∨ k < i ∧ (y' k = cycle n • y k ∨ y k = cycle n • y' k)) : D w i y' = D w i y := by
  have marked {u u' : Tuple n X} {k} (before : k < i) (here : u' k = cycle n • u k) (rest : ∀ l ≠ k, u' l = u l) :
      D w i u' = D w i u := by
    refine (congrArg _ (funext fun l => ?_)).trans (h.mark w i u k before)
    by_cases same : l = k <;> simp [KeysThatCompose.mark, same, here, rest]
  have replace (S : Finset (Coordinate n)) : D w i (fun k => if k ∈ S then y' k else y k) = D w i y := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S fresh ih =>
      rw [← ih]
      rcases differ k with same | ⟨before, forward | backward⟩
      · exact congrArg _ (funext fun l => by by_cases l = k <;> simp [*])
      · exact marked before (by simp [fresh, forward]) fun l other => by simp [other]
      · exact (marked before (by simp [fresh, backward]) fun l other => by simp [other]).symm
  simpa using replace univ

/-! ## Noticing the swap -/

/-- A set of at most three coordinates. -/
abbrev Few (n : ℕ) : Type := {J : Finset (Coordinate n) // J.card ≤ 3}

/-- Put marks on the coordinates in `J`, and take marks off those in `J'`. -/
def remark (J J' : Few n) (U : Tuple n X) : Tuple n X := (marks J'.1)⁻¹ • marks J.1 • U

/-- Some distinguisher of a nearby tuple notices the swap in `U`, when its own coordinate is marked `f` times after the
swap. The paper calls the other tuples insensitive. -/
def NoticesSwap (D : Distinguishers n X ℝ) (δ : ℝ) (U : Tuple n X) : Prop :=
  ∃ (J J' : Few n) (i : Coordinate n) (f : Fin 3),
    δ ≤ |D (remark J J' U) i (mark i ^ f.val • firstSwap n • U) - D (remark J J' U) i (mark i ^ f.val • U)|

/-- Suppose that `U'` is `U` with a mark on `i` and a few changes of marks before it. If the mark on `i` is seen, then
one of the two tuples notices the swap. -/
theorem noticesSwap_or (large : 2 < n) (h : IgnoresMasks D) {U U' : Tuple n X} {J J' : Few n} {i : Coordinate n}
    (collide : marks J.1 • U = marks J'.1 • U') (only : i ∈ J.1 ∧ i ∉ J'.1) (last : ∀ k, i < k → (k ∈ J.1 ↔ k ∈ J'.1))
    (sees : i ∈ seen D (2 * δ) U) : NoticesSwap D δ U ∨ NoticesSwap D δ U' := by
  have here : U' i = cycle n • U i := by simpa [marks, only] using (congrFun collide i).symm
  have elsewhere (k) (other : k ≠ i) : U' k = U k ∨ k < i ∧ (U' k = cycle n • U k ∨ U k = cycle n • U' k) := by
    have := congrFun collide k
    simp only [Pi.smul_apply', marks, ite_smul, one_smul] at this
    have cancel : cycle n • U k = cycle n • U' k → U k = U' k := smul_left_cancel _
    grind
  have swapped : D U i (mark i ^ 2 • firstSwap n • U') = D U i (mark i • firstSwap n • U) := h.congr U fun k => by
    by_cases other : k = i
    · simp [other, sq, mul_smul, mark, here, swap_mark large, three_marks large]
    · rcases elsewhere k other with eq | ⟨before, eq | eq⟩ <;> simp [mark, swap_mark large, three_marks large, *]
  have unswapped : D U i (mark i ^ 2 • U') = D U i U := h.congr U fun k => by
    by_cases other : k = i
    · simp [other, sq, mul_smul, mark, here, three_marks large]
    · simpa [mark, other] using elsewhere k other
  by_contra neither
  simp only [NoticesSwap, not_or, not_exists, not_le] at neither
  have left := neither.1 J J i 1
  have right := neither.2 J' J i 2
  simp only [remark, ← collide, inv_smul_smul, Fin.val_one, Fin.val_two, pow_one, swapped, unswapped] at left right
  linarith [(mem_filter.1 sees).2, abs_sub_le (D U i (mark i • U)) (D U i (mark i • firstSwap n • U)) (D U i U),
    abs_sub_comm (D U i (mark i • U)) (D U i (mark i • firstSwap n • U))]

/-! ## The packing argument -/

/-- Take tuples that miss the swap, and put a few seen marks on each. Different sets of marks give different results. -/
theorem eq_of_collide (large : 2 < n) (h : IgnoresMasks D) {U U' : Tuple n X} {J J' : Few n}
    (collide : marks J.1 • U = marks J'.1 • U') (hU : ¬NoticesSwap D δ U ∧ J.1 ⊆ seen D (2 * δ) U)
    (hU' : ¬NoticesSwap D δ U' ∧ J'.1 ⊆ seen D (2 * δ) U') : J.1 = J'.1 := by
  by_contra different
  obtain ⟨i, differs, greatest⟩ := exists_max_image {k | ¬(k ∈ J.1 ↔ k ∈ J'.1)} id
    (by simpa [Finset.Nonempty, Finset.ext_iff] using different)
  have last (k) (after : i < k) : k ∈ J.1 ↔ k ∈ J'.1 :=
    not_not.1 fun differs => (greatest k (mem_filter.2 ⟨mem_univ k, differs⟩)).not_gt after
  obtain only | only : i ∈ J.1 ∧ i ∉ J'.1 ∨ i ∈ J'.1 ∧ i ∉ J.1 := by
    have := (mem_filter.1 differs).2
    tauto
  · exact (noticesSwap_or large h collide only last (hU.2 only.1)).elim hU.1 hU'.1
  · exact (noticesSwap_or large h collide.symm only (fun k after => (last k after).symm) (hU'.2 only.1)).elim hU'.1 hU.1

/-- **Tuples that see `n` marks and miss the swap are rare,** since each has its own `n.choose 3` neighbors of the same
probability. -/
theorem rarely_misses_swap (large : 2 < n) (h : IgnoresMasks D) {ν : Law (Tuple n X)}
    (invariant : Invariant (Tuple n (Key n)) ν) :
    (ν.pr fun U => ¬NoticesSwap D δ U ∧ n ≤ #(seen D (2 * δ) U)) * n.choose 3 ≤ 1 := by
  classical
  let Owns (J : Finset (Coordinate n)) (U : Tuple n X) : Prop := ¬NoticesSwap D δ U ∧ J ⊆ seen D (2 * δ) U
  have many (U) (hU : ¬NoticesSwap D δ U ∧ n ≤ #(seen D (2 * δ) U)) :
      n.choose 3 ≤ #{J ∈ powersetCard 3 univ | Owns J U} := by
    refine (Nat.choose_le_choose 3 hU.2).trans ((card_powersetCard _ _).ge.trans (card_le_card fun J hJ => ?_))
    obtain ⟨subset, three⟩ := mem_powersetCard.1 hJ
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ J, three⟩, hU.1, subset⟩
  have unique (V : Tuple n X) : #{J ∈ powersetCard 3 univ | Owns J ((marks J)⁻¹ • V)} ≤ 1 := by
    refine card_le_one.2 fun J hJ J' hJ' => ?_
    rw [mem_filter, mem_powersetCard] at hJ hJ'
    exact eq_of_collide large h (J := ⟨J, hJ.1.2.le⟩) (J' := ⟨J', hJ'.1.2.le⟩) (by simp) hJ.2 hJ'.2
  calc _ = ν.ex fun U => if ¬NoticesSwap D δ U ∧ n ≤ #(seen D (2 * δ) U) then (n.choose 3 : ℝ) else 0 := by
        rw [Law.ex_ite, mul_zero, add_zero]
    _ ≤ ν.ex fun U => (#{J ∈ powersetCard 3 univ | Owns J U} : ℝ) := ν.ex_mono fun U => by
        split_ifs with hU
        exacts [Nat.cast_le.2 (many U hU), Nat.cast_nonneg _]
    _ = ν.ex fun V => (#{J ∈ powersetCard 3 univ | Owns J ((marks J)⁻¹ • V)} : ℝ) := by
        rw [Law.ex_card_filter, Law.ex_card_filter]
        exact sum_congr rfl fun J _ => congrArg (Law.pr · (Owns J)) (invariant (marks J)⁻¹).symm
    _ ≤ 1 := ν.ex_le_const fun V => by exact_mod_cast unique V

end KeysThatCompose.Reduction
