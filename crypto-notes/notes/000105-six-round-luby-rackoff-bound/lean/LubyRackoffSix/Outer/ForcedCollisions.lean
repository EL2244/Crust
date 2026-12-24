import LubyRackoffSix.Outer.FirstRound

/-!
# How often an equation forces a collision

The number `C` counts pairs of `l`-collisions `(i, i')` and `(j, j')` with equal values. The paper splits it into three parts
`C₁`, `C₂` and `C₃`. Here each part omits a condition, such as `r i ≠ r j`, so it may be larger than the paper's. Their means are
bounded over the last round (which gives `r`) or over the first (which gives `l`).
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {G H K ι V : Type} [Group G] [Fintype ι] {a r : ι → G} {l : ι → H} {N : ℝ}

/-! ## The three parts -/

/-- Half of `C₁`: the second collision is the trivial one `(j, j)`. -/
def forcedByOne (a : ι → G) (l : ι → H) (r : ι → G) : ℝ :=
  ∑ i, ∑ i', 𝟙[i ≠ i' ∧ l i = l i'] * ∑ j, 𝟙[r j = a i' * (a i)⁻¹ * r i]

/-- `C₂`: two non-trivial collisions on different pairs of words `a`. -/
def forcedByTwo (a : ι → G) (l : ι → H) (r : ι → G) : ℝ :=
  ∑ i, ∑ i', ∑ j, ∑ j', 𝟙[a i' * (a i)⁻¹ * r i = a j' * (a j)⁻¹ * r j] *
    (𝟙[i ≠ i' ∧ j ≠ j' ∧ s(a i, a i') ≠ s(a j, a j')] * 𝟙[l i = l i' ∧ l j = l j'])

/-- `C₃`: the second collision has the same two words `a` in the opposite order, so that `j` determines `j'`. -/
def forcedByReversal (a : ι → G) (l : ι → H) (r : ι → G) : ℝ :=
  ∑ i, ∑ i', 𝟙[i ≠ i' ∧ l i = l i'] * ∑ j, 𝟙[a i' = a j ∧ i ≠ j ∧ r j = (a i' * (a i)⁻¹) ^ 2 * r i]

private theorem sum_ind_block_le_one {A B : Type} {a : ι → A} {l : ι → B} (h : Distinct a l) (x : A) (y : B) :
    ∑ k, 𝟙[a k = x ∧ y = l k] ≤ 1 :=
  sum_ind_le_one fun _ _ hj hk => h.eq (hj.1.trans hk.1.symm) (hj.2.symm.trans hk.2)

/-- `C ≤ C₁ + C₃ + C₂`. -/
theorem forcedCollisions_le (h : Distinct a l) (r : ι → G) :
    forcedCollisions a l r ≤ 2 * forcedByOne a l r + forcedByReversal a l r + forcedByTwo a l r := by
  let one (i i' j j' : ι) : Prop := (i ≠ i' ∧ l i = l i') ∧ r j = a i' * (a i)⁻¹ * r i ∧ j = j'
  let reversal (i i' j j' : ι) : Prop :=
    (i ≠ i' ∧ l i = l i') ∧ (a i' = a j ∧ i ≠ j ∧ r j = (a i' * (a i)⁻¹) ^ 2 * r i) ∧ a j' = a i ∧ l j = l j'
  let two (i i' j j' : ι) : Prop := a i' * (a i)⁻¹ * r i = a j' * (a j)⁻¹ * r j ∧
    (i ≠ i' ∧ j ≠ j' ∧ s(a i, a i') ≠ s(a j, a j')) ∧ l i = l i' ∧ l j = l j'
  let count (P : ι → ι → ι → ι → Prop) : ℝ := ∑ i, ∑ i', ∑ j, ∑ j', 𝟙[P i i' j j']
  have cases i i' j j' : l i = l i' ∧ l j = l j' ∧ a i' * (a i)⁻¹ * r i = a j' * (a j)⁻¹ * r j ∧ r i ≠ r j →
      (one i i' j j' ∨ one j j' i i') ∨ reversal i i' j j' ∨ two i i' j j' := by
    rintro ⟨hi, hj, value, ne⟩
    by_cases ti : i = i' <;> by_cases tj : j = j'
    · exact (ne (by simpa [← ti, ← tj] using value)).elim
    · exact .inl (.inr ⟨⟨tj, hj⟩, by simpa [← ti] using value, ti⟩)
    · exact .inl (.inl ⟨⟨ti, hi⟩, by simpa [← tj] using value.symm, tj⟩)
    by_cases reversed : a i = a j' ∧ a i' = a j
    · refine .inr (.inl ⟨⟨ti, hi⟩, ⟨reversed.2, mt (congrArg r) ne, ?_⟩, reversed.1.symm, hj⟩)
      rw [pow_two, mul_assoc, value, reversed.1, reversed.2]
      simp [mul_assoc]
    · refine .inr (.inr ⟨value, ⟨ti, tj, fun e => ne ?_⟩, hi, hj⟩)
      simpa [(Sym2.eq_iff.1 e).resolve_right reversed] using value
  have split : forcedCollisions a l r ≤ count one + count (fun i i' j j' => one j j' i i') + (count reversal + count two) := by
    simp only [count, ← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun i' _ => sum_le_sum fun j _ => sum_le_sum fun j' _ =>
      ((ind_mono (cases i i' j j')).trans (ind_or_le _ _)).trans (add_le_add (ind_or_le _ _) (ind_or_le _ _))
  have symmetric : count (fun i i' j j' => one j j' i i') = count one := by
    simpa only [Fintype.sum_prod_type] using sum_comm (s := univ) (t := univ) (f := fun p p' : ι × ι => 𝟙[one p'.1 p'.2 p.1 p.2])
  have count_one : count one = forcedByOne a l r := by
    simp only [count, one, forcedByOne, ind_and, ← mul_sum, sum_ind_eq', mul_one]
  have count_two : count two = forcedByTwo a l r := by simp only [count, two, forcedByTwo, ← ind_and]
  have count_reversal : count reversal ≤ forcedByReversal a l r := by
    refine sum_le_sum fun i _ => sum_le_sum fun i' _ => (sum_le_sum fun j _ => ?_).trans (mul_sum _ _ _).ge
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (mul_nonneg (ind_nonneg _) (ind_nonneg _))
      (sum_ind_block_le_one h (a i) (l j)))
    simp only [reversal, mul_sum, ← ind_and, and_assoc]
  linarith

/-- In `C₃` the queries `i` and `j` determine `i'` as well. -/
theorem forcedByReversal_le (h : Distinct a l) (r : ι → G) :
    forcedByReversal a l r ≤ ∑ i, ∑ j, 𝟙[i ≠ j ∧ r j = (a j * (a i)⁻¹) ^ 2 * r i] := by
  refine sum_le_sum fun i _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => le_trans ?_ (mul_le_of_le_one_right (ind_nonneg _) (sum_ind_block_le_one h (a j) (l i)))
  simp only [mul_sum, ← ind_and]
  exact sum_le_sum fun i' _ => ind_mono fun ⟨collide, same, rest⟩ => ⟨same ▸ rest, same, collide.2⟩

/-! ## The mean over the last round -/

/-- In `C₁` and `C₃` a non-trivial collision prescribes the quotient of `r j` and `r i`, which leaves about one choice of `j`. -/
theorem ex_forcedByOne_add_reversal_le [Fintype G] [Fintype K] {w : ι → G} {b : ι → K} (h : Distinct w b) (pos : 0 < N)
    (large : N ≤ Fintype.card G) (a : ι → G) (l : ι → H) :
    ((nextWords w b).ex fun r => 2 * forcedByOne a l r + forcedByReversal a l r) ≤
      3 * (1 + Fintype.card ι / N) * agreements l := by
  have one : ((nextWords w b).ex fun r => forcedByOne a l r) ≤ agreements l * (1 + Fintype.card ι / N) := by
    simp only [forcedByOne, Law.ex_sum, Law.ex_const_mul, ex_ind, agreements_eq_sum, sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun i' _ => ind_mul_le_ind_mul fun _ => sum_pr_eq_mul_le h pos large i _
  have reversal : ((nextWords w b).ex fun r => forcedByReversal a l r) ≤ agreements l * (1 + Fintype.card ι / N) := by
    simp only [forcedByReversal, Law.ex_sum, Law.ex_const_mul, ex_ind, agreements_eq_sum, sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun i' _ => ind_mul_le_ind_mul fun _ =>
      (sum_le_sum fun j _ => Law.pr_mono _ fun r e => e.2.2).trans (sum_pr_eq_mul_le h pos large i _)
  rw [Law.ex_add, Law.ex_const_mul]
  linarith

/-! ## The mean over the first round -/

/-- Two lists of words agree with each other no more often than each does with itself, on average. -/
private theorem sum_ind_eq_le [Fintype V] (x y : ι → V) :
    ∑ i, ∑ j, 𝟙[x i = y j] ≤ Fintype.card ι + (agreements x + agreements y) / 2 := by
  have inner (x y : ι → V) : ∑ i, ∑ j, 𝟙[x i = y j] = ∑ v, (∑ i, 𝟙[x i = v]) * ∑ j, 𝟙[y j = v] := by
    simp only [sum_mul]
    rw [sum_comm (s := (univ : Finset V))]
    simp only [sum_ind_eq_mul', eq_comm (a := y _)]
  have self (x : ι → V) : ∑ i, ∑ j, 𝟙[x i = x j] = Fintype.card ι + agreements x := by
    have split i j : 𝟙[x i = x j] = 𝟙[i = j] + 𝟙[i ≠ j ∧ x i = x j] := by by_cases e : i = j <;> simp [e]
    simp only [split, sum_add_distrib, sum_ind_eq', agreements_eq_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
  have mean : 2 * ∑ i, ∑ j, 𝟙[x i = y j] ≤ ∑ i, ∑ j, 𝟙[x i = x j] + ∑ i, ∑ j, 𝟙[y i = y j] := by
    rw [inner x y, inner x x, inner y y, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by linarith [sq_nonneg (∑ i, 𝟙[x i = v] - ∑ j, 𝟙[y j = v])]
  linarith [self x, self y]

variable [Group H] [Fintype G] [Fintype H] {u : ι → H}

/-- **Equation (7.1)** for `C₁`, with the mean of the two squared norms in place of the product of the norms. The second entry
`i'` of the non-trivial collision is fixed. -/
theorem ex_forcedByOne_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card H) (r : ι → G) :
    ((nextWords u a).ex fun l => forcedByOne a l r) ≤
      Fintype.card ι / N * (Fintype.card ι + (agreements (fun i => (a i)⁻¹ * r i) + agreements r) / 2) := by
  simp only [forcedByOne, Law.ex_sum, Law.ex_mul_const, ex_ind, pr_const_and]
  rw [sum_comm, ← mul_one_div _ N, mul_assoc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i' _ => ?_
  have rare i : 𝟙[i ≠ i'] * ((nextWords u a).pr fun l => l i = l i') ≤ 1 / N :=
    (ind_mul_le_ind_mul (pr_collide_le h pos large)).trans (mul_le_of_le_one_left (by positivity) (ind_le_one _))
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rare i) (sum_ind_nonneg _)).trans ?_
  rw [← mul_sum, sum_comm, add_comm _ (agreements r : ℝ)]
  refine mul_le_mul_of_nonneg_left ((sum_ind_eq_le _ _).trans_eq ?_) (by positivity)
  simp only [agreements, mul_assoc, mul_right_inj]

/-- Each quadruple with equal values enters `C₂` with probability at most `1 / N²`. -/
private theorem ex_forcedByTwo_le_of_count (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card H) {c : ℝ}
    (count : ∑ i, ∑ i', ∑ j, ∑ j', 𝟙[a i' * (a i)⁻¹ * r i = a j' * (a j)⁻¹ * r j] ≤ ∑ _i : ι, ∑ _j : ι, c) :
    ((nextWords u a).ex fun l => forcedByTwo a l r) ≤ (Fintype.card ι / N) ^ 2 * c := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right count (show 0 ≤ 1 / N ^ 2 by positivity)).trans_eq ?_)
  · simp only [forcedByTwo, Law.ex_sum, Law.ex_const_mul, ex_ind, sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun i' _ => sum_le_sum fun j _ => sum_le_sum fun j' _ => ind_mul_le_ind_mul fun _ =>
      (ind_mul_le_ind_mul fun e => pr_two_collisions_le h pos large e.1 e.2.1 e.2.2).trans
        (mul_le_of_le_one_left (by positivity) (ind_le_one _))
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    ring

/-- **Equation (7.1)** for `C₂`, in terms of `a⁻¹ r`. The second entries `i'` and `j'` are fixed. -/
theorem ex_forcedByTwo_le (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card H) (r : ι → G) :
    ((nextWords u a).ex fun l => forcedByTwo a l r) ≤
      (Fintype.card ι / N) ^ 2 * (Fintype.card ι + agreements fun i => (a i)⁻¹ * r i) := by
  refine ex_forcedByTwo_le_of_count h pos large (sum_comm.trans_le (sum_le_sum fun i' _ => ?_))
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  refine sum_le_sum fun j' _ => (sum_ind_eq_le _ _).trans_eq ?_
  simp only [agreements, mul_assoc, mul_right_inj]
  ring

/-- **Equation (7.1)** for `C₂`, in terms of `a`. The first entries `i` and `j` are fixed. -/
theorem ex_forcedByTwo_le' (h : Distinct u a) (pos : 0 < N) (large : N ≤ Fintype.card H) (r : ι → G) :
    ((nextWords u a).ex fun l => forcedByTwo a l r) ≤ (Fintype.card ι / N) ^ 2 * (Fintype.card ι + agreements a) := by
  refine ex_forcedByTwo_le_of_count h pos large
    (sum_le_sum fun i _ => sum_comm.trans_le (sum_le_sum fun j _ => (sum_ind_eq_le _ _).trans_eq ?_))
  simp only [agreements, mul_left_inj]
  ring

end LubyRackoffSix
