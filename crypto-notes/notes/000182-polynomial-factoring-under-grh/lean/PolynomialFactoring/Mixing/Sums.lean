import Shared.LinearAlgebra.Rank

/-! # Inequalities for sums, and the independence of nearly orthogonal functions -/

noncomputable section

namespace PolynomialFactoring

open Classical Finset

variable {α ι κ : Type}

theorem abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 :=
  (abs_mul x y).trans_le (mul_le_one₀ hx (abs_nonneg y) hy)

theorem sum_le_card_mul {s : Finset α} {f : α → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) : ∑ x ∈ s, f x ≤ #s * c :=
  (sum_le_card_nsmul s f c h).trans_eq (nsmul_eq_mul ..)

/-- The inner product of two sums of vectors. -/
theorem inner_sum_sum (Y : Finset α) (s : Finset ι) (t : Finset κ) (φ : ι → α → ℝ) (ψ : κ → α → ℝ) :
    ∑ y ∈ Y, (∑ i ∈ s, φ i y) * ∑ j ∈ t, ψ j y = ∑ i ∈ s, ∑ j ∈ t, ∑ y ∈ Y, φ i y * ψ j y := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A symmetric quadratic form with nonnegative coefficients is bounded by its row sums. -/
theorem quadratic_le_of_rows {s : Finset ι} {w : ι → ι → ℝ} {R : ℝ} (nonneg : ∀ i j, 0 ≤ w i j)
    (symm : ∀ i j, w i j = w j i) (rows : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ R) (c : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i * c j * w i j ≤ R * ∑ i ∈ s, c i ^ 2 := by
  have left : ∑ i ∈ s, ∑ j ∈ s, c i ^ 2 * w i j ≤ R * ∑ i ∈ s, c i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by rw [← mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (rows i hi) (sq_nonneg _)
  have swap : ∑ i ∈ s, ∑ j ∈ s, c j ^ 2 * w j i = ∑ i ∈ s, ∑ j ∈ s, c i ^ 2 * w i j := sum_comm
  have both : ∑ i ∈ s, ∑ j ∈ s, (c i * c j * w i j + c i * c j * w i j) ≤
      ∑ i ∈ s, ∑ j ∈ s, (c i ^ 2 * w i j + c j ^ 2 * w j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rw [symm j i]
      linarith [mul_nonneg (sq_nonneg (c i - c j)) (nonneg i j)]
  simp only [sum_add_distrib] at both
  linarith

/-- Nearly orthogonal functions are linearly independent. So if they are constant on the pieces of a partition, there
are at least as many pieces as functions. -/
theorem card_le_card_pieces [DecidableEq κ] {I : Finset ι} {Y : Finset α} {piece : α → κ} (S : ι → α → ℝ) {δ : ℝ}
    (nonneg : 0 ≤ δ) (const : ∀ i ∈ I, ∀ y y', piece y = piece y' → S i y = S i y')
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |∑ y ∈ Y, S i y * S j y| ≤ δ)
    (diagonal : ∀ i ∈ I, #I * δ < ∑ y ∈ Y, S i y * S i y) : #I ≤ #(Y.image piece) := by
  let G : Matrix I I ℝ := .of fun i j => ∑ y ∈ Y, S i y * S j y
  -- The Gram matrix has a dominant diagonal, so it is invertible.
  have invertible : G.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag fun i =>
    calc ∑ j ∈ univ.erase i, ‖G i j‖ ≤ #(univ.erase i) * δ :=
          sum_le_card_mul fun j hj => off i i.2 j j.2 (Subtype.coe_ne_coe.2 (ne_of_mem_erase hj).symm)
      _ ≤ #I * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simp)) nonneg
      _ < ‖G i i‖ := (diagonal i i.2).trans_le (le_abs_self _)
  -- And it is a sum of matrices of rank one, one for each piece.
  choose rep _ hrep using fun t : Y.image piece => mem_image.1 t.2
  rw [← Fintype.card_coe, ← Matrix.rank_of_det_ne_zero invertible, ← card_attach]
  refine Matrix.rank_le_card_of_eq_sum _ (fun t (i : I) => S i (rep t))
    (fun t (j : I) => ∑ y ∈ Y with piece y = t.1, S j y) fun i j => ?_
  rw [show G i j = ∑ y ∈ Y, S i y * S j y from rfl, ← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem piece,
    ← sum_attach]
  simp only [mul_sum]
  exact sum_congr rfl fun t _ => sum_congr rfl fun y hy => by
    rw [const i i.2 y (rep t) ((mem_filter.1 hy).2.trans (hrep t).symm)]

/-- If the functions are also nearly orthogonal to a constant `c`, there is one piece more. -/
theorem card_lt_card_pieces [DecidableEq κ] {I : Finset ι} {Y : Finset α} {piece : α → κ} (S : ι → α → ℝ) (c : ℝ)
    {δ : ℝ} (nonneg : 0 ≤ δ) (const : ∀ i ∈ I, ∀ y y', piece y = piece y' → S i y = S i y')
    (off : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |∑ y ∈ Y, S i y * S j y| ≤ δ) (border : ∀ i ∈ I, |∑ y ∈ Y, c * S i y| ≤ δ)
    (diagonal : ∀ i ∈ I, (#I + 1) * δ < ∑ y ∈ Y, S i y * S i y) (corner : (#I + 1) * δ < #Y * (c * c)) :
    #I < #(Y.image piece) := by
  rw [← Nat.add_one_le_iff, ← card_insertNone]
  refine card_le_card_pieces (fun i y => i.elim c (S · y)) nonneg ?_ ?_ ?_
  · rintro (_ | i) hi
    exacts [fun _ _ _ => rfl, const i (some_mem_insertNone.1 hi)]
  · rintro (_ | i) hi (_ | j) hj ne
    · exact absurd rfl ne
    · exact border j (some_mem_insertNone.1 hj)
    · simpa only [Option.elim, mul_comm] using border i (some_mem_insertNone.1 hi)
    · exact off i (some_mem_insertNone.1 hi) j (some_mem_insertNone.1 hj) fun e => ne (congrArg some e)
  · rw [card_insertNone, Nat.cast_succ]
    rintro (_ | i) hi
    · simpa only [Option.elim, sum_const, nsmul_eq_mul] using corner
    · exact diagonal i (some_mem_insertNone.1 hi)

/-- On a finite set, every real function is a polynomial. -/
theorem interpolation_induction (s : Finset ℝ) {P : (ℝ → ℝ) → Prop} (const : ∀ c, P fun _ => c) (id : P fun x => x)
    (add : ∀ f g, P f → P g → P fun x => f x + g x) (mul : ∀ f g, P f → P g → P fun x => f x * g x) (f : ℝ → ℝ) :
    ∃ g, P g ∧ ∀ x ∈ s, f x = g x := by
  obtain ⟨p, agree⟩ := (Polynomial.exists_eval_eq_iff (fun x : s => x.1) fun x => f x).2 fun _ _ => congrArg f
  refine ⟨fun x => p.eval x, ?_, fun x hx => (agree ⟨x, hx⟩).symm⟩
  clear agree
  induction p using Polynomial.induction_on with
  | C c => simpa using const c
  | add p q hp hq => simpa using add _ _ hp hq
  | monomial n c h => simpa [pow_succ, mul_assoc] using mul _ _ h id

end PolynomialFactoring
