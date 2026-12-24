import Superlinear.SignedSelection

/-! # Correcting a product of many approximations (Lemma 9.3 and Construction 9.4)

Every left vertex `v` has an `exact` value, which is expensive, and an `approx`imation, which is cheap. Write each exact
factor as its approximation plus a correction, and expand the product. Terms with many corrections are tiny. A term with
few corrections needs few exact values, and a signed selection sends these to the right vertices of an expander.

This file has the error estimates, and `Compaction/Round` the circuits. -/

noncomputable section
namespace Superlinear
open Complexity Finset
variable {V R : Type} [Fintype V] [DecidableEq V] {edge : V → Fin 8 → R}

theorem abs_sum_le_card_mul {ι : Type} [Fintype ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card ι * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans (by simp))

theorem abs_prod_le_pow {ι : Type} [Fintype ι] {f : ι → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∏ i, f i| ≤ c ^ Fintype.card ι := by
  rw [abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i).trans (by simp)

namespace Compaction
variable {exact approx : V → ℝ} {η ε : ℝ} {m : ℕ}

/-! ## The corrected product -/

/-- The term of the expansion that has its corrections at the vertices in `A`. -/
def term (exact approx : V → ℝ) (A : V → Bool) : ℝ := ∏ v, if A v then exact v - approx v else approx v

theorem prod_eq_sum_term (exact approx : V → ℝ) : ∏ v, exact v = ∑ A, term exact approx A := by
  unfold term
  rw [← Fintype.prod_sum fun v (b : Bool) => if b then exact v - approx v else approx v]
  simp

/-- A term with at least `m` corrections is tiny. -/
theorem abs_term_le (η0 : 0 ≤ η) (η1 : η ≤ 1) (bounded : ∀ v, |approx v| ≤ 2) (close : ∀ v, |exact v - approx v| ≤ η)
    {A : V → Bool} (many : m ≤ (univ.filter fun v => A v).card) :
    |term exact approx A| ≤ 2 ^ Fintype.card V * η ^ m :=
  calc _ ≤ ∏ v, 2 * if A v then η else 1 := by
        rw [term, abs_prod]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
        split_ifs <;> linarith [bounded v, close v]
    _ = 2 ^ Fintype.card V * η ^ (univ.filter fun v => A v).card := by
        rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const, card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one η0 η1 many) (by positivity)

/-- The sum over all matchings of the product of the approximations, with a correction at every vertex that has selected
an edge. -/
def corrected (edge : V → Fin 8 → R) (exact approx : V → ℝ) : ℝ :=
  ∑ p : V → Word 8, 𝟙[IsMatching edge p] *
    ∏ v, bitSign (selectionParity (p v)) * if p v = 0 then approx v else exact v - approx v

/-- It has the same terms, each multiplied by the total sign of the selections for its set. -/
theorem corrected_eq_sum_term (edge : V → Fin 8 → R) (exact approx : V → ℝ) :
    corrected edge exact approx = ∑ A : V → Bool, (∑ p, selectionSign edge (A ·) p) * term exact approx A := by
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have otherSets (A : V → Bool) (other : A ≠ fun v => decide (p v ≠ 0)) : selectionSign edge (A ·) p = 0 :=
    by_contra fun h => other <| funext fun v =>
      Bool.eq_iff_iff.2 (((of_selectionSign_ne_zero h).2 v).trans decide_eq_true_iff.symm)
  rw [sum_eq_single (fun v => decide (p v ≠ 0)) (fun A _ other => mul_eq_zero_of_left (otherSets A other) _) (by simp),
    prod_mul_distrib]
  simp [selectionSign, term, mul_assoc]

/-- A crude bound that holds for every set, as there are only 256 selections at each vertex. -/
theorem abs_sum_sign_sub_one_le (edge : V → Fin 8 → R) (A : V → Prop) :
    |∑ p, selectionSign edge A p - 1| ≤ 2 * 256 ^ Fintype.card V := by
  have selections : Fintype.card (V → Word 8) = 256 ^ Fintype.card V := by simp
  have signs := abs_sum_le_card_mul (abs_selectionSign_le edge A)
  rw [selections, Nat.cast_pow, Nat.cast_ofNat] at signs
  refine (abs_sub _ _).trans ?_
  linarith [abs_one (α := ℝ), one_le_pow₀ (n := Fintype.card V) (by norm_num : (1 : ℝ) ≤ 256)]

/-- **Lemma 9.3.** Let each approximation be within `η`, and let the graph serve all sets of at most `m` vertices. Then
only terms with more than `m` corrections are wrong. For each vertex, the bound has a factor 2 for the number of terms,
256 for the selections and 2 for the size of a factor. -/
theorem corrected_error (graph : Concentrates edge (sparsity * m)) (η0 : 0 ≤ η) (η1 : η ≤ 1)
    (bounded : ∀ v, |approx v| ≤ 2) (close : ∀ v, |exact v - approx v| ≤ η) :
    |corrected edge exact approx - ∏ v, exact v| ≤ 2 * 1024 ^ Fintype.card V * η ^ m := by
  have each (A : V → Bool) : |(∑ p, selectionSign edge (A ·) p - 1) * term exact approx A| ≤
      2 * 256 ^ Fintype.card V * (2 ^ Fintype.card V * η ^ m) := by
    rcases Nat.le_total (univ.filter fun v => A v).card m with few | many
    · rw [graph.sum_sign _ (Nat.mul_le_mul_left _ few), sub_self, zero_mul, abs_zero]
      positivity
    · rw [abs_mul]
      exact mul_le_mul (abs_sum_sign_sub_one_le _ _) (abs_term_le η0 η1 bounded close many) (abs_nonneg _)
        (by positivity)
  rw [corrected_eq_sum_term, prod_eq_sum_term exact approx, ← sum_sub_distrib]
  refine (abs_sum_le_card_mul fun A => by simpa only [sub_mul, one_mul] using each A).trans (le_of_eq ?_)
  rw [show (1024 : ℝ) = 2 * 256 * 2 by norm_num, mul_pow, mul_pow, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

/-! ## Sending the exact evaluations away

A correction is a difference of two numbers. So each vertex guesses one more bit, the paper's mode bit, which says
whether it takes the exact value. If so, it does not evaluate it but sends its item along a selected edge. -/

/-- What a left vertex guesses: the edges that it selects, and whether it sends its item. -/
abbrev Choice : Type := Word 8 × Bool

/-- The factor of a vertex that selects the edges `x` and has the approximation `y`. It may send its item only if it has
selected an edge. If it does not send, it contributes `y`, which is negated if it is part of a correction. -/
def vertexFactor (x : Word 8) (sends : Bool) (y : ℝ) : ℝ :=
  𝟙[sends → x ≠ 0] * bitSign (selectionParity x + if sends ∨ x = 0 then 0 else 1) * if ¬sends then y else 1

theorem abs_vertexFactor_le (x : Word 8) (sends : Bool) {y : ℝ} (h : |y| ≤ 2) : |vertexFactor x sends y| ≤ 2 := by
  cases sends
  · simpa [vertexFactor, abs_mul] using h
  · simpa [vertexFactor, abs_mul] using (ind_le_one _).trans one_le_two

/-- All that the left vertices contribute. -/
def leftFactor (edge : V → Fin 8 → R) (approx : V → ℝ) (c : V → Choice) : ℝ :=
  𝟙[IsMatching edge fun v => (c v).1] * ∏ v, vertexFactor (c v).1 (c v).2 (approx v)

/-- With the exact values of the items that are sent, this gives the corrected product. -/
theorem corrected_eq_sum_choices (edge : V → Fin 8 → R) (exact approx : V → ℝ) : corrected edge exact approx =
    ∑ c : V → Choice, leftFactor edge approx c * ∏ v, if (c v).2 then exact v else 1 := by
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => Word 8) fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  show _ = ∑ s : V → Bool,
    𝟙[IsMatching edge p] * (∏ v, vertexFactor (p v) (s v) (approx v)) * ∏ v, if s v then exact v else 1
  simp only [mul_assoc, ← mul_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun v (s : Bool) => vertexFactor (p v) s (approx v) * if s then exact v else 1]
  refine congrArg _ (prod_congr rfl fun v _ => ?_)
  by_cases empty : p v = 0 <;> simp [vertexFactor, empty, bitSign_add, mul_add, sub_eq_add_neg]

/-- **Construction 9.4.** It is enough that the `right` vertices find the product of these exact values up to `ε`, and
only for choices that are allowed. For each vertex there are 512 choices and a factor of at most 2. -/
theorem sending_error (ε0 : 0 ≤ ε) (bounded : ∀ v, |approx v| ≤ 2) (right : (V → Choice) → ℝ)
    (close : ∀ c : V → Choice, IsMatching edge (fun v => (c v).1) → (∀ v, (c v).2 → (c v).1 ≠ 0) →
      |right c - ∏ v, if (c v).2 then exact v else 1| ≤ ε) :
    |∑ c, leftFactor edge approx c * right c - corrected edge exact approx| ≤ 1024 ^ Fintype.card V * ε := by
  rw [corrected_eq_sum_choices, ← sum_sub_distrib]
  refine (abs_sum_le_card_mul (c := 2 ^ Fintype.card V * ε) fun c => ?_).trans (le_of_eq ?_)
  · rw [← mul_sub, leftFactor]
    by_cases matching : IsMatching edge fun v => (c v).1
    · by_cases allowed : ∀ v, (c v).2 → (c v).1 ≠ 0
      · rw [ind_pos matching, one_mul, abs_mul]
        exact mul_le_mul (abs_prod_le_pow fun v => abs_vertexFactor_le _ _ (bounded v)) (close c matching allowed)
          (abs_nonneg _) (by positivity)
      · obtain ⟨v, forbidden⟩ := not_forall.1 allowed
        rw [prod_eq_zero (mem_univ v) (by rw [vertexFactor, ind_neg forbidden, zero_mul, zero_mul]), mul_zero,
          zero_mul, abs_zero]
        positivity
    · rw [ind_neg matching, zero_mul, zero_mul, abs_zero]
      positivity
  · rw [Fintype.card_fun, Nat.cast_pow, ← mul_assoc, ← mul_pow]
    norm_num

end Compaction
end Superlinear
