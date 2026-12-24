import CostOfPrivacy.Counting.Compression

/-!
# Privacy spreads executions over the truth table

If an event has the same probability on many inputs, then no single input accounts for much of it. For two parties
the many inputs come from a row or column of a balanced function (Definition 6.5).
-/

namespace CostOfPrivacy

open Finset Function

section
variable {Z Ω : Type} [Fintype Z] {M : ℝ} {p : Z → ℝ}

/-- No input has more than a `1 / M` share of the total weight. -/
def Spread (M : ℝ) (p : Z → ℝ) : Prop := ∀ z, M * p z ≤ ∑ z', p z'

theorem mul_le_sum_of_const (nonneg : ∀ z, 0 ≤ p z) {c : ℝ} (hc : 0 ≤ c) (S : Finset Z) (large : M ≤ #S)
    (same : ∀ z ∈ S, c ≤ p z) : M * c ≤ ∑ z, p z :=
  calc M * c ≤ ∑ _z ∈ S, c := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right large hc
    _ ≤ ∑ z ∈ S, p z := sum_le_sum same
    _ ≤ _ := sum_le_univ_sum_of_nonneg nonneg

/-- Bayes' rule: on a uniform input, given an event that is spread, each input has probability at most `1 / M`. -/
theorem Spread.pr_le [Nonempty Z] {run : Z → Law Ω} {E : Ω → Prop} (spread : Spread M fun z => (run z).pr E)
    {input : Ω → Z} (hinput : ∀ z, ∀ ω ∈ (run z).support, input ω = z) (z : Z) :
    M * ((unif Z).bind run).pr (fun ω => E ω ∧ input ω = z) ≤ ((unif Z).bind run).pr E := by
  rw [Law.pr_bind, Law.pr_bind, ex_unif, ex_unif, ← mul_div_assoc, sum_eq_single z]
  · refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (spread z)) (Nat.cast_nonneg _)
    exact congrArg (M * ·) (Law.pr_congr_support _ fun ω hω => and_iff_left (hinput z ω hω))
  · exact fun z' _ ne => Law.pr_eq_zero_iff.2 fun ω hω h => ne ((hinput z' ω hω).symm.trans h.2)
  · simp

end

variable {n : ℕ} {f : Fn 2 n} {p : Inputs 2 n → ℝ}

/-- At least a third of every row and of every column has each value. -/
def Balanced (f : Fn 2 n) : Prop := ∀ x j b, (2 : ℝ) ^ n / 3 ≤ #{y | f (update x j y) = b}

theorem fraction_not_balanced (n : ℕ) :
    fraction (fun f : Fn 2 n => ¬Balanced f) ≤ 4 * (2 ^ n) ^ 2 * 2 ^ (-(2 ^ n / 18) : ℝ) := by
  -- If `b` is rare in a line, then guessing the other bit everywhere gets over two thirds of the line right.
  have line (w : Inputs 2 n × Fin 2 × Bit) :
      fraction (fun f : Fn 2 n => #{y | f (update w.1 w.2.1 y) = w.2.2} < (2 : ℝ) ^ n / 3) ≤
        2 ^ (-(2 ^ n / 18) : ℝ) := by
    obtain ⟨x, j, b⟩ := w
    let T : Table (Inputs 2 n) := fun u c => (∃ y, update x j y = u) ∧ c = b + 1
    have size : (#(filled T) : ℝ) = 2 ^ n := by
      rw [show filled T = univ.image (update x j) by ext; simp [T], card_image_of_injective _ (update_injective x j)]
      simp
    have errors (f : Fn 2 n) : #(wrong T f) ≤ #{y | f (update x j y) = b} := by
      refine (card_le_card fun u hu => ?_).trans (card_image_le (f := update x j))
      obtain ⟨_, ⟨⟨y, rfl⟩, rfl⟩, ne⟩ := mem_wrong.1 hu
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ y, (by decide : ∀ b c : Bit, b + 1 ≠ c → c = b) _ _ ne⟩)
    refine (fraction_mono fun f few => ?_).trans ((worth_noisy one_pos le_rfl _ T).trans_eq ?_)
    · rw [size]; linarith [(Nat.cast_le (α := ℝ)).2 (errors f)]
    · rw [size]; congr 1; ring
  refine (fraction_mono fun f h => ?_).trans ((Law.pr_exists_le_card_mul_const _ line).trans_eq ?_)
  · simp only [Balanced, not_forall, not_le] at h
    obtain ⟨x, j, b, h⟩ := h
    exact ⟨(x, j, b), h⟩
  · rw [Fintype.card_prod, card_inputs, show Fintype.card (Fin 2 × Bit) = 4 from rfl]; push_cast; ring

/-- The weight `p x` depends on the input of party `j` only through `f x`. -/
def Hides (p : Inputs 2 n → ℝ) (f : Fn 2 n) (j : Fin 2) : Prop := ∀ x y, f (update x j y) = f x → p (update x j y) = p x

theorem Balanced.le_sum_line (hf : Balanced f) (nonneg : ∀ x, 0 ≤ p x) {j : Fin 2} (hides : Hides p f j)
    (x : Inputs 2 n) : 2 ^ n / 3 * p x ≤ ∑ y, p (update x j y) :=
  mul_le_sum_of_const (fun _ => nonneg _) (nonneg x) _ (hf x j (f x)) fun y hy => (hides x y (mem_filter.1 hy).2).ge

/-- What hides one input is spread over a third of a line. -/
theorem Balanced.spread_line (hf : Balanced f) (nonneg : ∀ x, 0 ≤ p x) {j : Fin 2} (hides : Hides p f j) :
    Spread (2 ^ n / 3) p := fun x => by
  refine (hf.le_sum_line nonneg hides x).trans ?_
  rw [← sum_image (update_injective x j).injOn]
  exact sum_le_univ_sum_of_nonneg nonneg

/-- What hides both inputs is spread over a ninth of the table. -/
theorem Balanced.spread_table (hf : Balanced f) (nonneg : ∀ x, 0 ≤ p x) (hides : ∀ j, Hides p f j) :
    Spread ((2 ^ n / 3) ^ 2) p := fun x =>
  calc (2 ^ n / 3) ^ 2 * p x = 2 ^ n / 3 * (2 ^ n / 3 * p x) := by ring
    _ ≤ 2 ^ n / 3 * ∑ y, p (update x 0 y) :=
        mul_le_mul_of_nonneg_left (hf.le_sum_line nonneg (hides 0) x) (by positivity)
    _ ≤ ∑ y : Str n × Str n, p (update (update x 0 y.1) 1 y.2) := by
        rw [mul_sum, Fintype.sum_prod_type]; exact sum_le_sum fun y _ => hf.le_sum_line nonneg (hides 1) _
    _ ≤ _ := by
        rw [← sum_image (g := fun y : Str n × Str n => update (update x 0 y.1) 1 y.2) fun y _ y' _ e =>
          Prod.ext (by simpa using congrFun e 0) (by simpa using congrFun e 1)]
        exact sum_le_univ_sum_of_nonneg nonneg

end CostOfPrivacy
