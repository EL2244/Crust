import MatrixMortality.SL3.Group

/-!
# Products as continued fractions (Lemma 7.1 and the equations (7.2))

The translation part of a product of blocks is a number with digits and place values, and the digits can cancel only
through carries.
-/

namespace MatrixMortality.SL3

open Finset

variable (ε : ℕ → Bool) (x : ℕ → ℕ)

/-- The partial quotient `ε_i K x_i`. -/
def quotient (i : ℕ) : ℤ := sign (ε i) * 400 * x i

/-- The place values `ξ_i` of (7.1). -/
def ξ : ℕ → Fin 2 → ℤ
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | i + 2 => ξ i + quotient ε x (i + 1) • ξ (i + 1)

/-- The product of the blocks `λ_i(ε_i, α_i, β_i)^{x_i}` for `i = 1, …, L`, from left to right. -/
def blocks (α β : ℕ → ℤ) : ℕ → Affine
  | 0 => 1
  | L + 1 => blocks α β L * lambda (L + 1).bodd (ε (L + 1)) (α (L + 1)) (β (L + 1)) ^ x (L + 1)

variable {ε x}

/-- After `L` blocks, the columns of the linear part are `ξ_{L+1}` and `ξ_L`. -/
theorem blocks_smul (α β : ℕ → ℤ) (L : ℕ) (p q : ℤ) : blocks ε x α β L • vec (L + 1).bodd p q =
    p • ξ ε x (L + 1) + q • ξ ε x L + ∑ k ∈ range L,
      ((α (k + 1) * x (k + 1)) • ξ ε x (k + 1) + (β (k + 1) * x (k + 1)) • (ξ ε x k + ξ ε x (k + 2))) := by
  induction L generalizing p q with
  | zero => simp [blocks, ξ, vec]
  | succ L ih =>
    rw [blocks, mul_smul, Nat.bodd_succ (L + 1), vec_not, lambda_pow_smul, ih, sum_range_succ, ξ, quotient]
    module

/-- **Lemma 7.1.** -/
theorem translation_blocks {α β : ℕ → ℤ} {L : ℕ} (outside : ∀ i, i = 0 ∨ L < i → α i = 0 ∧ β i = 0) :
    translation (blocks ε x α β L) =
      ∑ i ∈ range (L + 2), (β (i - 1) * x (i - 1) + α i * x i + β (i + 1) * x (i + 1)) • ξ ε x i := by
  have regroup (n : ℕ) :
      ∑ i ∈ range (n + 2), (β (i - 1) * x (i - 1) + α i * x i + β (i + 1) * x (i + 1)) • ξ ε x i =
      ∑ k ∈ range n, ((α (k + 1) * x (k + 1)) • ξ ε x (k + 1) + (β (k + 1) * x (k + 1)) • (ξ ε x k + ξ ε x (k + 2))) +
        ((α (n + 1) * x (n + 1) + β (n + 2) * x (n + 2)) • ξ ε x (n + 1) + (β (n + 1) * x (n + 1)) • ξ ε x n) := by
    induction n with
    | zero => simp [sum_range_succ, outside 0 (.inl rfl), add_comm]
    | succ n ih =>
      rw [sum_range_succ, ih, sum_range_succ, show n + 2 - 1 = n + 1 from rfl]
      module
  have := blocks_smul (ε := ε) (x := x) α β L 0 0
  rw [vec_zero, ← translation_eq_smul_zero] at this
  rw [this, regroup]
  simp [outside (L + 1) (by omega), outside (L + 2) (by omega)]

/-- Two consecutive place values form a basis of ℤ². -/
theorem det_ξ (n : ℕ) : ξ ε x (n + 1) 0 * ξ ε x n 1 - ξ ε x (n + 1) 1 * ξ ε x n 0 = (-1) ^ n := by
  induction n with
  | zero => simp [ξ]
  | succ n ih =>
    simp only [ξ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    linear_combination -ih

/-- **The equations (7.2).** The digits `d_0, …, d_{L+1}` have the value zero if and only if they come from carries
`c_1, …, c_L`. -/
theorem sum_eq_zero_iff_carries {d : ℕ → ℤ} {L : ℕ} : ∑ i ∈ range (L + 2), d i • ξ ε x i = 0 ↔
    ∃ c : ℕ → ℤ, (∀ i, i = 0 ∨ L < i → c i = 0) ∧ ∀ i ≤ L + 1, d i = c (i - 1) - quotient ε x i * c i - c (i + 1) := by
  have partialSum {c : ℕ → ℤ} (zero : c 0 = 0) (n : ℕ)
      (h : ∀ i ≤ n, d i = c (i - 1) - quotient ε x i * c i - c (i + 1)) :
      ∑ i ∈ range (n + 1), d i • ξ ε x i = -(c n • ξ ε x (n + 1) + c (n + 1) • ξ ε x n) := by
    induction n with
    | zero => simp [h 0 le_rfl, zero]
    | succ n ih =>
      rw [sum_range_succ, ih fun i hi => h i (by omega), h (n + 1) le_rfl, ξ, Nat.add_sub_cancel]
      module
  constructor
  · intro zero
    -- The equations determine the carries from left to right.
    let pair (n : ℕ) : ℤ × ℤ := n.rec (0, -d 0) fun i c => (c.2, c.1 - quotient ε x (i + 1) * c.2 - d (i + 1))
    have solves (i : ℕ) : d i = (pair (i - 1)).1 - quotient ε x i * (pair i).1 - (pair (i + 1)).1 := by
      cases i <;> simp [pair]
    have last := partialSum (c := fun n => (pair n).1) rfl (L + 1) fun i _ => solves i
    rw [zero, eq_comm, neg_eq_zero] at last
    have first := congrFun last 0
    have second := congrFun last 1
    have det := det_ξ (ε := ε) (x := x) (L + 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at first second
    have unit : (-1 : ℤ) ^ (L + 1) ≠ 0 := by simp
    have one : (pair (L + 1)).1 = 0 := (mul_eq_zero_iff_right unit).1 (by
      linear_combination -(pair (L + 1)).1 * det + ξ ε x (L + 1) 1 * first - ξ ε x (L + 1) 0 * second)
    have two : (pair (L + 1 + 1)).1 = 0 := (mul_eq_zero_iff_right unit).1 (by
      linear_combination -(pair (L + 1 + 1)).1 * det - ξ ε x (L + 1 + 1) 1 * first + ξ ε x (L + 1 + 1) 0 * second)
    refine ⟨fun i => if i ≤ L + 2 then (pair i).1 else 0, fun i hi => ?_, fun i hi => ?_⟩
    · refine ite_eq_right_iff.2 fun _ => ?_
      obtain rfl | rfl | rfl : i = 0 ∨ i = L + 1 ∨ i = L + 2 := by omega
      exacts [rfl, one, two]
    · simp only [ite_eq_left (show i - 1 ≤ L + 2 by omega), ite_eq_left (show i ≤ L + 2 by omega),
        ite_eq_left (show i + 1 ≤ L + 2 by omega)]
      exact solves i
  · rintro ⟨c, outside, h⟩
    rw [partialSum (outside 0 (.inl rfl)) (L + 1) h]
    simp [outside (L + 1) (by omega), outside (L + 1 + 1) (by omega)]

end MatrixMortality.SL3
