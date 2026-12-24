import DegreeFalls.Curve.Duality

/-!
# The budgets (6.1)

The numerical hypotheses of Proposition 6.1 give each variable of the interpolation problem the degree that it needs, in
every degree up to `(a, b)`, and make the field with `2ᴺ` elements large enough for the choice of the points.
-/

namespace DegreeFalls.Curve
open Finset

/-- In the degrees `d`, each variable can pay for its pairs with the variables of the other colours and still has `N`
left for one tie. A variable of the colour `χ` starts with the degree `size χ - d χ`, each unit of which is worth
`k χ`. -/
def Solvent (size k : Colour → ℕ) (N : ℕ) (d : Colour → ℕ) : Prop :=
  ∀ χ, N ≤ k χ * (size χ - d χ - ∑ χ' with χ' ≠ χ, k χ' * d χ')

theorem Solvent.lt_size {size k d : Colour → ℕ} {N : ℕ} (solvent : Solvent size k N d) (pos : 0 < N) (χ : Colour) :
    d χ < size χ :=
  Nat.lt_of_sub_pos ((Nat.pos_of_mul_pos_left (pos.trans_le (solvent χ))).trans_le (Nat.sub_le _ _))

/-- With fewer than `N` points, the degrees are sufficient (Section 6.2) even if each variable loses one more. -/
theorem Solvent.budget {size k d e : Colour → ℕ} {N n : ℕ} (solvent : Solvent size k N d) (fewer : n < N)
    (degrees : ∀ χ, size χ ≤ e χ + d χ + 1) (v : Coloured d) :
    n / k v.1 + ∑ v' : Coloured d with v'.1 ≠ v.1, k v'.1 ≤ e v.1 := by
  have pairs : ∑ v' : Coloured d with v'.1 ≠ v.1, k v'.1 = ∑ χ with χ ≠ v.1, k χ * d χ := by
    simp only [sum_filter, Fintype.sum_sigma]
    exact sum_congr rfl fun χ _ => by split_ifs <;> simp [mul_comm]
  have enough {tie cost : ℕ} (spare : tie < size v.1 - d v.1 - cost) : tie + cost ≤ e v.1 := by
    have := degrees v.1
    omega
  rw [pairs]
  exact enough (Nat.div_lt_of_lt_mul (fewer.trans_le (solvent v.1)))

/-- Three numbers, one for each colour. -/
def byColour (x y z : ℕ) : Colour → ℕ
  | .x => x
  | .y => y
  | .z => z

/-- The budgets (6.1) make every degree up to `(a, b)` solvent. A variable `z` takes the place of one `x` and one `y`,
and its pairs cost no more than those of either. -/
theorem solvent_of_budgets {m n w kx ky a b N : ℕ} (pos : 0 < kx) (hx : N ≤ kx * (m - a - ky * b : ℤ))
    (hy : N ≤ ky * (n - b - kx * a : ℤ)) (hz : N ≤ (min kx ky : ℕ) * (w - kx * a - ky * b : ℤ)) :
    ∀ d ∈ colourDegreesUpTo a b, Solvent (byColour m n w) (byColour kx ky (min kx ky)) N d := by
  rintro d ⟨ha, hb⟩ χ
  have natural {k r : ℕ} {r' : ℤ} (h : N ≤ k * r') (le : r' ≤ r) : N ≤ k * r := by
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_left le (Int.natCast_nonneg k))
  have costx : kx * d .x + kx * d .z ≤ kx * a := mul_add kx _ _ ▸ Nat.mul_le_mul_left kx ha
  have costy : ky * d .y + ky * d .z ≤ ky * b := mul_add ky _ _ ▸ Nat.mul_le_mul_left ky hb
  have := Nat.mul_le_mul_right (d .z) (min_le_left kx ky)
  have := Nat.mul_le_mul_right (d .z) (min_le_right kx ky)
  have := Nat.le_mul_of_pos_left (d .z) pos
  simp only [← Nat.cast_mul] at hx hy hz
  rw [sum_filter, Colour.sum_univ]
  cases χ <;> simp only [byColour, ne_eq, reduceCtorEq, not_true, not_false_iff, ite_true, ite_false]
  exacts [natural hx (by omega), natural hy (by omega), natural hz (by omega)]

/-- The last budget makes `N` large enough for the choice of the points (Lemma 6.3). -/
theorem large_of_budget {kx ky a b w N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 3 ≤ kx) (hy : 3 ≤ ky) (hw : w < N)
    (hz : N ≤ (min kx ky : ℕ) * (w - kx * a - ky * b : ℤ)) : 6 * (max kx ky + 1) ≤ 2 ^ (N / 2) := by
  have pairs : min kx ky + max kx ky ≤ kx * a + ky * b :=
    (min_add_max kx ky).trans_le (Nat.add_le_add (Nat.le_mul_of_pos_right kx ha) (Nat.le_mul_of_pos_right ky hb))
  have order : 3 ≤ min kx ky ∧ min kx ky ≤ max kx ky := ⟨le_min hx hy, min_le_max⟩
  generalize min kx ky = kz, max kx ky = κ at *
  have budget : (N : ℤ) ≤ kz * (w - kz - κ) := by
    refine hz.trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg kz))
    linarith [(by exact_mod_cast pairs : (kz + κ : ℤ) ≤ kx * a + ky * b)]
  have more : kz + κ < w := by
    by_contra fewer
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg kz) (by omega : (w - kz - κ : ℤ) ≤ 0)
    omega
  obtain small | big := lt_or_ge N 12
  · obtain rfl | rfl : kz = 3 ∨ kz = 4 := by omega
    · obtain ⟨rfl, rfl⟩ : κ = 3 ∧ N = 11 := by omega
      decide
    · omega
  have growth (h : ℕ) : 12 * (h + 6) ≤ 2 ^ (h + 6) + 18 := by
    induction h with
    | zero => decide
    | succ h ih => rw [show h + 1 + 6 = h + 6 + 1 by ring, pow_succ]; omega
  have := growth (N / 2 - 6)
  rw [Nat.sub_add_cancel (by omega)] at this
  omega

end DegreeFalls.Curve
