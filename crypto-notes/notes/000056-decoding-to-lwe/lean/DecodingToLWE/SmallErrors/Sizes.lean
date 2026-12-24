import DecodingToLWE.SmallErrors.Lines

/-! # The sizes in the proof of Proposition 11.1

There are slightly more equations than unknowns, a line has slightly more than `Q` points, and `Q` is slightly below the square
root of the dimension. Each "slightly" is a power of one number `z`, which is the paper's n ^ θ. Up to such factors, the sizes are
the paper's. This file proves the inequalities between them. -/

namespace DecodingToLWE.Lines
local prefix:max "#" => Fintype.card

/-- One choice of the sizes, with all that the proof needs to know about them. -/
structure Sizes where
  /-- "A few". It is the number of lists in a subset sum, and the number of errors in `k` equations of LPN. -/
  z : ℕ
  /-- The dimension of LPN. -/
  k : ℕ
  /-- The modulus. -/
  Q : ℕ
  /-- The number of binary digits of a residue. -/
  J : ℕ
  /-- The number of points on a line. -/
  d : ℕ
  z_large : 100 ≤ z
  power : 2 ^ J = Q
  J_pos : J ≠ 0
  J_le : J ≤ z
  prime : d.Prime
  le_d : Q * z ^ 5 ≤ d
  d_le : d ≤ 2 * (Q * z ^ 5)
  below_sqrt : Q ^ 2 * z ^ 29 ≤ k

namespace Sizes
variable (s : Sizes)

/-- We take as many planes as we can without having more than `k` lines. -/
def planes : ℕ := s.k / (s.Q * s.d)

/-- The equations are the points of these planes. -/
abbrev Equation := Point (Fin s.planes) s.d

/-- The length of the lists in the subset sum that hides the lines, which has `3 k` rows. -/
def listLength : ℕ := 3 * s.k * s.z

/-- The number of small errors that `z ^ 9` large ones can become. -/
def maxOnes : ℕ := s.z ^ 9 * (s.d * s.Q)

theorem z_pos : 0 < s.z := by have := s.z_large; omega

theorem Q_pos : 0 < s.Q := s.power ▸ Nat.two_pow_pos s.J

instance : NeZero s.z := ⟨s.z_pos.ne'⟩

instance : NeZero s.Q := ⟨s.Q_pos.ne'⟩

instance : NeZero s.d := ⟨s.prime.ne_zero⟩

/-- One factor `z` absorbs a constant. -/
theorem absorb (c a b : ℕ) (small : c ≤ 100 := by decide) (lt : a < b := by decide) : c * s.z ^ a ≤ s.z ^ b :=
  (Nat.mul_le_mul_right _ (small.trans s.z_large)).trans (Nat.pow_succ'.ge.trans (Nat.pow_le_pow_right s.z_pos lt))

theorem pow_le_k : s.z ^ 29 ≤ s.k := (Nat.le_mul_of_pos_left _ (Nat.pow_pos s.Q_pos)).trans s.below_sqrt

theorem two_z_le_k : 2 * s.z ≤ s.k := by simpa only [pow_one] using (s.absorb 2 1 29).trans s.pow_le_k

theorem z_le_k : s.z ≤ s.k := by have := s.two_z_le_k; omega

theorem k_pos : 0 < s.k := s.z_pos.trans_le s.z_le_k

instance : NeZero s.listLength := ⟨(Nat.mul_pos (Nat.mul_pos (by decide) s.k_pos) s.z_pos).ne'⟩

/-! ## Lines and equations -/

/-- A plane has enough directions. -/
theorem Q_le_d : s.Q ≤ s.d := (Nat.le_mul_of_pos_right _ (Nat.pow_pos s.z_pos)).trans s.le_d

/-- The `Q` lines through a point cover far fewer than `k` points. This is the use of the square root. -/
theorem pencil_small : s.Q * s.d * s.z ^ 24 ≤ 2 * s.k := by
  linarith [Nat.mul_le_mul_left (s.Q * s.z ^ 24) s.d_le, s.below_sqrt]

theorem pencil_le : s.Q * s.d ≤ s.k := by linarith [s.pencil_small, Nat.mul_le_mul_left (s.Q * s.d) (s.absorb 2 0 24)]

/-- The new unknowns are no more than the old ones. -/
theorem few_lines : s.Q * (s.planes * s.d) ≤ s.k := by
  have : s.Q * s.d * s.planes ≤ s.k := Nat.mul_div_le _ _
  linarith

theorem card_equation : #s.Equation = s.planes * (s.d * s.d) := by simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]

theorem equations_le : #s.Equation ≤ 2 * s.k * s.z ^ 5 := by
  rw [card_equation]
  linarith [Nat.mul_le_mul_left (s.planes * s.d) s.d_le, Nat.mul_le_mul_right (s.z ^ 5) s.few_lines]

/-- The equations outnumber the unknowns, because a line has more than `Q` points. -/
theorem le_equations : s.k * s.z ^ 5 ≤ 2 * #s.Equation := by
  have pencil_pos := Nat.mul_pos s.Q_pos s.prime.pos
  have planes_pos : 0 < s.planes := Nat.div_pos s.pencil_le pencil_pos
  have full : s.k ≤ s.Q * s.d * (2 * s.planes) :=
    (Nat.lt_mul_div_succ _ pencil_pos).le.trans (Nat.mul_le_mul_left _ (show s.planes + 1 ≤ _ by omega))
  rw [card_equation]
  linarith [Nat.mul_le_mul_right (s.z ^ 5) full, Nat.mul_le_mul_left (s.planes * s.d) s.le_d]

theorem room (a : ℕ) (lt : a < 5 := by decide) : 50 * s.k * s.z ^ a ≤ #s.Equation := by
  have := Nat.mul_le_mul_left s.k (s.absorb 100 a 5 le_rfl lt)
  generalize s.z ^ a = y at this ⊢
  linarith [s.le_equations]

theorem equations_pos : 0 < #s.Equation := by linarith [s.room 0, s.k_pos]

theorem listLength_le : s.listLength ≤ #s.Equation := by rw [listLength]; linarith [s.room 1, Nat.zero_le (s.k * s.z)]

theorem maxOnes_le : s.maxOnes * s.z ^ 15 ≤ 2 * s.k := by rw [maxOnes]; linarith [s.pencil_small]

theorem maxOnes_le_k : s.maxOnes ≤ s.k := by linarith [s.maxOnes_le, Nat.mul_le_mul_left s.maxOnes (s.absorb 2 0 15)]

/-! ## Probabilities

There will be `z` copies of the large errors, each with a rate of at most z² / k. -/

/-- The expected number of pairs of large errors that share a plane. -/
theorem few_collisions : (s.planes : ℝ) * (s.z * s.d ^ 2 * (s.z ^ 2 / s.k)) ^ 2 ≤ 1 / 4 := by
  have plane : 8 * s.d ^ 2 * s.z ^ 11 ≤ s.k := by
    linarith [s.pencil_small, Nat.mul_le_mul_left (s.d * s.z ^ 11) s.d_le, Nat.mul_le_mul_left (s.Q * s.d) (s.absorb 32 16 24)]
  have count : 4 * (s.planes * (s.z * s.d ^ 2 * s.z ^ 2) ^ 2) ≤ s.k ^ 2 := by
    linarith [Nat.mul_le_mul_right (s.d ^ 2 * s.z ^ 6) (s.card_equation.ge.trans s.equations_le), Nat.mul_le_mul_left s.k plane]
  have count : (4 * (s.planes * (s.z * s.d ^ 2 * s.z ^ 2) ^ 2) : ℝ) ≤ s.k ^ 2 := by exact_mod_cast count
  rw [← mul_div_assoc, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (Nat.cast_pos.2 s.k_pos) 2)]
  linarith

/-- The expected number of large errors, as a fraction of `z ^ 9`. -/
theorem few_large_errors : ((s.z * #s.Equation : ℕ) : ℝ) * (s.z ^ 2 / s.k) / (s.z ^ 9 : ℕ) ≤ 1 / 4 := by
  have count : 4 * (s.z * #s.Equation * s.z ^ 2) ≤ s.k * s.z ^ 9 := by
    linarith [Nat.mul_le_mul_right (s.z ^ 3) s.equations_le, Nat.mul_le_mul_left s.k (s.absorb 8 8 9)]
  have count : 4 * (((s.z * #s.Equation : ℕ) : ℝ) * s.z ^ 2) ≤ s.k * (s.z ^ 9 : ℕ) := by exact_mod_cast count
  rw [← mul_div_assoc, div_div, div_le_iff₀ (mul_pos (Nat.cast_pos.2 s.k_pos) (Nat.cast_pos.2 (Nat.pow_pos s.z_pos)))]
  linarith

/-- The expected number of small errors in `2 z` random equations. -/
theorem few_small_errors {t : ℕ} (le : t ≤ s.maxOnes) : t * (((2 * s.z : ℕ) : ℝ) / #s.Equation) ≤ ((s.z : ℝ) ^ 17)⁻¹ := by
  have count : t * (2 * s.z) * s.z ^ 17 ≤ #s.Equation := by
    linarith [Nat.mul_le_mul_right (s.z ^ 18) le, Nat.mul_le_mul_right (s.z ^ 3) s.maxOnes_le, s.room 3,
      Nat.zero_le (s.k * s.z ^ 3)]
  rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (Nat.cast_pos.2 s.equations_pos) (pow_pos (Nat.cast_pos.2 s.z_pos) _), one_mul]
  exact_mod_cast count

end Sizes
end DecodingToLWE.Lines
