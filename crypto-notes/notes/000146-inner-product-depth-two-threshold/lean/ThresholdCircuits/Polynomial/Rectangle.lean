import ThresholdCircuits.Polynomial.Length

/-!
# Three networks in a rectangle

The inputs and outputs of an operator on two wires are put at the corners of a flat rectangle, of width `4` and height
`2 η`, where `n η² = 60`. The operator that swaps the wires is then a crossing. Every operator has a network as short as
the crossing. An operator of low rank has a shorter one, and so has an operator of low Schmidt rank.
-/

noncomputable section

namespace ThresholdCircuits.Auxiliary

open Finset
open Complex (dist_mk)

variable {n k : ℕ}

/-- Half the height of the rectangle. -/
def η (n : ℕ) : ℝ := √(60 / n)

theorem η_pos (hn : 4000 ≤ n) : 0 < η n := Real.sqrt_pos.2 (div_pos (by norm_num) (Nat.cast_pos.2 (by omega)))

theorem mul_η_sq (hn : 4000 ≤ n) : n * η n ^ 2 = 60 := by
  rw [η, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]

theorem η_le (hn : 4000 ≤ n) : η n ≤ 1 / 8 := by
  have : (4000 : ℝ) ≤ n := mod_cast hn
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by linarith)]; linarith⟩

/-- The distance from a corner to the centre. -/
def radius (n : ℕ) : ℝ := √(4 + η n ^ 2)

theorem le_radius (hn : 4000 ≤ n) : 2 + 499 / 2000 * η n ^ 2 ≤ radius n := by
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (η_pos hn).le (η_le hn) 2) (sq_nonneg (η n))
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (η n)])

/-- Two wires along the diagonals of the rectangle. -/
def rectangle (hn : 4000 ≤ n) (n₁ n₂ : ℕ) : Crossing where
  a := ⟨-2, η n⟩
  b := ⟨-2, -η n⟩
  c := ⟨2, -η n⟩
  d := ⟨2, η n⟩
  n₁ := n₁
  n₂ := n₂
  not_parallel := LinearIndependent.pair_iff.2 fun s t h => by
    simp only [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
      Complex.sub_im, Complex.zero_re, Complex.zero_im, smul_eq_mul] at h
    have := (η_pos hn).ne'
    grind
  meet := by
    refine ⟨0, ?_, ?_⟩ <;> exact ⟨2⁻¹, 2⁻¹, by norm_num [Complex.ext_iff]⟩

theorem rectangle_length (hn : 4000 ≤ n) (n₁ n₂ : ℕ) : (rectangle hn n₁ n₂).length = (n₁ + n₂) * (2 * radius n) := by
  have diagonal {x : ℝ} (h : x = 2 ^ 2 * (4 + η n ^ 2)) : √x = 2 * radius n := by
    rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le, radius]
  simp only [Crossing.length, rectangle, dist_mk]
  rw [diagonal (by ring), diagonal (by ring), add_mul]

theorem dist_horizontal (x x' y : ℝ) : dist (⟨x, y⟩ : Plane) ⟨x', y⟩ = |x - x'| := Complex.dist_of_im_eq rfl

theorem dist_vertical (x : ℝ) : dist (⟨x, η n⟩ : Plane) ⟨x, -η n⟩ = 2 * η n :=
  (Complex.dist_of_re_eq (by rfl)).trans (by simp [Real.dist_eq, ← two_mul, show 0 ≤ η n from Real.sqrt_nonneg _])

/-- Three sides connect the corners. -/
theorem rectangle_connected (hn : 4000 ≤ n) (n₁ n₂ : ℕ) : (rectangle hn n₁ n₂).EndsConnectedBy (4 + 4 * η n) := by
  let X := rectangle hn n₁ n₂
  refine ⟨[(X.a, X.b), (X.a, X.d), (X.d, X.c)], ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, X, rectangle, dist_vertical, dist_horizontal]
    rw [abs_of_neg (by norm_num)]; ring
  · simp only [List.forall_mem_cons]
    exact ⟨.rel _ _ (by simp [X]), .trans _ X.d _ (.rel _ _ (by simp [X])) (.rel _ _ (by simp [X])),
      .rel _ _ (by simp [X]), by simp⟩

/-! ## An operator as a tensor on the corners -/

/-- The bits of the two wires. -/
abbrev Wire (n k : ℕ) : Type := (Fin n ⊕ Fin k) ⊕ Fin n

/-- A position in a matrix: its row and its column. -/
abbrev Position (n k : ℕ) : Type := TwoWires n k × TwoWires n k

/-- Each bit enters at a corner on the left, and leaves at the opposite corner. -/
def corner (n k : ℕ) : Wire n k ⊕ Wire n k → Plane :=
  Sum.elim (Sum.elim (fun _ => ⟨-2, η n⟩) fun _ => ⟨-2, -η n⟩) (Sum.elim (fun _ => ⟨2, -η n⟩) fun _ => ⟨2, η n⟩)

/-- The column that the entering bits spell. -/
def column : (Wire n k → Bool) ≃ TwoWires n k :=
  (Equiv.sumArrowEquivProdArrow ..).trans ((Equiv.sumArrowEquivProdArrow ..).prodCongr (.refl _))

/-- The row that the leaving bits spell. The string that entered below leaves above. -/
def row : (Wire n k → Bool) ≃ TwoWires n k :=
  column.trans ⟨fun j => ((j.2, j.1.2), j.1.1), fun j => ((j.2, j.1.2), j.1.1), fun _ => rfl, fun _ => rfl⟩

/-- The position that the bits on the legs spell. -/
def position (x : Wire n k ⊕ Wire n k → Bool) : Position n k := (row fun w => x (.inr w), column fun w => x (.inl w))

/-- The length of the crossing. -/
def crossingLength (n k : ℕ) : ℝ := (2 * n + k) * (2 * radius n)

/-- The operator `A` has a network that is shorter than the crossing by `saving`. -/
def Saves (saving : ℝ) (A : Position n k → ℤ) : Prop :=
  HasLength (corner n k) (crossingLength n k - saving) fun x => A (position x)

/-- **Any operator** can be drawn with one node at the centre. -/
theorem saves_zero (A : Position n k → ℤ) : Saves 0 A := by
  refine (HasLength.star ⟨0, 0⟩ _).mono (le_of_eq ?_)
  norm_num [Fintype.sum_sum_type, corner, dist_mk, crossingLength, radius]
  ring

/-- **An operator of low rank** lets the wires merge over half the width. -/
theorem saves_of_rank (hn : 4000 ≤ n) (hk : k ≤ n) {r bits T : ℕ} (hr : r ≤ 2 ^ bits) (hT : bits + T = 2 * n + k)
    (f g : Fin r × TwoWires n k → ℤ) : Saves (2 * T - 91) (thin Prod.fst Prod.snd f g) := by
  refine (HasLength.of_products ⟨1, 0⟩ ⟨-1, 0⟩ Sum.isRight hr
    (f := fun s x => f (s, (position x).1)) (g := fun s x => g (s, (position x).2))
    (fun s x x' same => by simp only [position, fun w => same (.inr w) rfl])
    (fun s x x' same => by simp only [position, fun w => same (.inl w) rfl])).mono ?_
  have detour : √(1 + η n ^ 2) ≤ 1 + η n ^ 2 / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by linarith [sq_nonneg (η n ^ 2)]⟩
  have width : (0 : ℝ) ≤ 2 * n + k := by positivity
  have hT : (bits + T : ℝ) = 2 * n + k := mod_cast hT
  rw [dist_horizontal]
  norm_num [Fintype.sum_sum_type, corner, dist_mk, crossingLength]
  linarith [mul_le_mul_of_nonneg_left detour width, mul_le_mul_of_nonneg_left (le_radius hn) width, mul_η_sq hn,
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (k : ℝ) ≤ n) (sq_nonneg (η n))]

/-- **An operator of low Schmidt rank** keeps the wires apart, along the top and the bottom. -/
theorem saves_of_schmidtRank (hn : 4000 ≤ n) {r : ℕ} (hr : r ≤ 2 ^ ⌈√(n : ℝ)⌉₊)
    (f : Fin r × (Bits n × Bits k) × (Bits n × Bits k) → ℤ) (g : Fin r × Bits n × Bits n → ℤ) :
    Saves 44 (thin (fun p : Position n k => (p.1.1, p.2.1)) (fun p => (p.1.2, p.2.2)) f g) := by
  let upper : Wire n k ⊕ Wire n k → Bool := Sum.elim Sum.isLeft (Sum.elim Sum.isRight fun _ => true)
  refine (HasLength.of_products ⟨-2, η n⟩ ⟨-2, -η n⟩ upper hr
    (f := fun s x => f (s, (fun i => x (.inr (.inr i)), fun i => x (.inr (.inl (.inr i)))),
      fun i => x (.inl (.inl (.inl i))), fun i => x (.inl (.inl (.inr i)))))
    (g := fun s x => g (s, fun i => x (.inr (.inl (.inl i))), fun i => x (.inl (.inr i))))
    (fun s x x' same => by simp_all [upper]) (fun s x x' same => by simp_all [upper])).mono ?_
  have index : √n * η n ≤ 31 / 4 := by
    rw [η, ← Real.sqrt_mul n.cast_nonneg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    exact Real.sqrt_le_iff.2 (by norm_num)
  have diagonal : dist (⟨2, -η n⟩ : Plane) ⟨-2, η n⟩ = 2 * radius n := by
    simpa [Crossing.length, rectangle, dist_comm] using rectangle_length hn 1 0
  norm_num [Fintype.sum_sum_type, corner, upper, dist_horizontal, dist_vertical, diagonal, crossingLength,
    -Complex.dist_mk]
  linarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (Real.sqrt_nonneg n)).le (η_pos hn).le, η_le hn,
    mul_le_mul_of_nonneg_left (le_radius hn) (n.cast_nonneg : (0 : ℝ) ≤ n), mul_η_sq hn]

/-! ## Many copies -/

/-- The tensor `T` has a network that is shorter than `N` copies of the crossing by `6 N`. -/
def IsShort {N : ℕ} (T : Tensor N (Position n k) ℤ) : Prop :=
  HasLength (fun p : Fin N × _ => corner n k p.2) (N * (crossingLength n k - 6))
    fun x => T fun i => position fun l => x (i, l)

/-- It costs less than `5 N` to tell the corners which copies are which. -/
theorem isShort_mixed (hn : 4000 ≤ n) {N j : ℕ} {saving : ℝ} (A : Position n k → ℤ) {B : Position n k → ℤ}
    (hB : Saves saving B) (hj : j ≤ N) (enough : 11 * N ≤ j * saving) : IsShort (mixed N j A B) := by
  obtain ⟨τ, S, tree, short, ends⟩ := (rectangle_connected hn 1 1).exists_tree
  refine (((saves_zero A).mono (sub_zero _).le).mixed hB tree (fun l => ?_) hj).mono ?_
  · rcases l with (_ | _) | (_ | _)
    exacts [ends (.inl (.inl ⟨0, one_pos⟩)), ends (.inl (.inr ⟨0, one_pos⟩)), ends (.inr (.inl ⟨0, one_pos⟩)),
      ends (.inr (.inr ⟨0, one_pos⟩))]
  · have : len dist τ ≤ 5 := by linarith [η_le hn]
    linarith [mul_le_mul_of_nonneg_left this (N.cast_nonneg : (0 : ℝ) ≤ N)]

end ThresholdCircuits.Auxiliary
