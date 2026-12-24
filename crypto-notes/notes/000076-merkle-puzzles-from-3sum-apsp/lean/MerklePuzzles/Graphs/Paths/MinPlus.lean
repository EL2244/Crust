import MerklePuzzles.Graphs.Questions

/-!
# Min-plus products from triangles of weight zero (Lemma 12.10)

The product is found one bit at a time. When one more bit of the entries is taken into account, each entry of the
product doubles and then grows by 0, 1 or 2. Asking which edges lie in a triangle of weight zero tells these cases
apart.
-/

noncomputable section
namespace MerklePuzzles

variable {n W : ℕ}

/-- A square matrix with entries of absolute value at most `W`. -/
abbrev Square (n W : ℕ) : Type := Fin n → Fin n → Bounded W

/-- An integer that is known to be in range. -/
def Bounded.of (W : ℕ) (z : ℤ) : Bounded W := if h : |z| ≤ W then ⟨z, h⟩ else ⟨0, by simp⟩

theorem Bounded.val_of {z : ℤ} (h : -W ≤ z ∧ z ≤ W) : (Bounded.of W z).val = z := by
  rw [Bounded.of, dite_eq_left (abs_le.2 h)]

/-- The least of the sums `Y u z + Y' z v`. -/
def minPlus (Y Y' : Fin n → Fin n → ℤ) (u v : Fin n) : ℤ := ⨅ z, Y u z + Y' z v

section
variable (Y Y' : Fin n → Fin n → ℤ) (u v : Fin n)

theorem minPlus_attained : ∃ z, Y u z + Y' z v = minPlus Y Y' u v :=
  have : Nonempty (Fin n) := ⟨u⟩
  exists_eq_ciInf_of_finite

theorem minPlus_le (z : Fin n) : minPlus Y Y' u v ≤ Y u z + Y' z v := ciInf_le (Finite.bddBelow_range _) z

end

/-- The entries, made nonnegative, without their `i` low bits. -/
def coarse (i : ℕ) (Y : Square n W) (u v : Fin n) : ℤ := (((Y u v).val + W).toNat / 2 ^ i : ℕ)

theorem coarse_range (i : ℕ) (Y : Square n W) (u v : Fin n) : 0 ≤ coarse i Y u v ∧ coarse i Y u v ≤ 2 * W := by
  have := abs_le.1 (Y u v).2
  have := Nat.div_le_self ((Y u v).val + W).toNat (2 ^ i)
  unfold coarse
  generalize ((Y u v).val + W).toNat / 2 ^ i = y at *
  omega

theorem coarse_succ (i : ℕ) (Y : Square n W) (u v : Fin n) : coarse (i + 1) Y u v = coarse i Y u v / 2 := by
  unfold coarse
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rfl

/-- The min-plus product of the matrices without their `i` low bits. The paper calls it `C_i`. -/
def coarseProduct (i : ℕ) (Y : Square n W × Square n W) : Fin n → Fin n → ℤ := minPlus (coarse i Y.1) (coarse i Y.2)

section
variable (i : ℕ) (Y : Square n W × Square n W) (u v : Fin n)

theorem coarseProduct_range : 0 ≤ coarseProduct i Y u v ∧ coarseProduct i Y u v ≤ 4 * W := by
  obtain ⟨z, (eq : _ = coarseProduct i Y u v)⟩ := minPlus_attained (coarse i Y.1) (coarse i Y.2) u v
  have := coarse_range i Y.1 u z
  have := coarse_range i Y.2 z v
  omega

/-- At first no bits are left. -/
theorem coarseProduct_of_lt {i : ℕ} (lt : 2 * W < 2 ^ i) : coarseProduct i Y u v = 0 := by
  have zero (Y : Square n W) (u v : Fin n) : coarse i Y u v = 0 := by
    rw [coarse, Nat.div_eq_of_lt (by have := abs_le.1 (Y u v).2; omega)]; rfl
  obtain ⟨z, eq⟩ := minPlus_attained (coarse i Y.1) (coarse i Y.2) u v
  rw [coarseProduct, ← eq, zero, zero, add_zero]

/-- In the end all the bits are there. -/
theorem coarseProduct_zero : coarseProduct 0 Y u v - (2 * W : ℕ) = minPlus (Y.1 · ·) (Y.2 · ·) u v := by
  have shift (Y : Square n W) (u v : Fin n) : coarse 0 Y u v = Y u v + W := by
    have := abs_le.1 (Y u v).2
    rw [coarse, pow_zero, Nat.div_one]; omega
  obtain ⟨z, eq⟩ := minPlus_attained (coarse 0 Y.1) (coarse 0 Y.2) u v
  obtain ⟨z', eq'⟩ := minPlus_attained (Y.1 · ·) (Y.2 · ·) u v
  have le := minPlus_le (coarse 0 Y.1) (coarse 0 Y.2) u v z'
  have le' := minPlus_le (Y.1 · ·) (Y.2 · ·) u v z
  rw [shift, shift] at eq le
  rw [coarseProduct]
  omega

/-- One more bit of the product is given by two questions of the form "is this value attained?". -/
theorem coarseProduct_step :
    let m := 2 * coarseProduct (i + 1) Y u v
    coarseProduct i Y u v =
      if ∃ z, coarse i Y.1 u z + coarse i Y.2 z v = m then m
      else if ∃ z, coarse i Y.1 u z + coarse i Y.2 z v = m + 1 then m + 1 else m + 2 := by
  obtain ⟨z, eq⟩ := minPlus_attained (coarse i Y.1) (coarse i Y.2) u v
  obtain ⟨z', eq'⟩ := minPlus_attained (coarse (i + 1) Y.1) (coarse (i + 1) Y.2) u v
  have le := minPlus_le (coarse i Y.1) (coarse i Y.2) u v
  have le' := minPlus_le (coarse (i + 1) Y.1) (coarse (i + 1) Y.2) u v z
  rw [coarse_succ, coarse_succ] at eq' le'
  have := le z'
  dsimp only
  split_ifs with even odd <;> unfold coarseProduct at *
  · obtain ⟨y, _⟩ := even
    have := le y
    omega
  · obtain ⟨y, _⟩ := odd
    have := le y
    have := not_exists.1 even z
    omega
  · have := not_exists.1 even z
    have := not_exists.1 odd z
    omega

end

/-! ## The cost -/

variable [Scale] [Model] {good : Filter ℕ} {a : ℝ}

attribute [local instance] Grows.length

theorem Short.bounded (W : ℕ → ℕ) [param : Param W] : Short fun N => Bounded (W N) :=
  ⟨W, param.poly, fun N z i => by
    have := abs_le.1 z.2
    show (if i % 2 = 0 then if i / 2 = 0 then z.val.toNat else 0 else if i / 2 = 0 then (-z.val).toNat else 0) ≤ _
    split_ifs <;> omega⟩

namespace FindsTriangles
variable (h : FindsTriangles (fun N => N) good a) (le : 2 ≤ a) (W : ℕ → ℕ) [Param W]
include h le

/-- Given three matrices, which entries of the third are among the sums that the first two offer for that place? -/
theorem attained :
    Computes good a fun N (p : Square N (W N) × Square N (W N) × Square N (W N)) (u v : Fin N) =>
      decide (∃ z, (p.1 u z + p.2.1 z v : ℤ) = p.2.2 u v) := by
  have graph : Fast a fun N (p : Square N (W N) × Square N (W N) × Square N (W N)) (i j : Fin 3) (u v : Fin N) =>
    if j.val = 1 then (⟨-p.2.2 u v, (abs_neg _).trans_le (p.2.2 u v).2⟩ : Bounded (W N))
    else if i.val = 0 then p.1 u v else p.2.1 v u := .of_local
  refine ((h W).comp graph.computes).of_eq fun N p => ?_
  funext u v
  refine decide_eq_decide.2 (exists_congr fun z => ?_)
  suffices -(p.2.2 u v : ℤ) + p.1 u z + p.2.1 z v = 0 ↔ (p.1 u z + p.2.1 z v : ℤ) = p.2.2 u v by
    simpa [cliqueWeight, pairSum, Fin.sum_univ_three]
  omega

/-- One round. From the product without `i + 1` low bits, where `i + 1 = T - t`, two calls give one more bit. -/
theorem next_bit (T B : ℕ → ℕ) [Param T] [Small T] [Param B] (room : ∀ N, 8 * W N < B N) :
    ∃ next : ∀ N, (Square N (W N) × Square N (W N)) × ℕ × Square N (B N) → Square N (B N), Computes good a next ∧
      ∀ N Y, ∀ t < T N, next N (Y, t, fun u v => .of _ (coarseProduct (T N - t) Y u v)) =
        fun u v => .of _ (coarseProduct (T N - (t + 1)) Y u v) := by
  have : Local fun N (p : ℕ × Square N (W N) × Fin N × Fin N) => coarse (T N - p.1) p.2.1 p.2.2.1 p.2.2.2 :=
    .int_cast (.div_pow T (Param.poly (m := fun N => 2 * W N))
      (fun N p => by have := abs_le.1 (p.2.1 p.2.2.1 p.2.2.2).2; omega) fun _ _ => Nat.sub_le ..)
  have questions : Fast a fun N (p : (Square N (W N) × Square N (W N)) × ℕ × Square N (B N)) (ι : Fin 2) =>
    (fun u v => Bounded.of (B N) (coarse (T N - (p.2.1 + 1)) p.1.1 u v),
      fun u v => Bounded.of (B N) (coarse (T N - (p.2.1 + 1)) p.1.2 u v),
      fun u v => Bounded.of (B N) (p.2.2 u v + p.2.2 u v + ι.val)) := .of_local
  have round := (Computes.each questions (h.attained le B)).step fun N p answers (u v : Fin N) =>
    let m : ℤ := p.2.2 u v + p.2.2 u v
    Bounded.of (B N) (if answers 0 u v then m else if answers 1 u v then m + 1 else m + 2)
  refine ⟨_, round, fun N Y t lt => funext fun u => funext fun v => congrArg (Bounded.of (B N)) ?_⟩
  -- All the numbers are in range.
  have := room N
  have product (i : ℕ) : (Bounded.of (B N) (coarseProduct i Y u v)).val = coarseProduct i Y u v :=
    Bounded.val_of (by have := coarseProduct_range i Y u v; omega)
  have entry (i : ℕ) (Y : Square N (W N)) (u v : Fin N) : (Bounded.of (B N) (coarse i Y u v)).val = coarse i Y u v :=
    Bounded.val_of (by have := coarse_range i Y u v; omega)
  have guess (i : ℕ) (ι : Fin 2) :
      (Bounded.of (B N) (2 * coarseProduct i Y u v + ι.val)).val = 2 * coarseProduct i Y u v + ι.val :=
    Bounded.val_of (by have := coarseProduct_range i Y u v; omega)
  refine Eq.trans ?_ (coarseProduct_step (T N - (t + 1)) Y u v).symm
  simp only [product, entry, ← two_mul, guess, show T N - (t + 1) + 1 = T N - t by omega]
  simp

/-- **The min-plus product** takes `O(log n)` rounds. -/
protected theorem minPlus :
    Computes good a fun N (Y : Square N (W N) × Square N (W N)) => minPlus (Y.1 · ·) (Y.2 · ·) := by
  obtain ⟨c, bits⟩ := (Param.poly (m := fun N => 2 * W N)).exists_lt_two_pow
  obtain ⟨next, round, spec⟩ :=
    h.next_bit le W (fun N => c * logScale N) (fun N => 8 * W N + 1) fun _ => Nat.lt_succ_self _
  have := Short.bounded fun N => 8 * W N + 1
  have all := Computes.loop (fun N => c * logScale N)
    (fun N Y t u v => Bounded.of (8 * W N + 1) (coarseProduct (c * logScale N - t) Y u v))
    ((Fast.of_local (f := fun N _ _ _ => Bounded.of (8 * W N + 1) 0)).of_eq fun N Y => by
      simp only [Nat.sub_zero, coarseProduct_of_lt _ _ _ (bits N)])
    round spec
  refine (all.step fun N _ Z (u v : Fin N) => (Z u v).val - (2 * W N : ℕ)).of_eq fun N Y => ?_
  funext u v
  have := coarseProduct_range 0 Y u v
  rw [Nat.sub_self, Bounded.val_of (by omega), coarseProduct_zero]

end FindsTriangles
end MerklePuzzles
