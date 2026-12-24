import CliqueCounting.Batching
import Shared.Algebra.Codes.Volume
import Shared.Probability.Concentration.Hoeffding

/-!
# A batch is a set of diameters (Section 3)

The vertices are the points of a grid with long sides and many dimensions. Almost all pairs of points are nearly the same
distance apart, and the exceptions are kept. The other pairs are batched by midpoint, length and the color of one end. Two pairs
of a batch are then diameters of one sphere, and their cross term is a chord that is short enough to be an exception.
-/

noncomputable section

namespace CliqueCounting.Grid

open Finset

variable (δ : ℚ) (m : ℕ)

/-! ## The parameters (3.1) -/

/-- The width of the window of usual squared distances, for each dimension. -/
def κ : ℚ := δ / 2

/-- The side of the grid. -/
def q : ℕ := ⌈(2 : ℝ) ^ (4 / δ : ℝ)⌉₊

/-- The fraction of the pairs that are kept is `n ^ (-η)`. -/
def η : ℝ := κ δ ^ 2 / (2 * q δ ^ 4 * Real.log (q δ))

/-- The mean squared distance, for each dimension. -/
def μ : ℚ := (q δ ^ 2 - 1) / 6

/-- The number of colors. -/
def colors : ℕ := 2 ^ m * q δ ^ ⌊(κ δ * m : ℝ)⌋₊

/-- The grid. It has `n = q ^ m` points. -/
abbrev Point := Fin m → Fin (q δ)

/-- A label consists of a sum of two points, a squared distance and a color. -/
abbrev Label := (Fin m → Fin (2 * q δ - 1)) × Fin (q δ ^ 2 * m + 1) × Fin (colors δ m)

variable {δ m}

theorem one_lt_q (hδ : 0 < δ) : 1 < q δ :=
  Nat.lt_ceil.2 (Nat.cast_one.trans_lt (Real.one_lt_rpow one_lt_two (div_pos four_pos (Rat.cast_pos.2 hδ))))

theorem η_pos (hδ : 0 < δ) : 0 < η δ := by
  have side : (1 : ℝ) < q δ := by exact_mod_cast one_lt_q hδ
  have : (0 : ℝ) < κ δ := by exact_mod_cast half_pos hδ
  have := Real.log_pos side
  unfold η
  positivity

theorem η_lt_half (hδ : 0 < δ) (lt : δ < 1) : η δ < 1 / 2 := by
  have side : (2 : ℝ) ≤ q δ := by exact_mod_cast one_lt_q hδ
  have width : (κ δ : ℝ) ^ 2 ≤ 1 := by exact_mod_cast pow_le_one₀ (half_pos hδ).le (by linarith)
  have log : 1 / 2 ≤ Real.log (q δ) := by linarith [Real.log_le_log two_pos side, Real.log_two_gt_d9]
  have := mul_le_mul (pow_le_pow_left₀ zero_le_two side 4) log (by norm_num) (by positivity)
  rw [η, div_lt_iff₀] <;> linarith

/-- This is not an algorithm to run (Section 2.4). With `γ = ω - 2 ≤ 0.38` and `δ ≤ γ / 2`, the side of the grid is above two million
and the saving `η γ` is below `10 ^ (-29)`. -/
theorem saving_lt (hδ : 0 < δ) {γ : ℝ} (half : δ ≤ γ / 2) (hγ : γ ≤ 38 / 100) : 2000000 < q δ ∧ η δ * γ < 1 / 10 ^ 29 := by
  have pos : (0 : ℝ) < δ := Rat.cast_pos.2 hδ
  have power : (2 : ℝ) ^ (21 : ℝ) ≤ q δ :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ pos).2 (by linarith))).trans (Nat.le_ceil _)
  have side : (2000000 : ℝ) < q δ := lt_of_lt_of_le (by norm_num) power
  have width : (κ δ : ℝ) = δ / 2 := by simp [κ]
  have log : 14 ≤ Real.log (q δ) := by linarith [Real.le_log_of_rpow_le two_pos power, Real.log_two_gt_d9]
  have small : η δ ≤ (1 / 10) ^ 2 / (2 * 2000000 ^ 4 * 14) := by
    rw [η, width]
    gcongr ?_ ^ 2 / (2 * ?_ ^ 4 * ?_)
    linarith
  exact ⟨by exact_mod_cast side, (mul_le_mul small hγ (by linarith) (by norm_num)).trans_lt (by norm_num)⟩

/-- With `ω = 9 / 4`, the side is at least `2 ^ 32` and the saving is below `10 ^ (-43)`. -/
theorem saving_lt_of_quarter (hδ : 0 < δ) {γ : ℝ} (half : δ ≤ γ / 2) (hγ : γ ≤ 1 / 4) : 2 ^ 32 ≤ q δ ∧ η δ * γ < 1 / 10 ^ 43 := by
  have pos : (0 : ℝ) < δ := Rat.cast_pos.2 hδ
  have power : (2 : ℝ) ^ (32 : ℝ) ≤ q δ :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ pos).2 (by linarith))).trans (Nat.le_ceil _)
  have side : (2 ^ 32 : ℝ) ≤ q δ := le_of_eq_of_le (by norm_num) power
  have width : (κ δ : ℝ) = δ / 2 := by simp [κ]
  have log : 22 ≤ Real.log (q δ) := by linarith [Real.le_log_of_rpow_le two_pos power, Real.log_two_gt_d9]
  have small : η δ ≤ (1 / 16) ^ 2 / (2 * (2 ^ 32) ^ 4 * 22) := by
    rw [η, width]
    gcongr ?_ ^ 2 / (2 * ?_ ^ 4 * ?_)
    linarith
  exact ⟨by exact_mod_cast side, (mul_le_mul small hγ (by linarith) (by norm_num)).trans_lt (by norm_num)⟩

/-! ## The kept pairs and the batches -/

/-- `‖u - v‖²`. -/
def sqDist (u v : Point δ m) : ℕ := ∑ i, (u i - v i : ℤ).natAbs ^ 2

private theorem cast_gap {R : Type} [CommRing R] (a b : ℕ) : (((a - b : ℤ).natAbs ^ 2 : ℕ) : R) = (a - b) ^ 2 := by
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  push_cast
  rfl

private theorem gap_le {s : ℕ} (a b : Fin s) : (a - b : ℤ).natAbs ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem cast_sqDist {R : Type} [CommRing R] (u v : Point δ m) : (sqDist u v : R) = ∑ i, ((u i : ℕ) - (v i : ℕ) : R) ^ 2 := by
  simp only [sqDist, Nat.cast_sum, cast_gap]

theorem sqDist_comm (u v : Point δ m) : sqDist u v = sqDist v u := sum_congr rfl fun _ _ => congrArg (· ^ 2) (by omega)

/-- A pair is *kept* if its squared length lies outside the window of width `κ m` around the mean. -/
def Kept (p : Point δ m × Point δ m) : Prop := κ δ * m / 2 ≤ |sqDist p.1 p.2 - μ δ * m|

variable (δ m) in
/-- Two points are *near* if their squared distance is less than the width of the window. So (3.2) says that `χ` is a coloring of
this graph. -/
def near : SimpleGraph (Point δ m) where
  Adj u v := u ≠ v ∧ sqDist u v < κ δ * m
  symm := ⟨fun u v h => ⟨h.1.symm, sqDist_comm u v ▸ h.2⟩⟩

instance : DecidableRel (near δ m).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Definition 3.1.** The label of `(u, v)` is `(u + v, ‖u - v‖², χ u)`. -/
def label (χ : Point δ m → Fin (colors δ m)) (p : Point δ m × Point δ m) : Label δ m :=
  (fun i => ⟨p.1 i + p.2 i, by omega⟩,
    ⟨sqDist p.1 p.2, Nat.lt_succ_of_le ((sum_le_sum fun _ _ => gap_le ..).trans_eq (by simp [mul_comm]))⟩, χ p.1)

/-- Two diameters of a sphere are the diagonals of a rectangle. -/
theorem pythagoras {u₁ v₁ u₂ v₂ : Point δ m} (midpoint : ∀ i, (u₁ i + v₁ i : ℕ) = u₂ i + v₂ i)
    (length : sqDist u₁ v₁ = sqDist u₂ v₂) : sqDist u₁ v₂ + sqDist u₁ u₂ = sqDist u₁ v₁ := by
  have parallelogram : 2 * (sqDist u₁ v₂ + sqDist u₁ u₂ : ℤ) = sqDist u₁ v₁ + sqDist u₂ v₂ := by
    simp only [cast_sqDist, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show ((v₂ i : ℕ) : ℤ) = u₁ i + v₁ i - u₂ i by have := midpoint i; omega]
    ring
  omega

/-- **Lemma 3.2(c).** The batches are induced matchings: the diameter lies inside the window, and the chord is shorter by at least
the width of the window. -/
theorem kept_cross (χ : (near δ m).Coloring (Fin (colors δ m))) {u₁ v₁ u₂ v₂ : Point δ m} (usual : ¬Kept (u₁, v₁))
    (same : label χ (u₁, v₁) = label χ (u₂, v₂)) (ne : (u₁, v₁) ≠ (u₂, v₂)) : Kept (u₁, v₂) := by
  simp only [label, Prod.mk.injEq, funext_iff, Fin.mk.injEq] at same
  obtain ⟨midpoint, length, color⟩ := same
  have distinct : u₁ ≠ u₂ := by
    rintro rfl
    exact ne (congrArg _ (funext fun i => Fin.ext (Nat.add_left_cancel (midpoint i))))
  have far : κ δ * m ≤ sqDist u₁ u₂ := not_lt.1 fun close => χ.valid ⟨distinct, close⟩ color
  have chord : (sqDist u₁ v₂ + sqDist u₁ u₂ : ℚ) = sqDist u₁ v₁ := by exact_mod_cast pythagoras midpoint length
  have inside : sqDist u₁ v₁ - μ δ * m < κ δ * m / 2 := (le_abs_self _).trans_lt (not_le.1 usual)
  exact le_abs.2 (.inr (by dsimp only; linarith))

/-- The kept pairs and the batches of the grid. -/
def batching (χ : (near δ m).Coloring (Fin (colors δ m))) : Batching (Point δ m) (Label δ m) :=
  ⟨Kept, label χ, fun usual _ => kept_cross χ usual⟩

/-! ## Counting -/

/-- Few points are near a given one, so there are enough colors for a greedy coloring. -/
theorem degree_near_lt (hδ : 0 < δ) (u : Point δ m) : (near δ m).degree u < colors δ m := by
  have differ (v : Point δ m) : hammingDist v u ≤ sqDist u v := (card_filter ..).trans_le <| sum_le_sum fun i _ => by
    split_ifs with ne
    exacts [Nat.one_le_pow _ _ (by have := Fin.val_ne_of_ne ne; omega), Nat.zero_le _]
  calc (near δ m).degree u < #{v | hammingDist v u ≤ ⌊(κ δ * m : ℝ)⌋₊} := by
        refine card_lt_card ((ssubset_iff_of_subset fun v mem => ?_).2 ⟨u, by simp, by simp⟩)
        have close : sqDist u v < κ δ * m := ((SimpleGraph.mem_neighborFinset ..).1 mem).2
        exact mem_filter.2 ⟨mem_univ _, (differ v).trans (Nat.le_floor (by exact_mod_cast close.le))⟩
    _ ≤ colors δ m := by
      have side : (1 : ℝ) < q δ := by exact_mod_cast one_lt_q hδ
      have pos := one_pos.trans side
      have ball := Code.ballVolume_mul_pow_le (q δ) m ⌊(κ δ * m : ℝ)⌋₊ (inv_nonneg.2 pos.le) (inv_le_one_of_one_le₀ side.le)
      have : ((q δ - 1 : ℕ) : ℝ) * (q δ : ℝ)⁻¹ ≤ 1 := (div_le_one pos).2 (by exact_mod_cast Nat.sub_le ..)
      replace ball := ball.trans (pow_le_pow_left₀ (by positivity) (show _ ≤ (2 : ℝ) by linarith) m)
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos pos _)] at ball
      rw [Code.card_ball, Fintype.card_fin, Fintype.card_fin, colors]
      exact_mod_cast ball

private theorem sum_sq_sub (s : ℕ) : ∑ p : Fin s × Fin s, ((p.1 : ℕ) - (p.2 : ℕ) : ℝ) ^ 2 = s ^ 2 * (s ^ 2 - 1) / 6 := by
  have moments : ∑ a : Fin s, ((a : ℕ) : ℝ) = s * (s - 1) / 2 ∧ ∑ a : Fin s, ((a : ℕ) : ℝ) ^ 2 = s * (s - 1) * (2 * s - 1) / 6 := by
    induction s with
    | zero => simp
    | succ s ih =>
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
      constructor <;> ring
  simp only [Fintype.sum_prod_type, sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, moments]
  ring

open Classical in
/-- **Lemma 3.2(a).** By Hoeffding's inequality, at most `2 n ^ (2 - η)` pairs are kept. -/
theorem card_kept_le (hδ : 0 < δ) (hm : 0 < m) :
    #{p : Point δ m × Point δ m | Kept p} ≤ 2 * ((q δ ^ m : ℕ) : ℝ) ^ (2 - η δ) := by
  have side : (1 : ℝ) < q δ := by exact_mod_cast one_lt_q hδ
  have pos := one_pos.trans side
  have dimension : (0 : ℝ) < m := by exact_mod_cast hm
  have : Nonempty (Fin (q δ)) := ⟨⟨1, one_lt_q hδ⟩⟩
  have mean : (unif (Fin (q δ) × Fin (q δ))).ex (fun p => ((p.1 : ℕ) - (p.2 : ℕ) : ℝ) ^ 2) = μ δ := by
    rw [ex_unif, sum_sq_sub, μ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    field_simp
  have hoeffding := hoeffding_unif_mean (ι := Fin m) (ε := κ δ / 2) (l := 0) (u := q δ ^ 2)
    (fun p : Fin (q δ) × Fin (q δ) => ((p.1 : ℕ) - (p.2 : ℕ) : ℝ) ^ 2)
    (fun p => ⟨sq_nonneg _, by rw [← cast_gap]; exact_mod_cast gap_le p.1 p.2⟩) (by exact_mod_cast (half_pos (half_pos hδ)).le)
  have total : (Fintype.card (Fin m → Fin (q δ) × Fin (q δ)) : ℝ) = ((q δ : ℝ) ^ m) ^ 2 := by simp [mul_pow, sq]
  rw [mean, pr_unif, total, div_le_iff₀ (pow_pos (pow_pos pos m) 2)] at hoeffding
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (fun p i => (p.1 i, p.2 i)) (fun p kept => ?_) fun p _ p' _ eq => ?_))
    (hoeffding.trans_eq ?_)
  · have : (κ δ * m / 2 : ℝ) ≤ |(sqDist p.1 p.2 - μ δ * m : ℝ)| := by exact_mod_cast (mem_filter.1 kept).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [Fintype.card_fin, ← cast_sqDist, div_sub' dimension.ne', abs_div, abs_of_pos dimension, le_div_iff₀ dimension,
      mul_comm (m : ℝ)]
    linarith
  · exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun eq i)) (funext fun i => congrArg Prod.snd (congrFun eq i))
  · have log := Real.log_pos side
    rw [Nat.cast_pow, sub_eq_neg_add 2, Real.rpow_add (pow_pos pos m), Real.rpow_two, Real.rpow_def_of_pos (pow_pos pos m),
      Real.log_pow, η, Fintype.card_fin, sub_zero, mul_assoc]
    congr 3
    field_simp

/-- **Lemma 3.2(b).** There are `O(n ^ (1 + δ))` labels. -/
theorem card_label_le (hδ : 0 < δ) : Fintype.card (Label δ m) ≤ 2 * q δ ^ 3 * ((q δ ^ m : ℕ) : ℝ) ^ (1 + δ : ℝ) := by
  have side : (1 : ℝ) < q δ := by exact_mod_cast one_lt_q hδ
  have pos := one_pos.trans side
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have width : (0 : ℝ) ≤ κ δ := by exact_mod_cast (half_pos hδ).le
  have odd : (0 : ℝ) < 2 * q δ - 1 := by linarith
  -- The lengths fit into the difference between `(2 q - 1) ^ m` and `(2 q) ^ m`.
  have spheres : (2 * q δ - 1 : ℝ) ^ m * (q δ ^ 2 * m + 1) ≤ 2 * q δ ^ 3 * (2 * q δ) ^ m := calc
    _ ≤ (2 * q δ - 1 : ℝ) ^ m * (2 * q δ ^ 3 * (1 + m * (2 * q δ : ℝ)⁻¹)) := by
      have : (2 * q δ ^ 3 * (1 + m * (2 * q δ : ℝ)⁻¹) : ℝ) = q δ ^ 2 * m + 2 * q δ ^ 3 := by field_simp; ring
      exact mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ (n := 3) side.le]) (pow_pos odd m).le
    _ ≤ (2 * q δ - 1 : ℝ) ^ m * (2 * q δ ^ 3 * (1 + (2 * q δ : ℝ)⁻¹) ^ m) := by
      gcongr
      exact one_add_mul_le_pow (le_trans (by norm_num) (inv_nonneg.2 (by linarith))) m
    _ ≤ _ := by
      rw [mul_left_comm, ← mul_pow]
      gcongr _ * ?_ ^ m
      have := mul_inv_cancel₀ (mul_pos two_pos pos).ne'
      linarith [inv_pos.2 (mul_pos two_pos pos)]
  have four : (4 : ℝ) ≤ (q δ : ℝ) ^ (κ δ : ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) (Nat.le_ceil _) width)
    rw [← Real.rpow_mul zero_le_two, show (4 / δ * κ δ : ℝ) = 2 by rw [κ]; push_cast; field_simp; norm_num, Real.rpow_two]
    norm_num
  have near : (q δ : ℝ) ^ ⌊(κ δ * m : ℝ)⌋₊ ≤ ((q δ : ℝ) ^ (κ δ : ℝ)) ^ m := by
    rw [← Real.rpow_mul_natCast pos.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le side.le (Nat.floor_le (mul_nonneg width m.cast_nonneg))
  calc (Fintype.card (Label δ m) : ℝ)
      = (2 * q δ - 1 : ℝ) ^ m * (q δ ^ 2 * m + 1) * (2 ^ m * q δ ^ ⌊(κ δ * m : ℝ)⌋₊) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        simp [colors, mul_assoc, Nat.cast_sub (show 1 ≤ 2 * q δ by have := one_lt_q hδ; omega)]
    _ ≤ 2 * q δ ^ 3 * (2 * q δ) ^ m * (2 ^ m * ((q δ : ℝ) ^ (κ δ : ℝ)) ^ m) := by gcongr ?_ * (_ * ?_)
    _ = 2 * q δ ^ 3 * (q δ * 4 * (q δ : ℝ) ^ (κ δ : ℝ)) ^ m := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num]
        simp only [mul_pow]
        ring
    _ ≤ 2 * q δ ^ 3 * (q δ * (q δ : ℝ) ^ (κ δ : ℝ) * (q δ : ℝ) ^ (κ δ : ℝ)) ^ m := by gcongr
    _ = _ := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul pos.le, mul_comm (m : ℝ), Real.rpow_mul_natCast pos.le,
          show (1 + δ : ℝ) = 1 + κ δ + κ δ by rw [κ]; push_cast; ring, Real.rpow_add pos, Real.rpow_add pos, Real.rpow_one]

end CliqueCounting.Grid
