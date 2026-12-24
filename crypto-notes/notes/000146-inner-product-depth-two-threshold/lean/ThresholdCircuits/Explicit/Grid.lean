import ThresholdCircuits.Networks.Wires
import ThresholdCircuits.Reductions.Gadget
import ThresholdCircuits.Reductions.Loads

/-!
# A fine grid of crossings, rounded to a coarse grid of sites

There are `n` lines in each of two directions, and each line has `r` lanes of `q` bits. We use coordinates in which the
lines are diagonal, so that each crossing joins the corners of a unit square. Dividing the coordinates by `z` collapses
all these squares, except in one residue class for each coordinate.
-/

noncomputable section

namespace ThresholdCircuits.Grid

open Finset

/-- A bit of the grid: its direction, its line, its lane, and its number in the lane. -/
abbrev Wire (n r q : ℕ) : Type := Bool × Fin n × Fin r × Fin q

/-- A crossing: two lines and a lane. -/
abbrev Cell (n r : ℕ) : Type := Fin n × Fin n × Fin r

/-- A point with two natural coordinates. -/
abbrev Point : Type := Bool → ℕ

variable {n r q m z : ℕ}

/-- The crossings cut each wire into `n + 1` segments. This is the segment at a leg of a crossing. -/
def segment (p : Cell n r × Fin 4 × Fin q) : Wire n r q × Fin (n + 1) :=
  match p with
  | ((a, b, l), 0, i) => ((false, a, l, i), b.castSucc)
  | ((a, b, l), 1, i) => ((true, b, l, i), a.castSucc)
  | ((a, b, l), 2, i) => ((false, a, l, i), b.succ)
  | ((a, b, l), 3, i) => ((true, b, l, i), a.succ)

/-- The first and the last segment of a wire. -/
def endSegment : Wire n r q ⊕ Wire n r q → Wire n r q × Fin (n + 1) := Sum.elim (·, 0) (·, .last n)

/-- The grid computes the bare wires. -/
theorem wireTensor_eq (x : Wire n r q ⊕ Wire n r q → Bool) :
    wireTensor (Wire n r q) x = ∑ u : Wire n r q × Fin (n + 1) → Bool,
      (if ∀ e, x e = u (endSegment e) then 1 else 0) * ∏ c, diagonals q fun e => u (segment (c, e)) := by
  rw [Fintype.sum_eq_single fun s => x (.inl s.1)]
  · rw [prod_eq_one fun ⟨a, b, l⟩ _ => by exact ite_eq_left fun _ => ⟨rfl, rfl⟩, mul_one]
    exact if_congr ⟨fun h => Sum.rec (fun _ => rfl) fun w => (h w).symm, fun h w => (h (.inr w)).symm⟩ rfl rfl
  intro u hu
  by_contra ne
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 ne
  have ends := (ite_ne_right_iff.1 h₁).1
  have cells (c) := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 h₂ c (mem_univ _))).1
  refine hu (funext fun ⟨⟨d, a, l, i⟩, b⟩ => ?_)
  induction b using Fin.induction with
  | zero => exact (ends (.inl _)).symm
  | succ b ih =>
    cases d
    exacts [(cells (a, b, l) i).1.symm.trans ih, (cells (b, a, l) i).2.symm.trans ih]

/-- Where the line `a` of the direction `d` is after `b` crossings. -/
def along (n : ℕ) (d : Bool) (a b : ℕ) : Point
  | false => a + b
  | true => bif d then a + (n - b) else n - (a + 1) + b

/-- Where a segment is. -/
def position (s : Wire n r q × Fin (n + 1)) : Point := along n s.1.1 s.1.2.1 s.2

/-- The corner 0 of a crossing. -/
def base (c : Cell n r) : Point := along n false c.1 c.2.1

/-- The corners of the unit square. -/
def corner : Fin 4 → Point
  | 0, _ | 1, false | 3, true => 0
  | _, _ => 1

/-- The four legs of a crossing are at the corners of a unit square. -/
theorem position_segment (p : Cell n r × Fin 4 × Fin q) : position (segment p) = base p.1 + corner p.2.1 := by
  obtain ⟨⟨a, b, l⟩, u, i⟩ := p
  funext k
  fin_cases u <;> cases k <;> simp [position, segment, base, corner, along] <;> omega

/-- Taxicab distance. -/
def blocks (u v : Point) : ℝ := ∑ k, |(u k : ℝ) - v k|

/-- The difference of two corners in the coordinate `k`. -/
def apart (k : Bool) (u v : Fin 4) : ℝ := |(corner u k : ℝ) - corner v k|

theorem len_taxicab (y : Load (Fin 4)) : len taxicab y = ∑ k, len (apart k) y := by
  rw [Fintype.sum_bool, ← len_fun_add]
  congr 1
  funext u v
  fin_cases u <;> fin_cases v <;> simp [taxicab, apart, corner, one_add_one_eq_two]

/-- Divide by `z`, so that the result jumps after the residue `t k`. -/
def site (t : Bool → Fin z) (p : Point) : Point := fun k => (p k + (z - 1 - t k)) / z

/-- A side of a square survives the rounding only if it is on a jump. -/
theorem site_corner (t : Bool → Fin z) (p : Point) (u : Fin 4) (k : Bool) :
    site t (p + corner u) k = site t p k + if p k % z = t k % z then corner u k else 0 := by
  have ht := (t k).2
  obtain e | e : corner u k = 0 ∨ corner u k = 1 := by clear ht; revert u k; decide
  · simp [site, e]
  simp only [site, Pi.add_apply, e]
  rw [add_right_comm, Nat.succ_div, show p k + (z - 1 - t k) + 1 = p k + z - t k by omega]
  refine congrArg _ (if_congr ?_ rfl rfl)
  rw [← Nat.modEq_iff_dvd' (by omega), Nat.ModEq, Nat.add_mod_right, eq_comm]

/-- After rounding, a crossing has length only in the coordinates in which it is on a jump. -/
theorem len_rounded (t : Bool → Fin z) (p : Point) (y : Load (Fin 4)) :
    len blocks (push (fun u => site t (p + corner u)) y) = ∑ k, if p k % z = t k % z then len (apart k) y else 0 := by
  simp only [len_push, blocks, Fintype.sum_bool, len_fun_add, site_corner]
  congr 1 <;> split_ifs <;> simp <;> rfl

theorem site_near (t : Bool → Fin z) (p : Point) (k : Bool) : p k / z ≤ site t p k ∧ site t p k ≤ p k / z + 1 :=
  ⟨Nat.div_le_div_right (by omega), (Nat.div_le_div_right (by omega)).trans (Nat.add_div_right _ (t k).pos).le⟩

/-- The coarse grid. -/
def sites (m : ℕ) : Finset Point := Fintype.piFinset fun _ => range (2 * m + 2)

theorem site_mem (t : Bool → Fin z) {p : Point} (h : ∀ k, p k ≤ 2 * (z * m)) : site t p ∈ sites m :=
  Fintype.mem_piFinset.2 fun k => mem_range.2 (by
    have := (site_near t p k).2
    have : p k / z ≤ 2 * m := Nat.div_le_of_le_mul ((h k).trans_eq (by ring))
    omega)

theorem position_le (s : Wire n r q × Fin (n + 1)) (k : Bool) : position s k ≤ 2 * n := by
  obtain ⟨⟨d, a, _⟩, b⟩ := s
  cases d <;> cases k <;> simp [position, along] <;> omega

theorem corner_le (c : Cell n r) (u : Fin 4) (k : Bool) : (base c + corner u) k ≤ 2 * n :=
  position_segment (q := 1) (c, u, 0) ▸ position_le _ k

/-- Each group of `z` lines has its ends at the ends of a line of the coarse grid. -/
def ends (m z : ℕ) (w : Wire (z * m) r q) : Point × Point := (along m w.1 (w.2.1 / z) 0, along m w.1 (w.2.1 / z) m)

theorem endLoc_ends (hz : 0 < z) (e : Wire (z * m) r q ⊕ Wire (z * m) r q) (k : Bool) :
    endLoc (ends m z) e k = position (endSegment e) k / z := by
  rcases e with ⟨d, a, _⟩ | ⟨d, a, _⟩ <;> cases d <;> cases k <;>
    simp [endLoc, ends, position, endSegment, along, Nat.add_mul_div_left _ _ hz, Nat.mul_sub_div _ _ _ a.2]

theorem endLoc_mem (hz : 0 < z) (e : Wire (z * m) r q ⊕ Wire (z * m) r q) : endLoc (ends m z) e ∈ sites m :=
  Fintype.mem_piFinset.2 fun k => mem_range.2 (by
    have : position (endSegment e) k / z ≤ 2 * m := Nat.div_le_of_le_mul ((position_le _ k).trans_eq (by ring))
    rw [endLoc_ends hz]
    omega)

/-- Whatever the shift, the end of a fine line is rounded to a site next to the end of its coarse line. -/
theorem blocks_endLoc_le (t : Bool → Fin z) (e : Wire (z * m) r q ⊕ Wire (z * m) r q) :
    blocks (endLoc (ends m z) e) (site t (position (endSegment e))) ≤ 2 := by
  refine (sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans (by simp)
  obtain ⟨h₁, h₂⟩ := site_near t (position (endSegment e)) k
  rw [← endLoc_ends (t k).pos] at h₁ h₂
  have h₁ := (Nat.cast_le (α := ℝ)).2 h₁
  have h₂ := (Nat.cast_le (α := ℝ)).2 h₂
  push_cast at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem blocks_nonneg (u v : Point) : 0 ≤ blocks u v := sum_nonneg fun _ _ => abs_nonneg _

theorem one_le_blocks {u v : Point} (h : u ≠ v) : 1 ≤ blocks u v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  exact (Nat.pairwise_one_le_dist hk).trans
    (single_le_sum (f := fun k => |(u k : ℝ) - v k|) (fun _ _ => abs_nonneg _) (mem_univ k))

end ThresholdCircuits.Grid
