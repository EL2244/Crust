import ThresholdCircuits.Linear.Grid

/-!
# Drawing the grid in a parallelogram

Translates of the crossing tile a parallelogram, with `z m` rows and as many columns. We scale the picture by `1 / z`,
and join each `z` neighbouring rows or columns to the same two terminals. The saving in the cells is of order `m ^ 2`
and the connections to the terminals cost only `O(m)`, so for a large `m` the grid is shorter than its straight wires.
-/

noncomputable section

namespace ThresholdCircuits.Crossing

open Finset Shared

variable (X : Crossing) {N z m : ℕ}

/-- Where a bit enters the crossing. -/
def start : X.Bit → Plane := Sum.elim (fun _ => X.a) fun _ => X.b

/-- The direction of a bit. -/
def along : X.Bit → Plane := Sum.elim (fun _ => X.c - X.a) fun _ => X.d - X.b

/-- The direction of the other wire. -/
def across : X.Bit → Plane := Sum.elim (fun _ => X.d - X.b) fun _ => X.c - X.a

/-- The terminals of the rows or columns number `l z, …, l z + z - 1`. -/
def terminals (m l : ℕ) (i : X.Bit) : Plane × Plane := (l * X.across i, l * X.across i + m * X.along i)

/-- Straight wires between the terminals. -/
def lines (m : ℕ) : Load Plane := ∑ l ∈ range m, ∑ i, {X.terminals m l i}

theorem len_lines : len dist (X.lines m) = m ^ 2 * X.length := by
  have (l : ℕ) (i : X.Bit) : dist (X.terminals m l i).1 (X.terminals m l i).2 = m * ‖X.along i‖ := by
    simp [terminals, dist_eq_norm]
  simp only [lines, len_sum, len_singleton, this]
  simp [Fintype.sum_sum_type, along, length, dist_comm X.a, dist_comm X.b, dist_eq_norm]
  ring

/-- The ends of a wire of the grid. -/
def gridEnds (z m N : ℕ) (w : X.Wire (z * m) N) : Plane × Plane := X.terminals m (w.1.1 / z) w.1.2

theorem loadOf_gridEnds (z0 : 0 < z) : loadOf (X.gridEnds z m N) = (N * z) • X.lines m := by
  refine (loadOf_fst fun w : Fin _ × _ => X.terminals m (w.1 / z) w.2).trans ?_
  rw [Fintype.card_fin, mul_smul, lines, smul_sum (r := z), ← sum_range_div z0, Finset.sum_range, loadOf,
    Fintype.sum_prod_type]

/-- Where the bit `i` of the row or column `l` is after `t` cells. -/
def position (z l : ℕ) (i : X.Bit) (t : ℕ) : Plane := (X.start i + t * X.along i + l * X.across i) / z

/-- The copy of the point `p` in the cell `c`. -/
def inCell (z : ℕ) {k : ℕ} (c : Fin k × Fin k) (p : Plane) : Plane :=
  (p + c.1.1 * (X.c - X.a) + c.2.1 * (X.d - X.b)) / z

/-- The ends of the rows and columns are within a fixed distance of their terminals. -/
theorem near_terminals : ∃ Δ : ℝ, ∀ {z m N : ℕ}, 0 < z → ∀ e, dist (endLoc (X.gridEnds z m N) e)
    (X.position z (X.endSegment e).1.1.1 (X.endSegment e).1.1.2 (X.endSegment e).2) ≤ Δ := by
  obtain ⟨Δ, hΔ⟩ := Finite.exists_le fun i => ‖X.start i‖ + ‖X.across i‖
  refine ⟨Δ, fun {z m N} z0 => ?_⟩
  have near (l : ℕ) (i : X.Bit) (v : Plane) :
      dist ((l / z : ℕ) * X.across i + v) ((X.start i + z * v + l * X.across i) / z) ≤ Δ := by
    have offset : (X.start i + z * v + l * X.across i) / z - ((l / z : ℕ) * X.across i + v) =
        (X.start i + (l % z : ℕ) * X.across i) / z := by
      have : (z : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z0.ne'
      rw [show (l : ℂ) = z * (l / z : ℕ) + (l % z : ℕ) from mod_cast (Nat.div_add_mod l z).symm]
      field_simp
      ring
    rw [dist_comm, dist_eq_norm, offset, norm_div, Complex.norm_natCast]
    refine le_trans ((div_le_iff₀' (by positivity)).2 ((norm_add_le ..).trans ?_)) (hΔ i)
    rw [norm_mul, Complex.norm_natCast, mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 z0))
      (by gcongr; exact (Nat.mod_lt _ z0).le)
  rintro (w | w)
  · simpa [endLoc, gridEnds, terminals, position, endSegment] using near w.1.1 w.1.2 0
  · simpa [endLoc, gridEnds, terminals, position, endSegment, mul_assoc] using near w.1.1 w.1.2 (m * X.along w.1.2)

/-- The length of a grid is that of its scaled cells, and of the connections to the terminals. -/
theorem draw_grid : ∃ Δ : ℝ, ∀ (z m : ℕ) (S : Finset Plane) (h : ℕ), 0 < z → ∃ S' h', ∀ {N} (G) (L : _ → ℝ),
    (∀ c, X.IsCell S h N (L c) (G c)) → IsShort S' (endLoc (X.gridEnds z m N)) (h' * N)
      (z * m * N * Δ + ∑ c, (z : ℝ)⁻¹ * L c) ((X.grid (z * m) N).fill G) := by
  obtain ⟨Δ, near⟩ := X.near_terminals
  refine ⟨2 * Fintype.card X.Bit * Δ, fun z m S h z0 => ?_⟩
  obtain ⟨S', segments, copies, within⟩ : ∃ S',
      (∀ p : Fin (z * m) × _ × Fin (z * m + 1), X.position z p.1 p.2.1 p.2.2 ∈ S') ∧
      (∀ c, ∀ p ∈ S, X.inCell z (k := z * m) c p ∈ S') ∧ Within (X.lines m) S' := by
    classical
    obtain ⟨S', sub, within⟩ := exists_within ((univ.image fun p : Fin (z * m) × _ × Fin (z * m + 1) =>
      X.position z p.1 p.2.1 p.2.2) ∪ univ.biUnion fun c => S.image (X.inCell z (k := z * m) c)) (X.lines m)
    simp only [union_subset_iff, biUnion_subset, image_subset_iff, mem_univ, forall_const] at sub
    exact ⟨S', sub.1, sub.2, within⟩
  refine ⟨S', (z * m) ^ 2 * ((#S + 1) * h) + z * m * Fintype.card X.Bit * (z * m + 3), fun {N} G L cells => ?_⟩
  let loc (s : X.Wire (z * m) N × Fin (z * m + 1)) : Plane := X.position z s.1.1.1 s.1.1.2 s.2
  have mem (s : X.Wire (z * m) N × Fin (z * m + 1)) : loc s ∈ S' := segments (s.1.1.1, s.1.1.2, s.2)
  have cell (c : Fin (z * m) × Fin (z * m)) : IsShort S' loc ((#S + 1) * (h * N)) ((z : ℝ)⁻¹ * L c)
      fun u => G c ((X.grid _ N).row c u) ((X.grid _ N).column c u) := by
    have placed := (cells c).scale (X.inCell z c) (copies c) (c := (z : ℝ)⁻¹) (by positivity) fun u v => by
      simp only [inCell, dist_eq_norm, ← sub_div, add_sub_add_right_eq_sub, norm_div, Complex.norm_natCast,
        inv_mul_eq_div]
    refine placed.rename (fun p => X.segment p.2.isRight c (p.1, p.2.elim id id)) ?_
    rintro ⟨n, (i | i) | (i | i)⟩ <;> simp [loc, position, inCell, segment, legs, start, along, across] <;> ring
  have outer := IsShort.wires (P := S') (loc := Sum.elim (endLoc (X.gridEnds z m N)) loc) .inl
    (fun e => .inr (X.endSegment e)) (X.loadOf_gridEnds (N := N) z0 ▸ within.nsmul _).endLoc_mem (fun _ => mem _)
    (near z0)
  refine (outer.contract (.prod cell) mem).mono (le_of_eq ?_) (le_of_eq ?_) <;>
    simp only [Fintype.card_sum (α := X.Wire _ _), Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] <;>
    ring

/-- At precision `K`, any number `M` of grids is near the span of polynomially many products of networks, which on
average are shorter than the straight wires. The networks have inner nodes `S`. -/
def HasShortGrids (m K : ℕ) : Prop :=
  ∃ z > 0, ∃ (S : Finset Plane) (h : ℕ), ∀ M, ∃ few, PolyBounded few ∧ ∀ N > 0,
    Near (2 ^ (K * (M * z * N)))⁻¹ (wireTensor (X.Wire (z * m) N × Fin M)) (few N) fun F =>
      ∃ (L : Fin M → ℝ) (T : Fin M → _), (∀ i, IsShort S (endLoc fun w => X.gridEnds z m N w.1) (h * N) (L i) (T i)) ∧
        ∑ i, L i ≤ M * z * N * (len dist (X.lines m) - 2) ∧ F = fun x => ∏ i, T i x

/-- **Short cells make short grids,** with the same terminals for every precision. -/
theorem HasShortCells.hasShortGrids {X : Crossing} (h : X.HasShortCells) : ∃ m, ∀ K, X.HasShortGrids m K := by
  obtain ⟨S, h, gain, few, gain0, poly, splits⟩ := h
  obtain ⟨Δ, draw⟩ := X.draw_grid
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (Δ + 2))
  obtain ⟨m1, hm⟩ := max_le_iff.1 hm
  refine ⟨m, fun K => ?_⟩
  obtain ⟨z, fine⟩ := exists_gt (3 * (Fintype.card X.Bit + K))
  have z0 : 0 < z := by omega
  have zm := Nat.le_mul_of_pos_right z (Nat.one_le_cast.1 m1)
  obtain ⟨S', h', draw⟩ := draw z m S h z0
  refine ⟨z, z0, S', h', fun M => ⟨fun N => few N ^ (M * (z * m * (z * m))), by fun_prop, fun N N0 => ?_⟩⟩
  refine (X.splits_grids M (fine.le.trans zm) (splits N N0)).mono (inv_two_pow_le (by gcongr)) le_rfl ?_
  rintro _ ⟨slack, G, cells, total, rfl⟩
  refine ⟨_, _, fun i => (draw _ _ fun c => cells (i, c)).rename (Sum.map (·, i) (·, i)) (by rintro (_ | _) <;> rfl),
    ?_, rfl⟩
  have connections := mul_le_mul_of_nonneg_left (show m * Δ + 2 ≤ m ^ 2 by nlinarith only [m1, hm])
    (by positivity : (0 : ℝ) ≤ M * z * N)
  have scaled : (z : ℝ)⁻¹ * (z * m * (z * m)) = z * m ^ 2 := by field_simp
  rw [Fintype.sum_prod_type] at total
  simp only [X.len_lines, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  linarith only [connections, congrArg (M * N * (X.length - 1) * ·) scaled,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.2 z.cast_nonneg) gain0) total]

end ThresholdCircuits.Crossing
