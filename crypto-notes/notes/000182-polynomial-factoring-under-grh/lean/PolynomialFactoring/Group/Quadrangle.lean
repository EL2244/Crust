import PolynomialFactoring.Mixing.Quadruple
import PolynomialFactoring.Group.CanonicalBase
import PolynomialFactoring.Group.Curves

/-!
# A partial Latin square (Lemmas 12.2 and 12.3)

Think of a correlated quadruple as a solution of `a + x + y + z = 0` in vectors of bits. Canonical bases provide the two
sums `c = a + z = x + y` and `d = a + y = x + z`. With `a` fixed, the class of `(x, y, z)` is a partial Latin square,
and the two sums give it the property that sets group tables apart.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω C D : Type} [Fintype Ω] [Coding Ω C] [Coding Ω D] {M : Coloring Ω} {a x y z x' z' : Ω}

/-- The two halves of a correlated quadruple have a common sum. -/
theorem HasThirdPair.exists_sum (deep : 2 * rounds Ω ≤ M.depth) (third : M.HasThirdPair (a, z) (x, y))
    (three : M.rank (a, x, y, z) = 3) (ha : M.Determines (x, y, z) a) (hx : M.Determines (a, y, z) x)
    (hy : M.Determines (a, x, z) y) (hz : M.Determines (a, x, y) z) :
    ∃ (C : Type) (_ : Coding Ω C) (_ : M.Short 900 C) (c : C), M.Collinear a z c ∧ M.Collinear x y c := by
  have dims : M.rank a = 1 ∧ M.rank x = 1 ∧ M.rank y = 1 ∧ M.rank z = 1 ∧ M.rank (a, z) = 2 ∧ M.rank (x, y) = 2 := by
    ranks [M.rank_point_le_one a, M.rank_point_le_one x, M.rank_point_le_one y, M.rank_point_le_one z]
  obtain ⟨v, line, plane, first, both⟩ := third
  obtain ⟨C, coding, short, c, point⟩ := meet_of_third_line deep (a, z) (x, y) v (by omega) plane
    (by ranks only [dims, three]) first both
  clear line plane first both
  exact ⟨C, coding, short, c, ⟨by ranks, by determined, by ranks, by ranks⟩,
    ⟨by ranks, by determined, by ranks, by ranks⟩⟩

variable (M C D) in
/-- The left half of Figure 3: four points in a plane, where the line `az` meets `xy` in an object `c`, and the line
`ay` meets `xz` in an object `d`. -/
def Quadrilateral (a x y z : Ω) : Prop := M.rank (a, x, y, z) = 3 ∧
  (∃ c : C, M.Collinear a z c ∧ M.Collinear x y c) ∧ ∃ d : D, M.Collinear a y d ∧ M.Collinear x z d

/-- **Lemma 12.2.** If some point is not definable, then there is a quadrilateral. -/
theorem exists_quadrilateral (deep : 2 * rounds Ω ≤ M.depth) {o : Ω} (generic : M.rank o = 1) :
    ∃ (C D : Type) (_ : Coding Ω C) (_ : Coding Ω D) (_ : M.Short 900 C) (_ : M.Short 900 D) (a x y z : Ω),
      M.Quadrilateral C D a x y z := by
  obtain ⟨a, x, y, z, three, ⟨ha, hx, hy, hz⟩, first, second⟩ := exists_quadruple deep generic
  obtain ⟨C, _, shortC, sum⟩ := first.exists_sum deep three ha hx hy hz
  obtain ⟨D, _, shortD, other⟩ := second.exists_sum deep (by ranks only [three]) (by determined) (by determined) hz hy
  exact ⟨C, D, _, _, shortC, shortD, a, x, y, z, three, sum, other⟩

variable [M.Short 900 C] [M.Short 900 D]

/-- For two independent quadrilaterals that share `a`, `y` and `d`, the lines `xx'`, `zz'` and `cc'` are coplanar in
pairs, so they meet. -/
theorem meet_of_quadrangle (deep : 2 * rounds Ω ≤ M.depth) {c c' : C} {d : D} (four : M.rank (a, y, x, x') = 4)
    (azc : M.Collinear a z c) (xyc : M.Collinear x y c) (xzd : M.Collinear x z d)
    (azc' : M.Collinear a z' c') (xyc' : M.Collinear x' y c') (xzd' : M.Collinear x' z' d)
    (ayd : M.Collinear a y d) : M.Meet (x, x') (z, z') := by
  have : M.Determines (a, z, z') (c, c') ∧ M.Determines (a, c, c') (z, z') ∧ M.Determines (z, c) a := by
    and_intros <;> determined [azc.det, azc'.det]
  have : M.Determines (y, x, x') (c, c') ∧ M.Determines (y, c, c') (x, x') ∧ M.Determines (x, c) y := by
    and_intros <;> determined [xyc.det, xyc'.det]
  have : M.Determines (d, x, x') (z, z') ∧ M.Determines (d, z, z') (x, x') ∧ M.Determines (x, z) d := by
    and_intros <;> determined [xzd.det, xzd'.det]
  have base := ayd.facts
  have xx : M.rank (x, x') = 2 := by ranks only [four, base, xyc.dims.1, xyc'.dims.1]
  have zz : M.rank (z, z') = 2 := by ranks only [four, base, azc.dims.2.1, azc'.dims.2.1]
  have cc : M.rank (c, c') = 2 := by ranks only [four, base, azc.dims.2.2.1, azc'.dims.2.2.1]
  have through_a : M.rank ((z, z'), c, c') = 3 := by ranks only [four, base, zz]
  have through_d : M.rk (x, x') (z, z') = 1 := by ranks only [four, base, zz]
  have through_y : M.rk (x, x') (c, c') = 1 := by ranks only [four, base, cc]
  exact meet_of_third_line deep _ _ (c, c') ⟨xx, zz, cc⟩ through_a through_d through_y (by ranks only [four, through_a])

namespace Quadrilateral

/-- Every quadruple in the class of a quadrilateral has its two sums. -/
theorem of_same {y' : Ω} (h : M.Quadrilateral C D a x y z) (same : M.Same ((x, y, z), a) ((x', y', z'), a)) :
    M.Quadrilateral C D a x' y' z' := by
  have formula : M.Invariant a fun p : Ω × Ω × Ω => M.Quadrilateral C D a p.1 p.2.1 p.2.2 := by
    unfold Quadrilateral
    invariant
  exact (formula same).mp h

/-- **Lemma 12.3.** Two quadrilaterals of one class that share `a` and `y` are independent, and `xx'` meets `zz'`. -/
theorem meet (deep : 2 * rounds Ω ≤ M.depth) (h : M.Quadrilateral C D a x y z)
    (same : M.Same ((x, y, z), a) ((x', y, z'), a)) (ne : x ≠ x') :
    M.rank (a, y, x, x') = 4 ∧ M.Meet (x, x') (z, z') := by
  obtain ⟨-, ⟨c', azc', xyc'⟩, -⟩ := h.of_same same
  obtain ⟨three, ⟨c, azc, xyc⟩, d, ayd, xzd⟩ := h
  have free : M.rk x (a, y) = 1 := by ranks [ayd.facts, xzd.facts]
  have four : M.rank (a, y, x, x') = 4 := by
    ranks [ayd.facts, Same.rk_eq_one (show M.Same (x, a, y) (x', a, y) by rearrange same) free ne]
  -- The two share `d` too, since `a` and `y` determine it.
  have formula : M.Invariant (a, y) fun p : Ω × Ω => M.Collinear p.1 p.2 d := by invariant [ayd.det]
  have xzd' : M.Collinear x' z' d := (formula (a := (x, z)) (a' := (x', z')) (by rearrange same)).mp xzd
  exact ⟨four, meet_of_quadrangle deep four azc xyc xzd azc' xyc' xzd' ayd⟩

/-- Once `a` is fixed, the other three points of a quadrilateral are collinear. -/
theorem collinear_fix (h : M.Quadrilateral C D a x y z) {W : Fin 1 → Ω} (code : M.Determines W a ∧ M.Determines a W)
    (deep : 0 < M.depth) : (M.fix W deep).Collinear x y z := by
  obtain ⟨three, ⟨c, ⟨_, _⟩, _, _⟩, d, ⟨_, _⟩, _, _⟩ := h
  refine ⟨?_, determines_fix.2 (by determined), determines_fix.2 (by determined), determines_fix.2 (by determined)⟩
  simp only [rank_fix]
  ranks

end Quadrilateral

/-- Two lines still meet when a point outside the first is fixed. -/
theorem Meet.fix {p q : Ω × Ω} (h : M.Meet p q) {W : Fin 1 → Ω} (independent : M.rk p W = M.rank p)
    (deep : 0 < M.depth) : (M.fix W deep).Meet p q := by
  obtain ⟨E, coding, _, e, one, left, right⟩ := h
  have finer := M.fix_refines W deep
  exact ⟨E, coding, inferInstance, e, by rw [rank_fix]; ranks, finer.determines left, finer.determines right⟩

/-- If some point is not definable, then there is a partial Latin square once one point is fixed. -/
theorem exists_latinSquare (deep : 2 * rounds Ω ≤ M.depth) {o : Ω} (generic : M.rank o = 1) :
    ∃ N : Coloring Ω, N.Refines M ∧ N.depth + 1 = M.depth ∧ Nonempty N.LatinSquare := by
  obtain ⟨C, D, _, _, _, _, a, x₀, y₀, z₀, h⟩ := exists_quadrilateral deep generic
  obtain ⟨W, code⟩ : ∃ W : Fin 1 → Ω, M.Determines W a ∧ M.Determines a W :=
    ⟨fun _ => a, M.determines_entry (fun _ : Fin 1 => a) 0, .tuple fun _ => .refl M a⟩
  have positive : 0 < M.depth := by have := ten_le_rounds (Ω := Ω); omega
  refine ⟨M.fix W positive, M.fix_refines W positive, M.depth_fix W positive, ⟨{
    Cell x y z := M.Same ((x₀, y₀, z₀), a) ((x, y, z), a)
    invariant_cell := invariant_fix.2 (by invariant)
    nonempty := ⟨x₀, y₀, z₀, .refl _⟩
    same cell cell' := same_fix.2 (code.2.same (cell.symm.trans cell'))
    collinear cell := (h.of_same cell).collinear_fix code positive
    meet := fun {x y z x' z'} cell cell' ne => ?_ }⟩⟩
  obtain ⟨four, meet⟩ := (h.of_same cell).meet deep (cell.symm.trans cell') ne
  refine meet.fix ?_ positive
  ranks only [four, M.rank_point_le_one a, M.rank_point_le_one y, M.rank_point_le_one x, M.rank_point_le_one x']

end PolynomialFactoring.Coloring
