import PolynomialFactoring.Group.Tools
import PolynomialFactoring.Group.Lines

/-!
# The curves of a partial Latin square (Section 12.2)

In the table `xy = z` of a group, two cells `(x, y, z)` and `(x', y, z')` of one column satisfy `x'x⁻¹ = z'z⁻¹`. In our
square an object `h` plays the part of this common value. The *curve* of the two cells is the set of pairs that have the
type of `(x, x')` over `h`. In a group it is part of the graph of a translation.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω S C : Type} [Fintype Ω] [Coding Ω S] [Coding Ω C] {M : Coloring Ω} {x x' y z z' : Ω}

variable (M) in
/-- A class of triples of points that is a partial Latin square, and that resembles the table of a group. -/
structure LatinSquare where
  /-- The symbol `z` stands in row `x` and column `y`. -/
  Cell : (x y z : Ω) → Prop
  invariant_cell : M.Invariant () fun p : Ω × Ω × Ω => Cell p.1 p.2.1 p.2.2
  nonempty : ∃ x y z, Cell x y z
  /-- The cells form one class. -/
  same : ∀ {x y z x' y' z'}, Cell x y z → Cell x' y' z' → M.Same (x, y, z) (x', y', z')
  /-- Any two of row, column and symbol are independent and determine the third. -/
  collinear : ∀ {x y z}, Cell x y z → M.Collinear x y z
  /-- For two cells of one column, the rows and the symbols determine a common object, as in Lemma 12.3. -/
  meet : ∀ {x y z x' z'}, Cell x y z → Cell x' y z' → x ≠ x' → M.Meet (x, x') (z, z')

namespace LatinSquare

variable (Λ : M.LatinSquare)

/-- Two cells of one column are independent over it. -/
theorem rank_column (h : Λ.Cell x y z) (h' : Λ.Cell x' y z') (ne : x ≠ x') : M.rank (x, x', y) = 3 := by
  have line := (Λ.collinear h).facts
  have := Same.rk_eq_one (show M.Same (x, y) (x', y) by rearrange Λ.same h h') (by ranks) ne
  ranks

/-- Their rows span a line, their symbols span a line, and neither row lies on the second line. -/
theorem rank_lines (h : Λ.Cell x y z) (h' : Λ.Cell x' y z') (ne : x ≠ x') :
    M.rank (x, x') = 2 ∧ M.rank (z, z') = 2 ∧ 3 ≤ M.rank (x, z, z') ∧ 3 ≤ M.rank (x', z, z') := by
  ranks [(Λ.collinear h).facts, (Λ.collinear h').facts, Λ.rank_column h h' ne]

theorem symbol_unique (h : Λ.Cell x y z) (h' : Λ.Cell x y z') : z = z' :=
  (Λ.collinear h).det.1.eq (by rearrange Λ.same h h')

variable (S) in
/-- The sort `S` is the set of all curves. -/
structure Curves where
  /-- The pair of points lies on the curve. -/
  On : S → Ω → Ω → Prop
  invariant_on : M.Invariant () fun p : S × Ω × Ω => On p.1 p.2.1 p.2.2
  /-- A curve is its set of pairs. -/
  eq_of_on : ∀ {s t}, (∀ x x', On s x x' ↔ On t x x') → s = t
  nonempty : ∀ s, ∃ x x', On s x x'
  /-- A curve is one type over itself. -/
  same : ∀ {s x x' u u'}, On s x x' → On s u u' → M.Same ((x, x'), s) ((u, u'), s)
  collinear : ∀ {s x x'}, On s x x' → M.Collinear x x' s
  /-- A pair on a curve extends to two cells of one column, whose symbols determine the curve as well. -/
  witness : ∀ {s x x'}, On s x x' → ∃ y z z', Λ.Cell x y z ∧ Λ.Cell x' y z' ∧ M.Determines (z, z') s
  /-- Any two cells of one column have a curve. -/
  exists_curve : ∀ {x y z x' z'}, Λ.Cell x y z → Λ.Cell x' y z' → x ≠ x' → ∃ s, On s x x' ∧ M.Determines (z, z') s

attribute [invariant] invariant_cell Curves.invariant_on

end LatinSquare

/-! ## Making the sort of curves -/

variable (M) in
/-- `r` has the type of `p` over the point where the lines `p` and `q` meet. -/
def OnCurve (p q r : Ω × Ω) : Prop := ∃ (C : Type) (_ : Coding Ω C) (_ : M.Short 900 C) (h : C),
  (M.rank h = 1 ∧ M.Determines p h ∧ M.Determines q h) ∧ M.Same (p, h) (r, h)

theorem invariant_onCurve : M.Invariant () fun w : ((Ω × Ω) × Ω × Ω) × Ω × Ω => M.OnCurve w.1.1 w.1.2 w.2 := by
  refine .of_imp fun w w' same ⟨C, coding, short, h, holds⟩ => ?_
  obtain ⟨h', same⟩ := Same.extend (show M.Same w w' by rearrange same) h
  have formula : M.Invariant () fun v : (((Ω × Ω) × Ω × Ω) × Ω × Ω) × C =>
      (M.rank v.2 = 1 ∧ M.Determines v.1.1.1 v.2 ∧ M.Determines v.1.1.2 v.2) ∧ M.Same (v.1.1.1, v.2) (v.1.2, v.2) := by
    invariant
  exact ⟨C, coding, short, h', (formula.eq_of_same same).mp holds⟩

/-- Two distinct lines meet in at most one point, so it does not matter which object stands for that point. -/
theorem onCurve_iff [short : M.Short 900 C] {p q : Ω × Ω} {h : C}
    (lines : M.rank p = 2 ∧ M.rank q = 2 ∧ 3 ≤ M.rank (p, q))
    (point : M.rank h = 1 ∧ M.Determines p h ∧ M.Determines q h) (r : Ω × Ω) :
    M.OnCurve p q r ↔ M.Same (p, h) (r, h) :=
  ⟨fun ⟨_, _, _, h', point', same⟩ => Determines.same (show M.Determines h' h by ranks) same,
    fun same => ⟨C, _, short, h, point, same⟩⟩

section Sets

variable [M.Short 900 S] {Has : S → Ω × Ω → Prop} {s : S} (injective : Has.Injective)
  (family : M.Invariant () fun p : S × Ω × Ω => Has p.1 p.2)

include injective family

/-- The type of a line `p` over one of its points `h`, as an object of a sort of sets, is interdefinable with `h`. -/
theorem type_interdefinable [M.Short 900 C] {p : Ω × Ω} {h : C} (type : ∀ r, Has s r ↔ M.Same (p, h) (r, h))
    (line : M.rank p = 2) (point : M.rank h = 1) (on : M.Determines p h) : M.Determines h s ∧ M.Determines s h := by
  have forward : M.Determines h s := M.determines_the_only (fun s => ∀ r, Has s r ↔ M.Same (p, h) (r, h)) h s type
    fun t k => injective (funext fun r => propext ((type r).trans (k r).symm))
  have thin : M.rk p s ≤ 1 := by
    obtain ⟨r, has, generic⟩ := M.exists_generic_with (Has s ·) s h p ((type p).2 (.refl _))
    ranks [((type r).1 has).rk_eq]
  exact ⟨forward, by ranks⟩

/-- So the curve of two cells can take the place of their meeting point. -/
theorem LatinSquare.curve_of_cells (Λ : M.LatinSquare) (c : Λ.Cell x y z) (c' : Λ.Cell x' y z') (ne : x ≠ x')
    (curve : Has s = M.OnCurve (x, x') (z, z')) :
    M.Collinear x x' s ∧ M.Determines (z, z') s ∧ ∀ r, Has s r ↔ M.Same ((x, x'), s) (r, s) := by
  obtain ⟨C, _, _, h, point⟩ := Λ.meet c c' ne
  have lines := Λ.rank_lines c c' ne
  have rows : M.rank x = 1 ∧ M.rank x' = 1 := ⟨(Λ.collinear c).dims.1, (Λ.collinear c').dims.1⟩
  have type : ∀ r, Has s r ↔ M.Same ((x, x'), h) (r, h) := curve ▸ onCurve_iff (by ranks only [lines]) point
  obtain ⟨forward, back⟩ := type_interdefinable injective family type lines.1 point.1 point.2.1
  exact ⟨⟨by ranks, by determined, by ranks, by ranks⟩, by determined,
    fun r => (type r).trans ⟨forward.same, back.same⟩⟩

end Sets

/-- The curves of a partial Latin square form a sort. -/
theorem LatinSquare.exists_curves (Λ : M.LatinSquare) :
    ∃ (S : Type) (_ : Coding Ω S) (_ : M.Short 900 S), Nonempty (Λ.Curves S) := by
  obtain ⟨S, coding, short, Has, injective, family, onto, all⟩ := M.exists_sets 900 (by omega)
    (fun w : (Ω × Ω) × Ω × Ω => w.1.1 ≠ w.1.2 ∧ ∃ y, Λ.Cell w.1.1 y w.2.1 ∧ Λ.Cell w.1.2 y w.2.2)
    (fun w r => M.OnCurve w.1 w.2 r) (by invariant) invariant_onCurve
  -- A curve is one type, so what holds of the pair that it came from holds of all its pairs.
  have each (s : S) : ∃ p : Ω × Ω, (∀ r, Has s r ↔ M.Same (p, s) (r, s)) ∧ ∀ r, Has s r →
      M.Collinear r.1 r.2 s ∧ ∃ y z z', Λ.Cell r.1 y z ∧ Λ.Cell r.2 y z' ∧ M.Determines (z, z') s := by
    obtain ⟨⟨⟨x, x'⟩, z, z'⟩, ⟨ne, y, c, c'⟩, curve⟩ := onto s
    obtain ⟨line, symbols, type⟩ := Λ.curve_of_cells injective family c c' ne curve
    have formula : M.Invariant s fun r : Ω × Ω =>
        M.Collinear r.1 r.2 s ∧ ∃ y z z', Λ.Cell r.1 y z ∧ Λ.Cell r.2 y z' ∧ M.Determines (z, z') s := by invariant
    exact ⟨_, type, fun r has => (formula ((type r).1 has)).mp ⟨line, y, z, z', c, c', symbols⟩⟩
  choose pair type holds using each
  exact ⟨S, coding, short, ⟨{
    On s x x' := Has s (x, x')
    invariant_on := family
    eq_of_on h := injective (funext fun r => propext (h r.1 r.2))
    nonempty s := ⟨(pair s).1, (pair s).2, (type s _).2 (.refl _)⟩
    same h k := ((type _ _).1 h).symm.trans ((type _ _).1 k)
    collinear h := (holds _ _ h).1
    witness h := (holds _ _ h).2
    exists_curve {x y z x' z'} c c' ne :=
      let ⟨s, curve⟩ := all ((x, x'), z, z') ⟨ne, y, c, c'⟩
      let ⟨_, symbols, type⟩ := Λ.curve_of_cells injective family c c' ne curve
      ⟨s, (type _).2 (.refl _), symbols⟩ }⟩⟩

end PolynomialFactoring.Coloring
