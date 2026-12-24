import PolynomialFactoring.Group.Curves
import PolynomialFactoring.Group.GenericProduct

/-!
# The product of curves (Lemmas 12.4 and 12.5)

A curve `u` is a product of `s` and `t` if the three are the sides of a triangle of independent points. Mixing provides
the triangles, and then the tetrahedra that make the product associative.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

namespace LatinSquare.Curves

variable {Ω S : Type} [Fintype Ω] [Coding Ω S] {M : Coloring Ω} {Λ : M.LatinSquare} (Γ : Λ.Curves S)

/-- Three independent points, and curves through their three pairs that depend on each other. -/
def Triangle (s t u : S) (x₀ x₁ x₂ : Ω) : Prop :=
  (Γ.On s x₀ x₁ ∧ Γ.On t x₁ x₂ ∧ Γ.On u x₀ x₂) ∧ 3 ≤ M.rank (x₀, x₁, x₂) ∧ M.rank (s, t, u) ≤ 2

variable [M.Short 900 S] {s t u : S} {x x' x₀ x₁ x₂ : Ω}

@[invariant] theorem invariant_triangle : M.Invariant () fun p : (S × S × S) × Ω × Ω × Ω =>
    Γ.Triangle p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold Triangle
  invariant

/-- A curve lies in every set that is invariant over it and meets it. -/
theorem subset (P : Ω × Ω → Prop) (on : Γ.On s x x') (meets : P (x, x')) (hP : M.Invariant s P := by invariant) :
    ∀ y y', Γ.On s y y' → P (y, y') := fun _ _ on' => (hP (Γ.same on on')).mp meets

/-- Two interdefinable curves with a common pair are equal. -/
theorem eq_of_common_pair (hs : Γ.On s x x') (ht : Γ.On t x x') (st : M.Determines s t) (ts : M.Determines t s) :
    s = t :=
  Γ.eq_of_on fun y y' => ⟨Γ.subset (fun p => Γ.On t p.1 p.2) hs ht (by invariant) y y',
    Γ.subset (fun p => Γ.On s p.1 p.2) ht hs (by invariant) y y'⟩

/-- The transpose of a curve is a curve. -/
theorem exists_transpose (s : S) : ∃ t, ∀ x x', Γ.On t x' x ↔ Γ.On s x x' := by
  obtain ⟨x, x', hs⟩ := Γ.nonempty s
  obtain ⟨y, z, z', c, c', zs⟩ := Γ.witness hs
  have line := (Γ.collinear hs).facts
  have ne : x ≠ x' := by rintro rfl; ranks
  obtain ⟨t, ht, zt⟩ := Γ.exists_curve c' c ne.symm
  have line' := (Γ.collinear ht).facts
  -- Both curves lie on the distinct lines `xx'` and `zz'`.
  have one : M.rank (s, t) ≤ 1 := by
    ranks [(Λ.collinear c).facts, (Λ.collinear c').facts, Λ.rank_column c c' ne, (z, z')]
  have st : M.Determines s t := by ranks
  have ts : M.Determines t s := by ranks
  exact ⟨t, fun y y' => ⟨Γ.subset (fun p => Γ.On s p.2 p.1) ht hs (by invariant) y' y,
    Γ.subset (fun p => Γ.On t p.2 p.1) hs ht (by invariant) y y'⟩⟩

/-- **Lemma 12.4.** Two sides extend to a triangle: mixing finds one column that witnesses both. -/
theorem exists_triangle (deep : 2 * rounds Ω ≤ M.depth) (hs : Γ.On s x₀ x₁) (ht : Γ.On t x₁ x₂)
    (free : 3 ≤ M.rank (x₀, x₁, x₂)) : ∃ u, Γ.Triangle s t u x₀ x₁ x₂ := by
  obtain ⟨_, _⟩ := (Γ.collinear hs).facts, (Γ.collinear ht).facts
  have ne₀₁ : x₀ ≠ x₁ := by rintro rfl; ranks
  have ne₁₂ : x₁ ≠ x₂ := by rintro rfl; ranks
  have ne₀₂ : x₀ ≠ x₂ := by rintro rfl; ranks
  obtain ⟨y, ⟨z₀, z₁, c₀, c₁, zs⟩, ⟨z₁', z₂, c₁', c₂, zt⟩, generic⟩ : ∃ y,
      (∃ z z', Λ.Cell x₀ y z ∧ Λ.Cell x₁ y z' ∧ M.Determines (z, z') s) ∧
      (∃ z z', Λ.Cell x₁ y z ∧ Λ.Cell x₂ y z' ∧ M.Determines (z, z') t) ∧ M.rk y (x₁, x₀, x₂) = 1 := by
    obtain ⟨y, first⟩ := Γ.witness hs
    obtain ⟨y', second⟩ := Γ.witness ht
    obtain ⟨_, _, c₀, c₁, -⟩ := id first
    obtain ⟨_, _, c₁', c₂, -⟩ := id second
    exact M.mix deep _ _ x₁ x₀ x₂ y y' first second (by rearrange Λ.same c₁ c₁')
      ⟨by ranks only [(Λ.collinear c₁).facts], by ranks [Λ.rank_column c₀ c₁ ne₀₁, Λ.rank_column c₁' c₂ ne₁₂]⟩
  -- The third side is the curve of the outer two cells.
  obtain rfl := Λ.symbol_unique c₁ c₁'
  obtain ⟨u, hu, zu⟩ := Γ.exists_curve c₀ c₂ ne₀₂
  -- All three sides lie in the plane of the rows and in the plane of the symbols, and so on a line.
  have symbols : M.rank (z₀, z₁, z₂) ≤ 3 := by
    ranks only [M.rank_point_le_one z₀, M.rank_point_le_one z₁, M.rank_point_le_one z₂, (z₀, z₁)]
  exact ⟨u, ⟨hs, ht, hu⟩, free, by
    ranks [(Γ.collinear hu).det, (Λ.collinear c₀).det, (Λ.collinear c₁).det, (Λ.collinear c₂).det]⟩

variable {Γ}

theorem Triangle.collinear (h : Γ.Triangle s t u x₀ x₁ x₂) : M.Collinear s t u := by
  obtain ⟨⟨hs, ht, hu⟩, dims⟩ := h
  obtain ⟨_, _, _⟩ := (Γ.collinear hs).facts, (Γ.collinear ht).facts, (Γ.collinear hu).facts
  exact ⟨by ranks, by ranks, by ranks, by ranks⟩

/-- The middle vertex of a triangle is generic over its sides. -/
theorem Triangle.rank_eq (h : Γ.Triangle s t u x₀ x₁ x₂) : M.rank (x₁, s, t) = 3 := by
  obtain ⟨⟨hs, ht, -⟩, free, -⟩ := h
  ranks [(Γ.collinear hs).facts, (Γ.collinear ht).facts]

variable (Γ)

/-- (Lines) Independent curves are two sides of a triangle: mixing finds a common vertex. -/
theorem exists_product (deep : 2 * rounds Ω ≤ M.depth) (s t : S) (free : 2 ≤ M.rank (s, t)) :
    ∃ u x₀ x₁ x₂, Γ.Triangle s t u x₀ x₁ x₂ := by
  obtain ⟨x₁, ⟨x₀, hs⟩, ⟨x₂, ht⟩, generic⟩ :
      ∃ x₁, (∃ x₀, Γ.On s x₀ x₁) ∧ (∃ x₂, Γ.On t x₁ x₂) ∧ M.rk x₁ ((), s, t) = 1 := by
    obtain ⟨x₀, x, hs⟩ := Γ.nonempty s
    obtain ⟨x', x₂, ht⟩ := Γ.nonempty t
    obtain ⟨_, _, _, -, c, -⟩ := Γ.witness hs
    obtain ⟨_, _, _, c', -⟩ := Γ.witness ht
    exact M.mix deep _ _ () s t x x' ⟨x₀, hs⟩ ⟨x₂, ht⟩ (by rearrange Λ.same c c')
      (by ranks [(Γ.collinear hs).facts, (Γ.collinear ht).facts])
  obtain ⟨u, triangle⟩ := Γ.exists_triangle deep hs ht (by ranks [(Γ.collinear hs).det, (Γ.collinear ht).det])
  exact ⟨u, _, _, _, triangle⟩

/-- (Associativity) Mixing glues two triangles along their common side. The two curves through the remaining pair of
vertices are interdefinable, and so equal. -/
theorem exists_tetrahedron (deep : 2 * rounds Ω ≤ M.depth) {a b c ab bc : S}
    (first : ∃ x₀ x₁ x₂, Γ.Triangle a b ab x₀ x₁ x₂) (second : ∃ x₁ x₂ x₃, Γ.Triangle b c bc x₁ x₂ x₃)
    (free : 3 ≤ M.rank (a, b, c)) :
    ∃ v, (∃ x₀ x₂ x₃, Γ.Triangle ab c v x₀ x₂ x₃) ∧ ∃ x₀ x₁ x₃, Γ.Triangle a bc v x₀ x₁ x₃ := by
  obtain ⟨⟨x₁, x₂⟩, ⟨x₀, first⟩, ⟨x₃, second⟩, generic⟩ : ∃ p : Ω × Ω,
      (∃ x₀, Γ.Triangle a b ab x₀ p.1 p.2) ∧ (∃ x₃, Γ.Triangle b c bc p.1 p.2 x₃) ∧ M.rk p (b, a, c) = 1 := by
    obtain ⟨x₀, x₁, x₂, first⟩ := first
    obtain ⟨y₁, y₂, y₃, second⟩ := second
    have lines := And.intro first.collinear.facts second.collinear.facts
    exact M.mix deep _ _ b a c (x₁, x₂) (y₁, y₂) ⟨x₀, first⟩ ⟨y₃, second⟩ (Γ.same first.1.2.1 second.1.1)
      (by ranks [(Γ.collinear first.1.2.1).facts, (Γ.collinear second.1.1).det, first.rank_eq, second.rank_eq])
  obtain ⟨ha, hb, hab⟩ := first.1
  obtain ⟨-, hc, hbc⟩ := second.1
  -- The four vertices are independent, so the other two faces exist.
  obtain ⟨_, _, _⟩ := (Γ.collinear ha).det, (Γ.collinear hb).det, (Γ.collinear hc).det
  obtain ⟨v, third⟩ := Γ.exists_triangle deep hab hc (by ranks [M.rank_point_le_one x₁])
  obtain ⟨v', fourth⟩ := Γ.exists_triangle deep ha hbc (by ranks [M.rank_point_le_one x₂])
  -- Their last sides both lie where the line `x₀x₃` meets the plane `abc`.
  obtain ⟨_, _⟩ := (Γ.collinear third.1.2.2).facts, (Γ.collinear fourth.1.2.2).facts
  have : M.Determines (a, b, c) (v, v') := by
    determined [first.collinear.det, second.collinear.det, third.collinear.det, fourth.collinear.det]
  obtain rfl : v = v' := Γ.eq_of_common_pair third.1.2.2 fourth.1.2.2 (by ranks) (by ranks)
  exact ⟨v, ⟨_, _, _, third⟩, _, _, _, fourth⟩

/-- There is a curve, since a column has more than one cell. -/
theorem sort_nonempty (Γ : Λ.Curves S) : Nonempty S := by
  obtain ⟨x, y, z, c⟩ := Λ.nonempty
  obtain ⟨x', ⟨z', c'⟩, generic⟩ := M.exists_generic_with (fun x => ∃ z, Λ.Cell x y z) y x x ⟨z, c⟩
  obtain ⟨s, -⟩ := Γ.exists_curve c c' (by rintro rfl; ranks [(Λ.collinear c).facts])
  exact ⟨s⟩

/-- **Lemma 12.5.** Products of curves satisfy the three rules. -/
theorem nonempty_genericProduct (Γ : Λ.Curves S) (deep : 2 * rounds Ω ≤ M.depth) : Nonempty (M.GenericProduct S) := by
  choose inv on_inv using Γ.exists_transpose
  have inv_inv (s : S) : inv (inv s) = s := Γ.eq_of_on (by simp [on_inv])
  have map : M.InvariantMap () inv :=
    ⟨Invariant.congr (f := fun p : S × S => ∀ x x', Γ.On p.1 x' x ↔ Γ.On p.2 x x') (by invariant) fun p =>
      propext ⟨fun e _ _ => by rw [← e, on_inv], fun h => Γ.eq_of_on fun _ _ => by rw [on_inv, h]⟩⟩
  exact ⟨{
    Mul s t u := ∃ x₀ x₁ x₂, Γ.Triangle s t u x₀ x₁ x₂
    inv, inv_inv
    invariant_mul := by invariant
    invariantMap_inv := map
    nonempty := Γ.sort_nonempty
    rank_eq s := let ⟨_, _, on⟩ := Γ.nonempty s; (Γ.collinear on).dims.2.2.1
    exists_mul := Γ.exists_product deep
    collinear := fun ⟨_, _, _, h⟩ => h.collinear
    left := fun ⟨x₀, x₁, x₂, ⟨hs, ht, hu⟩, dims⟩ => ⟨x₁, x₀, x₂, ⟨(on_inv ..).2 hs, hu, ht⟩, by ranks⟩
    right := fun ⟨x₀, x₁, x₂, ⟨hs, ht, hu⟩, dims⟩ => ⟨x₀, x₂, x₁, ⟨hu, (on_inv ..).2 ht, hs⟩, by ranks⟩
    assoc := Γ.exists_tetrahedron deep }⟩

end LatinSquare.Curves

end PolynomialFactoring.Coloring
