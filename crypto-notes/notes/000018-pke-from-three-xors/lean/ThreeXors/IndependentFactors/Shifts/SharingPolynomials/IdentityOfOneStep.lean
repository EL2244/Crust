import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.PadsAsCommonFactors

/-! # The identity of one step

The algebra in the proof of Proposition 23.31. The rows B_r of the two schemes share their own factors in such a way
that, without their masks, the rows times their cofactors add up to 0 (`sum_bare`). So the row ∗ times the cofactor is
the sum of the new shares, of terms with the masks ζ of the pads, and of the masks of all rows times their cofactors
(`Twin.identity`).

Everything is defined in any algebra over the tables, so that it applies both to polynomials and to their values. The
new symbols have the values `u`, the cofactor is `b`, and the masks of the rows are `p`. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial

/-- An algebra over the tables has characteristic 2. -/
theorem add_self_of_algebra {X R : Type} [CommRing R] [Algebra (Table X) R] (x : R) : x + x = 0 := by
  have : algebraMap (Table X) R 1 + algebraMap (Table X) R 1 = 0 := by
    rw [← map_add, ZModModule.add_self, map_zero]
  rw [map_one] at this
  linear_combination x * this

namespace Twin
variable {X Name Col Mask : Type} [Fintype X] [DecidableEq X] {T : PadTree X} (a : Twin T Name Col Mask)

/-- Common factors from a key, for each of the two schemes. -/
abbrev Keyed : Type 1 := ∀ e, (a.G e).Keyed T (a.S e)

/-- The own factor that goes with a common factor in a row. The rows (+, y) and (−, y') share the own factor
R_{y,y'}. -/
def factor : Option (Bool × (Name ⊕ Col)) → Name ⊕ Col → Option (Name ⊕ Col) × (Name ⊕ Col)
  | none, y => (none, y)
  | some (true, y), z => (some z, y)
  | some (false, z), y => (some z, y)

variable {a} {f : a.Keyed} (k : ∀ e, (f e).K) {R R' : Type} [CommRing R] [Algebra (Table X) R] [CommRing R']
  [Algebra (Table X) R'] (u : DrawOwn Name Col T.Leaf → R) (b : R)

/-- The common factors of the scheme `e`. -/
def common (e : Bool) : Name ⊕ Col → R := (f e).common (k e) fun w l => u (.inr (e, w, l))

/-- The table g_r by which a row is multiplied: the cofactor for the row ∗, and otherwise a common factor. -/
def cofactor : Option (Bool × (Name ⊕ Col)) → R
  | none => b
  | some (e, y) => common k u e y

/-- The summand of the row (+, y) that contains the cofactor, R_y times `b`. The other rows have none. -/
def extra : Option (Bool × (Name ⊕ Col)) → R
  | some (true, y) => u (.inl (none, y)) * b
  | _ => 0

variable [Fintype Name] [Fintype Col]

/-- A row without its masks, the paper's C_r. -/
def bare (r : Option (Bool × (Name ⊕ Col))) : R :=
  ∑ z, u (.inl (factor r z)) * common k u (rowLaw r) z + extra u b r

variable [Fintype Mask] (p : DrawChild Name Col Mask → R)

/-- The row B_r, with its masks. -/
def row (r : Option (Bool × (Name ⊕ Col))) : R := ∑ m, p (r, m) + bare k u b r

/-- The first factor of a new share: a row times P_ξ. -/
def first (x : DrawProd Name Col T.Node) : R :=
  row k u b p (some (x.1, Rows.row x.2)) * algebraMap _ R ((f x.1).first (k x.1) x.2)

section Map
variable (φ : R →ₐ[Table X] R')

omit [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] in
theorem map_common (e y) : φ (common k u e y) = common k (fun o => φ (u o)) e y := Rows.Keyed.map_common ..

omit [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] in
theorem map_cofactor (r) : φ (cofactor k u b r) = cofactor k (fun o => φ (u o)) (φ b) r := by
  rcases r with _ | r
  exacts [rfl, map_common ..]

omit [Fintype X] in
theorem map_row (r) : φ (row k u b p r) = row k (fun o => φ (u o)) (φ b) (fun c => φ (p c)) r := by
  have : φ (extra u b r) = extra (fun o => φ (u o)) (φ b) r := by
    rcases r with _ | ⟨_ | _, y⟩ <;> simp [extra]
  simp only [row, bare, map_add, map_sum, map_mul, map_common, this]

omit [Fintype X] in
theorem map_first (x) : φ (first k u b p x) = first k (fun o => φ (u o)) (φ b) (fun c => φ (p c)) x := by
  simp only [first, map_mul, map_row, AlgHom.commutes]

end Map

omit [Fintype X] [Fintype Mask] in
/-- Without their masks, the rows times their cofactors add up to 0, because every summand occurs twice. -/
theorem sum_bare : ∑ r, bare k u b r * cofactor k u b r = 0 := by
  have twice : ∑ y, (∑ z, u (.inl (some z, y)) * common k u false z) * common k u true y =
      ∑ z, (∑ y, u (.inl (some z, y)) * common k u true y) * common k u false z := by
    simp only [Finset.sum_mul]
    exact Finset.sum_comm.trans (by simp only [mul_right_comm])
  have left : ∑ y, u (.inl (none, y)) * b * common k u true y = (∑ y, u (.inl (none, y)) * common k u true y) * b := by
    simp only [Finset.sum_mul, mul_right_comm _ b]
  simp only [Fintype.sum_option, Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_bool, bare, cofactor, extra, factor,
    rowLaw, Bool.not_true, Bool.not_false, add_mul, zero_mul, Finset.sum_const_zero, Finset.sum_add_distrib, twice,
    left]
  linear_combination add_self_of_algebra (X := X) ((∑ y, u (.inl (none, y)) * common k u true y) * b) +
    add_self_of_algebra (X := X) (∑ z, (∑ y, u (.inl (some z, y)) * common k u true y) * common k u false z)

omit [Fintype X] in
/-- The row ∗ times the cofactor equals the sum of the new shares, up to the products of rows with the masks ζ and the
products of the masks `p` with their cofactors. The former join the remainder, and the submasks share the latter. -/
theorem identity : row k u b p none * b + ∑ x, first k u b p x * algebraMap _ R ((f x.1).second (k x.1) x.2) =
    ∑ e, ∑ w, row k u b p (some (e, .inr w)) * ∑ l, u (.inr (e, w, l)) + ∑ c, p c * cofactor k u b c.1 := by
  -- in the sum of all rows times their cofactors, only the masks survive
  have rows : ∑ r, row k u b p r * cofactor k u b r = ∑ c, p c * cofactor k u b c.1 := by
    simp only [row, add_mul, Finset.sum_add_distrib, sum_bare, add_zero, Finset.sum_mul]
    exact (Fintype.sum_prod_type fun c => p c * cofactor k u b c.1).symm
  -- in the summands other than ∗, expand the pads of the common factors
  have law (e) := (f e).sum_mul_common (k e) (fun w l => u (.inr (e, w, l))) fun y => row k u b p (some (e, y))
  rw [← rows, Fintype.sum_option, Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_prod_type (α₁ := Bool)]
  simp only [cofactor, common, law, first, Finset.sum_add_distrib]
  linear_combination -add_self_of_algebra (X := X)
    (∑ e, ∑ w, row k u b p (some (e, .inr w)) * ∑ l, u (.inr (e, w, l)))

variable {Cl : Type} {κ : DrawRole → Cl} (good : a.Good)

omit [Fintype X] [Fintype Name] [Fintype Col] [Fintype Mask] in
/-- The own factors of a row are blind to the window of the row. -/
theorem rowWin_subset_factor (r z) : a.rowWin r ⊆ (a.own κ).win (.inl (factor r z)) := by
  rcases r with _ | ⟨_ | _, y⟩
  exacts [Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_left]

omit [Fintype X] [DecidableEq X] [Fintype Name] [Fintype Col] [Fintype Mask] in
include good in
/-- The common factors in a row are blind to the window of the row. -/
theorem Good.rowWin_subset_common (r z) : a.rowWin r ⊆ (a.G (rowLaw r)).common z := by
  rcases r with _ | ⟨_ | _, y⟩
  exacts [good.left_common z, good.own_common true y z, good.own_common false y z]

end Twin

end Pke.IndependentFactors
