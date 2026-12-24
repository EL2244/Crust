import EvaluationWithoutOT.Definitions.Tasks
import Shared.Complexity.PolyTime.Bridge

/-!
# Tiles are rectangles (Lemma 5.3)

The table of a function without an embedded OR splits into rectangular tiles. We also stack all finite tables of this
kind into one infinite table, so that the oracle has to evaluate only that one.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity (encode encode_injective)

variable {X Y Z : Type} {f : X → Y → Z}

/-- The entries with a given value form a rectangle. -/
def Rectangular (F : X → Y → Z) : Prop := ∀ x y x' y', F x y = F x' y' → F x y' = F x y

/-- The tile of an entry: its value, its rows and its columns. -/
def tileOf (f : X → Y → Z) (x : X) (y : Y) : Z × Set X × Set Y := (f x y, {x' | f x' y = f x y}, {y' | f x y' = f x y})

/-- Adjacent entries are in the same tile. -/
theorem NoEmbeddedOR.tileOf_eq (h : NoEmbeddedOR f) {x x' : X} {y y' : Y} (e : f x y = f x' y')
    (line : x = x' ∨ y = y') : tileOf f x y = tileOf f x' y' := by
  rcases line with rfl | rfl
  · exact Prod.ext e <| Prod.ext
      (Set.ext fun u => ⟨fun hu => (h x y u y' hu e.symm).trans e, fun hu => (h x y' u y hu e).trans e.symm⟩)
      (by simp only [tileOf, e])
  · exact Prod.ext e <| Prod.ext (by simp only [tileOf, e])
      (Set.ext fun v => ⟨fun hv => (h x y x' v e.symm hv).trans e, fun hv => (h x' y x v e hv).trans e.symm⟩)

/-- **Lemma 5.3.** -/
theorem NoEmbeddedOR.rectangular (h : NoEmbeddedOR f) : Rectangular (tileOf f) := fun x y x' y' e =>
  have : y' ∈ (tileOf f x y).2.2 := by rw [e]; exact rfl
  h.tileOf_eq this (.inl rfl)

/-! ## One table that contains them all -/

/-- A finite function without an embedded OR. -/
structure FiniteTable where
  (rows columns : ℕ)
  entry : Fin rows → Fin columns → ℕ
  noOR : NoEmbeddedOR entry
  deriving Countable

instance : Nonempty FiniteTable := ⟨⟨0, 0, fun _ _ => 0, fun _ _ _ _ _ _ => rfl⟩⟩

/-- A tile of one of the finite tables. -/
abbrev Tile := FiniteTable × ℕ × Set ℕ × Set ℕ

namespace FiniteTable
variable (T : FiniteTable)

/-- The table, made infinite by repeating its rows and columns. -/
def repeated (x y : ℕ) : ℕ :=
  if h : 0 < T.rows ∧ 0 < T.columns then T.entry ⟨x % _, Nat.mod_lt x h.1⟩ ⟨y % _, Nat.mod_lt y h.2⟩ else 0

theorem noOR_repeated : NoEmbeddedOR T.repeated := fun x y x' y' => by
  unfold repeated
  split_ifs
  exacts [T.noOR _ _ _ _, fun _ _ => rfl]

theorem repeated_eq (x : Fin T.rows) (y : Fin T.columns) : T.repeated x y = T.entry x y :=
  (dite_eq_left ⟨x.pos, y.pos⟩).trans (congrArg₂ T.entry (Fin.ext (Nat.mod_eq_of_lt x.2)) (Fin.ext (Nat.mod_eq_of_lt y.2)))

/-- A list of all the rows of all the tables. -/
def allRows : ℕ → FiniteTable × ℕ := (exists_surjective_nat _).choose

/-- The table that the oracle evaluates. -/
def universal (x y : ℕ) : Tile := ((allRows x).1, tileOf (allRows x).1.repeated (allRows x).2 y)

theorem rectangular_universal : Rectangular universal := fun x y x' y' h => by
  obtain ⟨table, tile⟩ := Prod.mk.inj h
  rw [← table] at tile
  exact congrArg (Prod.mk _) ((noOR_repeated _).rectangular _ _ _ _ tile)

/-- The row or column of the universal table that belongs to a party's input for `T`. -/
def line (p : Party) (input : BitString) : ℕ :=
  let i := Function.invFun (encode : ℕ → BitString) input
  bif p then i else Function.invFun allRows (T, i)

/-- The value of `T` that belongs to a tile. It is cut off, so that it is small even for the tiles of other tables. -/
def value (z : Tile) : ℕ := min z.2.1 (∑ e : Fin T.rows × Fin T.columns, T.entry e.1 e.2)

theorem value_bounded : ∃ c, ∀ z, T.value z ≤ c := ⟨_, fun _ => min_le_right _ _⟩

/-- The tile of the universal table in which the inputs `x` and `y` meet. -/
def tile (x : Fin T.rows) (y : Fin T.columns) : Tile := universal (T.line alice (encode x)) (T.line bob (encode y))

theorem tile_eq (x : Fin T.rows) (y : Fin T.columns) : T.tile x y = (T, tileOf T.repeated x y) := by
  have decode {n : ℕ} (i : Fin n) : Function.invFun (encode : ℕ → BitString) (encode i) = i :=
    Function.leftInverse_invFun encode_injective i.val
  have row : allRows (Function.invFun allRows (T, x)) = (T, x.val) :=
    Function.invFun_eq ((exists_surjective_nat (FiniteTable × ℕ)).choose_spec _)
  simp only [tile, universal, line, decode, alice, bob, Bool.cond_true, Bool.cond_false, row]

theorem value_tile (x : Fin T.rows) (y : Fin T.columns) : T.value (T.tile x y) = T.entry x y := by
  rw [tile_eq]
  exact (congrArg (min · _) (T.repeated_eq x y)).trans <| min_eq_left <|
    Finset.single_le_sum (f := fun e : Fin T.rows × Fin T.columns => T.entry e.1 e.2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (x, y))

theorem tile_adjacent {x x' : Fin T.rows} {y y' : Fin T.columns} (e : T.entry x y = T.entry x' y')
    (line : x = x' ∨ y = y') : T.tile x y = T.tile x' y' := by
  rw [tile_eq, tile_eq,
    T.noOR_repeated.tileOf_eq (by rw [repeated_eq, repeated_eq, e]) (line.imp (congrArg Fin.val) (congrArg Fin.val))]

end FiniteTable
end EvaluationWithoutOT
