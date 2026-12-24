import DualDistance.Explicit.Family
import Shared.Complexity.PolyTime.Search.Graphs
import Shared.Cryptography.Efficient

/-!
# The group can be listed in polynomial time

An element of `G` is written as the table of its `m + 1` coefficients, each a `3 × 3` matrix over the fixed field. Since
`m = O(log n)`, there are only polynomially many such tables. The members of `G` are those that can be reached from the
identity by moves, and a graph search finds them.

Here `PTime enc f` says that `f n` is computed from `n` in polynomial time, and `PTime (ext enc X) f` says the same of a
function of `n` and an element of `X n`. `Listed enc X` says that all the elements of `X n` can be listed in that time.
-/

noncomputable section
namespace DualDistance.Explicit
open Complexity Finset Polynomial
variable {F : Type} {r m : ℕ} [Field F]

/-! ## Tables of coefficients -/

/-- Multiplication by `z` moves each coefficient up by one place. -/
def shift {V : Type} [Zero V] (x : Fin (m + 1) → V) (i : Fin (m + 1)) : V :=
  if i.val = 0 then 0 else x ⟨i - 1, by omega⟩

theorem Truncated.coeffs_mul_linear (a : Truncated F m) (b c : F) (i : Fin (m + 1)) :
    coeffs (a * (algebraMap F _ b + z F m * algebraMap F _ c)) i = coeffs a i * b + shift (coeffs a) i * c := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
  refine (coeffs_mk (f * (C b + X * C c)) i).trans ?_
  induction i using Fin.cases <;> simp [shift, coeffs_mk, mul_add, ← mul_assoc]

variable (F m) in
/-- The coefficients of `1, z, …, z ^ m` in a matrix. -/
abbrev Table : Type := Fin (m + 1) → Matrix (Fin 3) (Fin 3) F

/-- The coefficients of the product with `A + z B`. -/
def Table.mulLinear (x : Table F m) (A B : Matrix (Fin 3) (Fin 3) F) : Table F m :=
  fun i => x i * A + shift x i * B

/-- The coefficients of the product with `σ_d(p)`, by equation (5.1). -/
def Table.move (x : Table F m) (d : Fin 3) (p : Curve F r) : Table F m :=
  x.mulLinear (1 + upper (p.t • direction d)) (Matrix.vecMulVec (column d) (row d p))

variable [Fintype F] [SquareField F r]

/-- The table of an element of `G`. -/
def table (g : group F r m) : Table F m := fun i => .of fun a b => Truncated.coeffs (matrix g a b) i

theorem table_injective : Function.Injective (table (F := F) (r := r) (m := m)) := fun _ _ h =>
  matrix_injective (Matrix.ext fun a b => Truncated.coeffs.injective (funext fun i => congrFun₂ (congrFun h i) a b))

theorem table_one : table (1 : group F r m) = fun i => if i.val = 0 then 1 else 0 := by
  have entry (a b : Fin 3) :
      matrix (1 : group F r m) a b = AdjoinRoot.mk _ (C ((1 : Matrix (Fin 3) (Fin 3) F) a b)) := by
    rw [map_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  ext i a b
  rw [table, Matrix.of_apply, entry, Truncated.coeffs_mk, coeff_C]
  split_ifs <;> rfl

theorem table_mul_move (g : group F r m) (d : Fin 3) (p : Curve F r) :
    table (g * move F r m d p) = (table g).move d p := by
  ext i a b
  rw [table, map_mul, matrix_move, σ_eq, Table.move]
  generalize 1 + upper (p.t • direction d : Fin 2 → F) = A
  by_cases h : i.val = 0 <;>
    simp only [Table.mulLinear, table, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul, constant_apply, Fin.sum_univ_three, map_add, Pi.add_apply,
      Truncated.coeffs_mul_linear, shift, h, ite_true, ite_false] <;> ring

/-- The tables of `G` are those that can be reached from the identity by moves. -/
theorem reachable_iff (x : Table F m) :
    Relation.ReflTransGen (fun x y => ∃ d, ∃ p : Curve F r, x.move d p = y) (table (1 : group F r m)) x ↔
      ∃ g : group F r m, table g = x := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨1, rfl⟩
    | tail _ step ih =>
      obtain ⟨g, rfl⟩ := ih
      obtain ⟨d, p, rfl⟩ := step
      exact ⟨_, table_mul_move g d p⟩
  · rintro ⟨g, rfl⟩
    rw [← one_mul g]
    generalize (1 : group F r m) = start
    induction g using group_induction generalizing start with
    | move d p => exact .single ⟨d, p, (table_mul_move ..).symm⟩
    | mul g h hg hh => exact mul_assoc start g h ▸ (hg start).trans (hh _)

/-! ## The algorithm -/

variable [Coded F]

/-- A point of the curve is written as its two coordinates. -/
instance : Coded (Curve F r) :=
  .comap (fun p => (p.t, p.w)) fun _ _ h => Curve.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- An element of `G` is written as its table. -/
instance : Coded (group F r m) := .comap table table_injective

omit [SquareField F r] in
theorem Table.ptime_move {α : Type} {e : α → Complexity.Tree} {m : α → ℕ} {x : ∀ a, Table F (m a)} {d : α → Fin 3}
    {p : α → Curve F r} (hm : PTime e m) (hx : PTime e x) (hd : PTime e d) (hp : PTime e p) :
    PTime e fun a => (x a).move (d a) (p a) := by
  have lookup (f : Fin 3 × Curve F r → Matrix (Fin 3) (Fin 3) F) : PTime e fun a => f (d a, p a) :=
    (PTime.of_finite f).subst (f := fun _ => f) (by polytime)
  have linear {A B : α → Matrix (Fin 3) (Fin 3) F} (hA : PTime e A) (hB : PTime e B) :
      PTime e fun a => (x a).mulLinear (A a) (B a) := by polytime
  exact linear (lookup fun q => 1 + upper (q.2.t • direction q.1))
    (lookup fun q => Matrix.vecMulVec (column q.1) (row q.1 q.2))

variable (F r)

/-- A move takes polynomial time. -/
theorem ptime_move : PTime (ext enc fun n => group F r (depth n) × Fin 3 × Curve F r) fun a =>
    a.2.1 * move F r _ a.2.2.1 a.2.2.2 := by
  have element : PTime (ext enc fun n => group F r (depth n) × Fin 3 × Curve F r) fun a => a.2.1 := by polytime
  exact (Table.ptime_move (by polytime) element (by polytime) (by polytime)).congr fun a =>
    table_mul_move a.2.1 a.2.2.1 a.2.2.2

/-- The group can be listed in polynomial time. -/
theorem listed_group : Listed enc fun n => group F r (depth n) := by
  classical
  have few : Shared.PolyBounded fun n => 2 ^ (depth n + 1) := .mono (by fun_prop) (pow_depth_le 2)
  have tables : Listed enc fun n => Table F (depth n) := .words (by polytime) (Cryptography.pbound_of_polyBounded few)
  refine .of_range (φ := fun _ => table) (fun _ _ => rfl)
    (l := fun n => (allOf (Table F (depth n))).filter fun x => ∃ g : group F r (depth n), table g = x) ?_ (by simp)
  simp only [← reachable_iff, table_one]
  polytime [Table.ptime_move]

end DualDistance.Explicit
