import Superlinear.Definitions
import Shared.LinearAlgebra.Determinant

/-! # Linear systems with numbered unknowns

The hard system of Theorem 1.3 is built in two steps. A small dense system is contained in the system of a grid, and
that one is contained in a sparse system. This file says what "contained" means (`Contains`), and shows that the larger
system then is invertible if the smaller one is, and has the same answer.

To keep the arithmetic of the indices simple, vectors and matrices are functions on the natural numbers, of which only
the first `n` values matter. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

/-! ## Indices

Unknowns come in groups of some size `g`, and member `a` of group `i` has the number `g * i + a`. -/

theorem div_mod_of_lt {g a : ℕ} (i : ℕ) (ha : a < g) : (g * i + a) / g = i ∧ (g * i + a) % g = a :=
  (Nat.div_mod_unique (by omega)).2 ⟨by omega, ha⟩

theorem mul_add_lt {g a i N : ℕ} (hi : i < N) (ha : a < g) : g * i + a < g * N :=
  (Nat.mul_add_lt_mul_of_lt_of_lt hi ha).trans_eq (mul_comm N g)

/-- The row of coefficients that picks out the unknown number `k`. -/
def pick (k : ℕ) : ℕ → F2 := Pi.single k 1

theorem pick_of_ne {k j : ℕ} (ne : j ≠ k) : pick k j = 0 := Pi.single_eq_of_ne ne _

theorem sum_pick_mul {n k : ℕ} (hk : k < n) (x : ℕ → F2) : ∑ j ∈ range n, pick k j * x j = x k := by
  simp [pick, Pi.single_apply, hk]

/-! ## One system inside another -/

/-- `x` solves the `n` by `n` system `C x = y`. -/
def Solves (n : ℕ) (C : ℕ → ℕ → F2) (x y : ℕ → F2) : Prop := ∀ i < n, ∑ j ∈ range n, C i j * x j = y i

/-- The system `C x = y` is invertible, and the first coordinate of its solution is `b`. -/
structure HasAnswer (n : ℕ) (C : ℕ → ℕ → F2) (y : ℕ → F2) (b : F2) : Prop where
  invertible : ∀ x, Solves n C x (fun _ => 0) → ∀ i < n, x i = 0
  first : ∀ x, Solves n C x y → x 0 = b

/-- The system `C` of size `N` contains the system `M` of size `n`. The unknowns of `M` are those of `C` whose numbers
are multiples of `spacing`, and `rhs` turns a right-hand side for `M` into one for `C`. -/
structure Contains (N : ℕ) (C : ℕ → ℕ → F2) (n : ℕ) (M : ℕ → ℕ → F2) (spacing : ℕ) (rhs : (ℕ → F2) → ℕ → F2) :
    Prop where
  rhs_zero : ∀ k, rhs (fun _ => 0) k = 0
  /-- A solution of the large system restricts to a solution of the small one. -/
  solves : ∀ ξ y, Solves N C ξ (rhs y) → Solves n M (fun i => ξ (spacing * i)) y
  /-- If the restriction vanishes, then so does the solution. -/
  vanishes : ∀ ξ y, Solves N C ξ (rhs y) → (∀ i < n, ξ (spacing * i) = 0) → ∀ k < N, ξ k = 0

variable {N n spacing : ℕ} {C M : ℕ → ℕ → F2} {rhs : (ℕ → F2) → ℕ → F2} {y : ℕ → F2} {b : F2}

/-- The large system has the answer of the small one. -/
theorem Contains.hasAnswer (h : Contains N C n M spacing rhs) (small : HasAnswer n M y b) :
    HasAnswer N C (rhs y) b where
  invertible ξ solves := by
    rw [← funext h.rhs_zero] at solves
    exact h.vanishes ξ _ solves (small.invertible _ (h.solves ξ _ solves))
  first ξ solves := small.first (fun i => ξ (spacing * i)) (h.solves ξ y solves)

/-- The matrix `A + diag u`. -/
def addDiagonal (A : ℕ → ℕ → F2) (u : ℕ → F2) (i j : ℕ) : F2 := A i j + u i * pick i j

/-- Equation number `k` of the system `(A + diag u) x = y`. -/
theorem Solves.equation {A : ℕ → ℕ → F2} {u x : ℕ → F2} (h : Solves n (addDiagonal A u) x y) {k : ℕ} (hk : k < n) :
    ∑ j ∈ range n, A k j * x j + u k * x k = y k := by
  simpa only [addDiagonal, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sum_pick_mul hk] using h k hk

/-! ## From matrices and back -/

/-- A vector, continued by zeros. -/
def pad (x : Word n) (i : ℕ) : F2 := if h : i < n then x ⟨i, h⟩ else 0

@[simp] theorem pad_val (x : Word n) (i : Fin n) : pad x i = x i := dite_eq_left i.2

theorem solves_iff {A : Matrix (Fin n) (Fin n) F2} (entries : ∀ i j, A i j = C i j) (x y : ℕ → F2) :
    Solves n C x y ↔ (A *ᵥ fun j => x j) = fun i : Fin n => y i := by
  have row (i : Fin n) : (A *ᵥ fun j => x j) i = ∑ j ∈ range n, C i j * x j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [mulVec, dotProduct, entries]
  exact ⟨fun h => funext fun i => (row i).trans (h i i.2), fun h i hi => (row ⟨i, hi⟩).symm.trans (congrFun h _)⟩

/-- For an invertible matrix `A` and the right-hand side `A x`, the answer is the first coordinate of `x`. -/
theorem hasAnswer_of_isUnit {A : Matrix (Fin n) (Fin n) F2} (entries : ∀ i j, A i j = C i j) (unit : IsUnit A)
    (hn : 0 < n) (x : Word n) : HasAnswer n C (pad (A *ᵥ x)) (x ⟨0, hn⟩) where
  invertible z solves i hi := by
    have : (A *ᵥ fun j => z j) = A *ᵥ 0 := ((solves_iff entries _ _).1 solves).trans (mulVec_zero A).symm
    exact congrFun (mulVec_injective_of_isUnit unit this) ⟨i, hi⟩
  first z solves := by
    have : (A *ᵥ fun j => z j) = A *ᵥ x := ((solves_iff entries _ _).1 solves).trans (funext (pad_val _))
    exact congrFun (mulVec_injective_of_isUnit unit this) ⟨0, hn⟩

/-- A system that has an answer meets the promise of the task `FirstCoordinate`, and no other answer is right. -/
theorem HasAnswer.eq_of_firstCoordinate {A : ℕ → ℕ → F2} {u v : ℕ → F2} {answer : F2}
    (h : HasAnswer n (addDiagonal A u) v b) (hn : 0 < n)
    (right : FirstCoordinate (of fun i j : Fin n => A i j) (fun i => u i, fun i => v i) answer) : answer = b := by
  let B := (of fun i j : Fin n => A i j) + diagonal fun i : Fin n => u i
  have entries (i j : Fin n) : B i j = addDiagonal A u i j := by
    simp [B, addDiagonal, pick, diagonal_apply, Pi.single_apply, Fin.val_inj, eq_comm (a := j)]
  have solves (x : Word n) (y : ℕ → F2) (hx : B *ᵥ x = fun i : Fin n => y i) : Solves n (addDiagonal A u) (pad x) y :=
    (solves_iff entries _ _).2 (by simpa using hx)
  have unit : IsUnit B := mulVec_injective_iff_isUnit.1 fun x x' same => funext fun i => by
    have kernel : B *ᵥ (x - x') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 same
    exact sub_eq_zero.1 ((pad_val (x - x') i).symm.trans (h.invertible _ (solves _ (fun _ => 0) kernel) i i.2))
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 unit fun i => v i
  calc answer = x ⟨0, hn⟩ := right unit x hx hn
    _ = pad x 0 := (pad_val x ⟨0, hn⟩).symm
    _ = b := h.first _ (solves x v hx)

end Superlinear.LinearSystems
