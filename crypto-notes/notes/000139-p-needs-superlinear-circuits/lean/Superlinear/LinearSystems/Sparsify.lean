import Superlinear.LinearSystems.Systems
import Shared.Complexity.Circuit.Boolean

/-! # Three ones in a row, and all coefficients on the diagonal (Section 21.4, Steps 1 and 2)

Let `E` be a graph on `N` vertices, of degree at most `g`, and let the nonzero entries of a matrix `C` lie on its edges.
We rewrite `C x = y` as a sparse system whose matrix depends on the graph alone, apart from its diagonal.

Every vertex has `g` ports, and each of its edges leaves by a port of its own. Port `a` of vertex `i`, whose edge leads
to the vertex `j`, has three unknowns and three equations.

| Number | Unknown | Equation with this number |
|-|-|-|
| `copyAt g i a` | a copy of `x i` | the product is `C j i` times the copy |
| `productAt g i a` | the product `C j i * x i` | the next copy is the same; at the last port, the sum is `y i` |
| `sumAt g i a` | a partial sum of row `i` | it is the sum before it, plus the product at the other end of the edge |

The equation for the product has the number of the copy, and this puts the coefficient `C j i` on the diagonal. That the
system says what it should is shown in `SparseSolutions.lean`. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Classical

section Definitions
variable (E : ℕ → ℕ → Prop) (N g : ℕ)

/-- `E` is an undirected graph in which every vertex has at most `g` neighbors below `N`. Loops are allowed. -/
structure HasDegree : Prop where
  pos : 0 < g
  symm : ∀ {i j}, E i j → E j i
  count_le : ∀ i, Nat.count (E i) N ≤ g

/-- The edge from `i` to `j` leaves `i` by this port. -/
def port (i j : ℕ) : ℕ := Nat.count (E i) j

/-- The vertices to which port `a` of vertex `i` leads. There is one, or none if the port is not in use. -/
def beyond (i a : ℕ) : Finset ℕ := (range N).filter fun j => E i j ∧ port E i j = a

/-- The vertex to which port `a` of vertex `i` leads, if the port is in use. -/
def neighbor (i a : ℕ) : ℕ := Nat.nth (E i) a

/-- The number of the copy at port `a` of vertex `i`. -/
def copyAt (i a : ℕ) : ℕ := 3 * (g * i + a)

/-- The number of the product at that port. -/
def productAt (i a : ℕ) : ℕ := 3 * (g * i + a) + 1

/-- The number of the partial sum at that port. -/
def sumAt (i a : ℕ) : ℕ := 3 * (g * i + a) + 2

/-- The coefficients of "copy + next copy", or at the last port those of "sum". -/
def copyRow (i a k : ℕ) : F2 :=
  if a + 1 = g then pick (sumAt g i a) k else pick (copyAt g i a) k + pick (copyAt g i (a + 1)) k

/-- The coefficients of "sum + previous sum + product at the other end". -/
def sumRow (i a k : ℕ) : F2 :=
  pick (sumAt g i a) k + (if a = 0 then 0 else pick (sumAt g i (a - 1)) k) +
    ∑ j ∈ beyond E N i a, pick (productAt g j (port E j i)) k

/-- **The sparse matrix.** Row `k` belongs to port `k / 3 % g` of vertex `k / 3 / g`. The rows after the last vertex are
zero. -/
def sparseEntry (k k' : ℕ) : F2 :=
  if N ≤ k / 3 / g then 0
  else if k % 3 = 0 then pick (productAt g (k / 3 / g) (k / 3 % g)) k'
  else if k % 3 = 1 then copyRow g (k / 3 / g) (k / 3 % g) k'
  else sumRow E N g (k / 3 / g) (k / 3 % g) k'

/-- The diagonal holds the entries of `C`, and ones in the rows after the last vertex. -/
def sparseDiagonal (C : ℕ → ℕ → F2) (k : ℕ) : F2 :=
  if N ≤ k / 3 / g then 1 else if k % 3 = 0 then C (neighbor E (k / 3 / g) (k / 3 % g)) (k / 3 / g) else 0

/-- The right-hand side has `y i` at the last port of vertex `i`. -/
def sparseRhs (y : ℕ → F2) (k : ℕ) : F2 :=
  if k / 3 / g < N ∧ k % 3 = 1 ∧ k / 3 % g + 1 = g then y (k / 3 / g) else 0

end Definitions

variable {E : ℕ → ℕ → Prop} {N g i j a k k' : ℕ}

/-- Each entry of the diagonal is a constant or an entry of `C`. -/
theorem hasCirc_sparseDiagonal {α : Type} [Bits α] {C : α → ℕ → ℕ → F2} {s : ℕ}
    (h : ∀ i j, HasCirc (fun x => C x i j) s) (k : ℕ) : HasCirc (fun x => sparseDiagonal E N g (C x) k) s := by
  unfold sparseDiagonal
  split_ifs
  exacts [(IsProj.const _).hasCirc, h _ _, (IsProj.const _).hasCirc]

/-! ## Every edge has a port of its own -/

theorem neighbor_port (edge : E i j) : neighbor E i (port E i j) = j := Nat.nth_count edge

theorem HasDegree.port_lt (G : HasDegree E N g) (edge : E i j) (hj : j < N) : port E i j < g :=
  (Nat.count_strict_mono edge hj).trans_le (G.count_le i)

theorem mem_beyond : j ∈ beyond E N i a ↔ j < N ∧ E i j ∧ port E i j = a := by rw [beyond, mem_filter, mem_range]

/-! ## The matrix is sparse -/

/-- The port at the other end of the edge that leaves by the port `q`. Here port `a` of vertex `i` is `g * i + a`. -/
def otherEnd (E : ℕ → ℕ → Prop) (g q : ℕ) : ℕ :=
  g * neighbor E (q / g) (q % g) + port E (neighbor E (q / g) (q % g)) (q / g)

theorem HasDegree.otherEnd_eq (G : HasDegree E N g) (edge : E i j) (hj : j < N) :
    otherEnd E g (g * i + port E i j) = g * j + port E j i := by
  obtain ⟨vertex, leaves⟩ := div_mod_of_lt i (G.port_lt edge hj)
  rw [otherEnd, vertex, leaves, neighbor_port edge]

/-- The places where the matrix may have a one, for each of the three kinds of rows. Only one of them is far from the
diagonal, and there the row and the column determine each other. -/
def MayBeOne (E : ℕ → ℕ → Prop) (g k k' : ℕ) : Prop :=
  k % 3 = 0 ∧ k' = k + 1 ∨
  k % 3 = 1 ∧ (k' = k - 1 ∨ k' = k + 1 ∨ k' = k + 2) ∨
  k % 3 = 2 ∧ (k' = k - 3 ∨ k' = k ∨ k' = 3 * otherEnd E g (k / 3) + 1 ∧ k = 3 * otherEnd E g (k' / 3) + 2)

theorem HasDegree.sparseEntry_eq_zero (G : HasDegree E N g) (far : ¬MayBeOne E g k k') :
    sparseEntry E N g k k' = 0 := by
  have parts := Nat.div_add_mod (k / 3) g
  unfold MayBeOne at far
  unfold sparseEntry
  generalize k / 3 / g = i at *
  generalize k / 3 % g = a at *
  split_ifs with late product copy
  · rfl
  · exact pick_of_ne (by unfold productAt; omega)
  · rw [copyRow, pick_of_ne (by unfold sumAt; omega), pick_of_ne (by unfold copyAt; omega),
      pick_of_ne (by unfold copyAt; omega), add_zero, ite_self]
  · have previous : (if a = 0 then 0 else pick (sumAt g i (a - 1)) k') = 0 :=
      ite_eq_left_iff.2 fun _ => pick_of_ne (by unfold sumAt; omega)
    have across : ∀ j ∈ beyond E N i a, pick (productAt g j (port E j i)) k' = 0 := fun j member => by
      obtain ⟨hj, edge, rfl⟩ := mem_beyond.1 member
      refine pick_of_ne fun (hk' : k' = 3 * (g * j + port E j i) + 1) => ?_
      rw [show k' / 3 = g * j + port E j i by omega, ← parts, G.otherEnd_eq edge hj,
        G.otherEnd_eq (G.symm edge) (by omega)] at far
      omega
    rw [sumRow, previous, sum_eq_zero across, pick_of_ne (by unfold sumAt; omega), add_zero, add_zero]

theorem three_in_row (E : ℕ → ℕ → Prop) (g k : ℕ) : ∃ a b c, ∀ k', MayBeOne E g k k' → k' = a ∨ k' = b ∨ k' = c := by
  unfold MayBeOne
  by_cases sum : k % 3 = 2
  · exact ⟨k - 3, k, 3 * otherEnd E g (k / 3) + 1, fun _ _ => by omega⟩
  · exact ⟨k - 1, k + 1, k + 2, fun _ _ => by omega⟩

theorem three_in_column (E : ℕ → ℕ → Prop) (g k' : ℕ) : ∃ a b c, ∀ k, MayBeOne E g k k' → k = a ∨ k = b ∨ k = c := by
  unfold MayBeOne
  rcases (by omega : k' % 3 = 0 ∨ k' % 3 = 1 ∨ k' % 3 = 2) with copy | product | sum
  · exact ⟨k' - 2, k' + 1, k' + 2, fun _ _ => by omega⟩
  · exact ⟨k' - 1, k', 3 * otherEnd E g (k' / 3) + 2, fun _ _ => by omega⟩
  · exact ⟨k' - 1, k', k' + 3, fun _ _ => by omega⟩

/-- **There are at most three ones in each row and in each column.** -/
theorem HasDegree.sparse (G : HasDegree E N g) (n : ℕ) :
    Sparse (Matrix.of fun k k' : Fin n => sparseEntry E N g k k') := fun k => by
  have support {k k' : ℕ} (one : sparseEntry E N g k k' ≠ 0) : MayBeOne E g k k' :=
    not_not.1 (mt G.sparseEntry_eq_zero one)
  have few {S : Finset (Fin n)} {a b c : ℕ} (h : ∀ k ∈ S, k.1 = a ∨ k.1 = b ∨ k.1 = c) : #S ≤ 3 :=
    (card_le_card_of_injOn (t := {a, b, c}) Fin.val (fun k hk => by simpa using h k hk) Fin.val_injective.injOn).trans
      card_le_three
  obtain ⟨a, b, c, row⟩ := three_in_row E g k
  obtain ⟨a', b', c', column⟩ := three_in_column E g k
  exact ⟨few fun k' h => row k' (support (mem_filter.1 h).2), few fun k' h => column k' (support (mem_filter.1 h).2)⟩

end Superlinear.LinearSystems
