import Superlinear.LinearSystems.Grid
import Superlinear.LinearSystems.Systems
import Shared.Complexity.Circuit.Boolean

/-! # The grid as a linear system (Section 21.4, Step 1)

We number the cells row by row and write down the matrix of the equations. It has the three properties that are needed
later.

* Its system contains `M x = y` (`Grid.contains`).
* Whatever the coefficients are, an equation involves only cells at a few fixed distances (`Grid.entry_eq_zero`).
* Every entry depends on at most one coefficient or switch (`Grid.hasCirc_entry`). -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset

/-! ## Numbering the unknowns -/

/-- The place of an unknown in its cell. -/
def Track.number : Track → ℕ
  | .input => 0 | .rowSum => 1 | .entering => 2 | .leaving => 3 | .permuted => 4 | .columnSum => 5

/-- The unknown at a given place in a cell. -/
def Track.ofNumber : ℕ → Track
  | 0 => .input | 1 => .rowSum | 2 => .entering | 3 => .leaving | 4 => .permuted | _ => .columnSum

theorem Track.number_lt (τ : Track) : τ.number < 6 := by cases τ <;> decide

/-- The number of the unknown `τ` in row `i` and column `l`, on a grid with `m` columns. Conversely, the unknown number
`k` lies in cell `k / 6`, which is in row `k / 6 / m` and column `k / 6 % m`. -/
def node (m i l : ℕ) (τ : Track) : ℕ := 6 * (m * i + l) + τ.number

variable {rows m N l : ℕ}

theorem node_parts (i : ℕ) (hl : l < m) (τ : Track) :
    node m i l τ / 6 / m = i ∧ node m i l τ / 6 % m = l ∧ Track.ofNumber (node m i l τ % 6) = τ := by
  obtain ⟨cell, place⟩ := div_mod_of_lt (m * i + l) τ.number_lt
  rw [node, cell, place]
  exact ⟨(div_mod_of_lt i hl).1, (div_mod_of_lt i hl).2, by cases τ <;> rfl⟩

theorem node_of_parts (m k : ℕ) : node m (k / 6 / m) (k / 6 % m) (.ofNumber (k % 6)) = k := by
  have number : ∀ a < 6, (Track.ofNumber a).number = a := by decide
  rw [node, Nat.div_add_mod, number _ (by omega), Nat.div_add_mod]

theorem node_lt {i : ℕ} (hi : i < rows) (hl : l < m) (τ : Track) : node m i l τ < 6 * (m * rows) :=
  mul_add_lt (mul_add_lt hi hl) τ.number_lt

/-- The first `N` coordinates of `x`, laid out on the grid and continued by zeros. -/
def onGrid (m N : ℕ) (x : ℕ → F2) (i l : ℕ) (τ : Track) : F2 := ∑ k ∈ range N, pick (node m i l τ) k * x k

/-- The right-hand side has `y` at the inputs of the top row. -/
def gridRhs (m : ℕ) (y : ℕ → F2) (k : ℕ) : F2 :=
  if k / 6 / m = 0 ∧ Track.ofNumber (k % 6) = .input then y (k / 6 % m) else 0

/-- The unknowns `k` and `k'` lie in equal or consecutive cells, or one lies right above the other, or both lie in some
column `l` and are `stride l` rows apart. -/
def Adjacent (m : ℕ) (stride : ℕ → ℕ) (k k' : ℕ) : Prop :=
  Nat.dist (k / 6) (k' / 6) ≤ 1 ∨ Nat.dist (k / 6) (k' / 6) = m ∨ Nat.dist (k / 6) (k' / 6) = m * stride (k / 6 % m)

/-! ## The matrix -/

namespace Grid
variable (G : Grid rows m)

/-- The coefficient of the unknown `k'` in the equation for the unknown `k`, which is "unknown + its rule". Below the
grid the matrix is the identity. -/
def entry (k k' : ℕ) : F2 :=
  pick k k' + if k / 6 / m < rows then
    G.rule (fun i l τ => pick (node m i l τ) k') (k / 6 / m) (k / 6 % m) (.ofNumber (k % 6)) else 0

/-- The rules are linear. -/
theorem sum_rule_mul (x : ℕ → F2) (i l : ℕ) (τ : Track) :
    ∑ k ∈ range N, G.rule (fun i l τ => pick (node m i l τ) k) i l τ * x k = G.rule (onGrid m N x) i l τ := by
  cases τ <;> simp only [rule, onGrid] <;> (try split_ifs) <;>
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc, zero_add]

/-- A solution of the system obeys the rules of the grid. -/
theorem obeys_of_solves (hrows : 0 < rows) (fits : 6 * (m * rows) ≤ N) {x y : ℕ → F2}
    (solves : Solves N G.entry x (gridRhs m y)) : G.Obeys (onGrid m N x) y where
  rule i hi l hl τ := by
    have row := solves (node m i l τ) ((node_lt hi hl τ).trans_le fits)
    simp only [entry, gridRhs, node_parts i hl τ, ite_eq_left hi, add_mul, sum_add_distrib] at row
    rw [← row, G.sum_rule_mul, ← add_assoc, LinearBits.add_add_cancel_middle, onGrid]
  below i hi l hl τ := by
    by_cases inside : node m i l τ < N
    · simpa only [entry, gridRhs, onGrid, node_parts i hl τ, not_lt.2 hi, show i ≠ 0 by omega, false_and, ite_false,
        add_zero] using solves _ inside
    · refine sum_eq_zero fun k hk => ?_
      rw [pick_of_ne ((mem_range.1 hk).trans_le (not_lt.1 inside)).ne, zero_mul]

/-- **The system of the grid contains `M x = y`,** if its size `N` leaves room for all cells. -/
theorem contains (hrows : 0 < rows) (hm : 0 < m) (fits : 6 * (m * rows) ≤ N) :
    Contains N G.entry m G.block 6 (gridRhs m) := by
  have top (x : ℕ → F2) {l : ℕ} (hl : l < m) : onGrid m N x 0 l .input = x (6 * l) := by
    rw [onGrid, sum_pick_mul ((node_lt hrows hl _).trans_le fits)]
    simp [node, Track.number]
  refine ⟨fun _ => ite_self _, fun x y solves l hl => ?_, fun x y solves zero k hk => ?_⟩
  · rw [← (G.obeys_of_solves hrows fits solves).solves hrows hl]
    exact sum_congr rfl fun l' hl' => by rw [top x (mem_range.1 hl')]
  · have := (G.obeys_of_solves hrows fits solves).vanishes (fun l hl => (top x hl).trans (zero l hl))
      (k / 6 / m) (Nat.mod_lt (k / 6) hm) (.ofNumber (k % 6))
    rwa [onGrid, node_of_parts, sum_pick_mul hk] at this

/-- If layer `l` moves bits by `stride l` rows or not at all, then an equation involves only adjacent unknowns. -/
theorem entry_eq_zero {stride : ℕ → ℕ} (moves : ∀ l, ∀ i < rows, G.step l i = i ∨ Nat.dist i (G.step l i) = stride l)
    {k k' : ℕ} (far : ¬Adjacent m stride k k') : G.entry k k' = 0 := by
  have cell := Nat.div_add_mod (k / 6) m
  unfold Adjacent Nat.dist at far
  rw [entry, pick_of_ne (by omega), zero_add]
  generalize k / 6 / m = i at *
  generalize k / 6 % m = l at *
  refine ite_eq_right_iff.2 fun hi => ?_
  -- The rules mention six cells, and `k'` lies in none of them.
  have absent (i' l' : ℕ) (other : k' / 6 ≠ m * i' + l') (τ : Track) : pick (node m i' l' τ) k' = 0 :=
    pick_of_ne fun e => other (e ▸ (div_mod_of_lt _ τ.number_lt).1)
  have here := absent i l (by omega)
  have left := absent i (l - 1) (by omega)
  have right := absent i (l + 1) (by omega)
  have below := absent (i + 1) l (by rw [Nat.mul_succ]; omega)
  have above := absent (i - 1) l (by
    rcases i with _ | i
    · rw [Nat.zero_sub]; omega
    · rw [Nat.mul_succ] at cell; rw [Nat.add_sub_cancel]; omega)
  have across := absent (G.step l i) l (by
    rcases moves l i hi with stays | moved
    · rw [stays]; omega
    · rw [← moved, Nat.dist, Nat.mul_add, Nat.mul_sub, Nat.mul_sub] at far; omega)
  cases Track.ofNumber (k % 6) <;> simp [rule, here, left, right, below, above, across]

/-- Let the grid depend on an input, which contains `Y` and `Z` and from which `s` gates answer any question about one
switch. Then `s` gates compute any entry of the matrix. -/
theorem hasCirc_entry {α : Type} [Bits α] {G : α → Grid rows m} {s : ℕ} (hs : 1 ≤ s)
    (Y : ∀ i l, IsProj fun x => (G x).Y i l) (Z : ∀ i l, IsProj fun x => (G x).Z i l)
    (switch : ∀ l i (f : ℕ → F2), HasCirc (fun x => f ((G x).step l i)) s) (k k' : ℕ) :
    HasCirc (fun x => (G x).entry k k') s := by
  have affine {f : α → F2} (hf : IsProj f) (a b c : F2) : HasCirc (fun x => a + (b + f x * c)) s :=
    (hf.op (fun z _ => a + (b + z * c)) hf).mono hs
  unfold entry
  by_cases inside : k / 6 / m < rows
  swap
  · simp only [ite_eq_right inside]
    exact (IsProj.const _).hasCirc
  simp only [ite_eq_left inside]
  cases Track.ofNumber (k % 6) <;> simp only [rule]
  case rowSum => exact affine (Z _ _) _ _ _
  case columnSum => exact affine (Y _ _) _ _ _
  case leaving => exact switch _ _ fun i => pick k k' + pick (node m i (k / 6 % m) .entering) k'
  all_goals exact (IsProj.const _).hasCirc

end Grid
end Superlinear.LinearSystems
