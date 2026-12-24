import Superlinear.LinearSystems.GridSystem
import Superlinear.LinearSystems.Sparsify
import Shared.Complexity.PolyTime.Bridge
import Shared.Complexity.PolyTime.Calculus.Algebra
import Shared.Complexity.PolyTime.Calculus.Finset
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! # The matrices of Theorem 1.3 (Construction 21.1 and Section 21.4)

The matrix `Aₙ` is the sparse matrix of `Sparsify.lean` for a graph that contains the grid. We do not know for which
digit length `d` and word length the predictors are missing, so the graph has the edges of the grids for all choices of
`d` and of the number `m` of columns. There are only about `(log log n)²` such types, and the degree of the graph is of
this order.

The paper gives each type its own unknowns. Here the types share them, and the diagonal selects one type. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Classical

/-- The distance between the rows that layer `l` of the switching network connects, for digits of `d` bits. The layer
`l = d² s + d a + b` changes digit `s`, which has the weight `2 ^ (d s)`, by Pratt's distance `2 ^ a * 3 ^ b`. -/
def stride (d l : ℕ) : ℕ := 2 ^ (d * (l / (d * d)) + l % (d * d) / d) * 3 ^ (l % (d * d) % d)

/-- The powers of two up to `log n`. -/
def lengths (n : ℕ) : Finset ℕ := (range (Nat.log 2 n + 1)).filter fun d => 0 < d ∧ d ≤ 2 ^ Nat.log 2 d

/-- The graph of `Aₙ`: the unknowns are adjacent in the grid with `m` columns and digits of `d` bits, for some `d`
and `m`. -/
def graph (n k k' : ℕ) : Prop := ∃ d ∈ lengths n, ∃ m ∈ lengths n, Adjacent m (stride d) k k'

/-- A bound on the degree of the graph. In each grid, seven cells of six unknowns are adjacent to a given unknown. -/
def degree (n : ℕ) : ℕ := 42 * (Nat.log 2 (Nat.log 2 n) + 1) ^ 2

/-- The number of vertices for which a sparse system of size `n` has room. -/
def vertices (n : ℕ) : ℕ := n / (3 * degree n)

/-- **The matrix `Aₙ`.** -/
def hardMatrix (n : ℕ) : Matrix (Fin n) (Fin n) F2 := .of fun k k' => sparseEntry (graph n) (vertices n) (degree n) k k'

theorem mem_lengths {n d : ℕ} (power : d.isPowerOfTwo) (short : d ≤ Nat.log 2 n) : d ∈ lengths n := by
  obtain ⟨e, rfl⟩ := power
  exact mem_filter.2 ⟨mem_range.2 (by omega), Nat.two_pow_pos e, by rw [Nat.log_pow (by omega)]⟩

theorem card_lengths_le (n : ℕ) : (lengths n).card ≤ Nat.log 2 (Nat.log 2 n) + 1 := by
  refine (card_le_card fun d hd => ?_).trans ((card_image_le (f := (2 ^ ·))).trans (card_range _).le)
  obtain ⟨short, pos, power⟩ := mem_filter.1 hd
  exact mem_image.2 ⟨Nat.log 2 d,
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_of_lt_succ (mem_range.1 short)))),
    le_antisymm (Nat.pow_log_le_self 2 pos.ne') power⟩

/-! ## The matrix is sparse -/

/-- Two cells that are a stride apart lie in the same column, so they have the same stride. -/
theorem Adjacent.symm {m k k' : ℕ} {stride : ℕ → ℕ} (h : Adjacent m stride k k') : Adjacent m stride k' k := by
  rw [Adjacent, Nat.dist_comm]
  refine h.imp_right (Or.imp_right fun apart => apart.trans ?_)
  unfold Nat.dist at apart
  suffices column : k / 6 % m = k' / 6 % m by rw [column]
  generalize stride (k / 6 % m) = rows at apart
  rcases (by omega : k / 6 = k' / 6 + m * rows ∨ k' / 6 = k / 6 + m * rows) with e | e <;>
    rw [e, Nat.add_mul_mod_self_left]

/-- In one grid an unknown has at most 7 · 6 neighbors. -/
theorem exists_neighbors (m : ℕ) (stride : ℕ → ℕ) (k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 42 ∧ ∀ k', Adjacent m stride k k' → k' ∈ S := by
  unfold Adjacent Nat.dist
  generalize m * stride (k / 6 % m) = far
  generalize k / 6 = c
  refine ⟨([c, c + 1, c - 1, c + m, c - m, c + far, c - far].toFinset ×ˢ range 6).image fun p => 6 * p.1 + p.2, ?_,
    fun k' near => mem_image.2 ⟨(k' / 6, k' % 6), mem_product.2 ⟨?_, mem_range.2 (Nat.mod_lt _ (by omega))⟩,
      Nat.div_add_mod k' 6⟩⟩
  · refine card_image_le.trans ?_
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right 6 (List.toFinset_card_le _)
  · simp only [List.mem_toFinset, List.mem_cons]
    omega

theorem hasDegree_graph (n N : ℕ) : HasDegree (graph n) N (degree n) where
  pos := by unfold degree; positivity
  symm := fun ⟨d, hd, m, hm, adjacent⟩ => ⟨d, hd, m, hm, adjacent.symm⟩
  count_le k := by
    rw [Nat.count_eq_card_filter_range]
    choose S few covers using fun type : ℕ × ℕ => exists_neighbors type.2 (stride type.1) k
    calc _ ≤ ((lengths n ×ˢ lengths n).biUnion S).card := card_le_card fun k' hk' => by
          obtain ⟨-, d, hd, m, hm, adjacent⟩ := mem_filter.1 hk'
          exact mem_biUnion.2 ⟨(d, m), mem_product.2 ⟨hd, hm⟩, covers _ _ adjacent⟩
      _ ≤ (lengths n ×ˢ lengths n).card * 42 := card_biUnion_le_card_mul _ _ _ fun type _ => few type
      _ ≤ degree n := by
          rw [card_product, mul_comm, degree, sq]
          exact Nat.mul_le_mul_left 42 (Nat.mul_le_mul (card_lengths_le n) (card_lengths_le n))

theorem sparse_hardMatrix (n : ℕ) : Sparse (hardMatrix n) := (hasDegree_graph n _).sparse n

/-! ## The matrix is explicit

`PTime e f` says that `f a` is computed in polynomial time from the code `e a`, and `PDec` says it of a property. The
tactic `ptime` of the shared library proves these by following the definitions. -/

/-- To compare a product with `D`, a factor can be cut off above `D`. So no exponentially large number is needed. -/
theorem eq_mul_iff_eq_mul_min (D a x : ℕ) : D = a * x ↔ D = a * min x (D + 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · simp only [Nat.zero_mul]
  rcases Nat.le_total x (D + 1) with small | large
  · rw [min_eq_left small]
  · have := Nat.le_mul_of_pos_left x pos
    have := Nat.le_mul_of_pos_left (D + 1) pos
    rw [min_eq_right large]
    omega

section
variable {α : Type} {e : α → Tree} {n k k' : α → ℕ} (hn : PTime e n) (hk : PTime e k) (hk' : PTime e k')
include hn

theorem ptime_lengths : PTime e fun a => lengths (n a) := by
  unfold lengths
  ptime [PDec.le_pow]

theorem ptime_degree : PTime e fun a => degree (n a) := by
  unfold degree
  ptime

include hk hk'

theorem pdec_graph : PDec e fun a => graph (n a) (k a) (k' a) := by
  have capped (D m a b : ℕ) : D = m * (2 ^ a * 3 ^ b) ↔ D = m * min (3 ^ b) (D + 1) * min (2 ^ a) (D + 1) := by
    rw [← mul_assoc, eq_mul_iff_eq_mul_min, mul_right_comm, eq_mul_iff_eq_mul_min]
  simp only [graph, Adjacent, stride, capped]
  ptime [ptime_lengths, PTime.min_pow]

theorem ptime_port : PTime e fun a => port (graph (n a)) (k a) (k' a) := by
  simp only [port, Nat.count_eq_card_filter_range]
  ptime [pdec_graph]

theorem ptime_entry : PTime e fun a => sparseEntry (graph (n a)) (vertices (n a)) (degree (n a)) (k a) (k' a) := by
  unfold sparseEntry copyRow sumRow beyond pick copyAt productAt sumAt vertices
  simp only [Pi.single_apply]
  ptime [pdec_graph, ptime_port, ptime_degree]

end

/-- A Turing machine writes `Aₙ` in time polynomial in `n`. -/
theorem polyTime_hardMatrix : PolyTime hardMatrix := by
  rw [polyTime_iff_ptime]
  unfold hardMatrix
  ptime [ptime_entry]

end Superlinear.LinearSystems
