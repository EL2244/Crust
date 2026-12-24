import Shared.Cryptography.Definitions.Attackers
import Shared.LinearAlgebra.Determinant

/-! # Packing rows into bases, one exchange at a time

For Lemma 7.1 the paper cites Edmonds' algorithm and the matroid union theorem. We use a local search in the style of push and
relabel, which needs neither.

Every block starts as the basis of unit vectors, at the level `N + 1`, and every row starts unused, at the level `N`. An unused
row takes the place of a vector one level above it, if there is a block where it can. Otherwise it steps down by one level. Both
moves keep the rule that **every block spans every row, by vectors at most one level above that row**. When no move is left, the
unused rows are at the bottom. There are more levels than dimensions, so at some level the span of the rows does not grow, and
that span is the subspace that we want. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Function Submodule

/-- No row occurs in two places. -/
def NoRepeats {P ι : Type} (row : P → Option ι) : Prop := ∀ p q a, row p = some a → row q = some a → p = q

/-- The state of the search. Each of the blocks `G` has `N` slots, and a slot may hold one of the rows `ι`. -/
structure Packing (ι G : Type) (N : ℕ) where
  row : G × Fin N → Option ι
  level : ι → Fin (N + 1)

namespace Packing
variable {ι G : Type} {N : ℕ}

section
variable (v : ι → Str N) (s : Packing ι G N)

/-- A slot without a row holds its unit vector. -/
def vector (p : G × Fin N) : Str N := (s.row p).elim (fun j => if p.2 = j then 1 else 0) v

/-- The level of the vector in a slot. -/
def height (p : G × Fin N) : ℕ := (s.row p).elim (N + 1) fun a => s.level a

def block (g : G) : Matrix (Fin N) (Fin N) F2 := .of fun i => s.vector v (g, i)

/-- The span of the vectors of the block `g` up to the level `j`. -/
def below (g : G) (j : ℕ) : Submodule F2 (Str N) :=
  span F2 (Set.range fun i => if s.height (g, i) ≤ j then s.vector v (g, i) else 0)

/-- The blocks are disjoint bases, and each of them spans every row by vectors at most one level above it. -/
def Valid : Prop := NoRepeats s.row ∧ ∀ g, IsUnit (s.block v g) ∧ ∀ a, v a ∈ s.below v g (s.level a + 1)

def Unused (a : ι) : Prop := ∀ p, s.row p ≠ some a

def start : Packing ι G N := ⟨fun _ => none, fun _ => Fin.last N⟩

/-- Put the row `a` into the slot `p`. A row that was there becomes unused. -/
def put (p : G × Fin N) (a : ι) [DecidableEq G] : Packing ι G N := ⟨update s.row p (some a), s.level⟩

def relevel (a : ι) (j : Fin (N + 1)) [DecidableEq ι] : Packing ι G N := ⟨s.row, update s.level a j⟩

/-- Every move lowers this number. -/
def potential [Fintype ι] [Fintype G] : ℕ := ∑ a, (s.level a : ℕ) + ∑ p, s.height p

end

variable {v : ι → Str N} {s : Packing ι G N} {g : G} {a : ι} {j j' : ℕ}

theorem below_le_iff {U : Submodule F2 (Str N)} : s.below v g j ≤ U ↔ ∀ i, s.height (g, i) ≤ j → s.vector v (g, i) ∈ U := by
  rw [below, span_le, Set.range_subset_iff]
  exact forall_congr' fun i => by split_ifs with low <;> simp [low]

theorem vector_mem_below {i : Fin N} (low : s.height (g, i) ≤ j) : s.vector v (g, i) ∈ s.below v g j :=
  below_le_iff.1 le_rfl i low

theorem below_mono (le : j ≤ j') : s.below v g j ≤ s.below v g j' := below_le_iff.2 fun _ low => vector_mem_below (low.trans le)

theorem isUnit_block_iff : IsUnit (s.block v g) ↔ ∀ x, x ∈ s.below v g (N + 1) := by
  have top (p : G × Fin N) : s.height p ≤ N + 1 := by
    unfold height
    cases s.row p with
    | none => exact le_rfl
    | some a => exact (s.level a).2.le
  simp only [← Matrix.vecMul_surjective_iff_isUnit, below, top, ite_true, mem_span_range_iff_exists_fun, Matrix.vecMul_eq_sum]
  rfl

theorem valid_start : (start : Packing ι G N).Valid v :=
  have identity (g : G) : IsUnit (start.block v g) := isUnit_one (M := Matrix (Fin N) (Fin N) F2)
  ⟨nofun, fun g => ⟨identity g, fun a => isUnit_block_iff.1 (identity g) (v a)⟩⟩

/-- At some level, every block spans all the rows up to that level without help from above. Otherwise the span of the rows would
gain a dimension at each of the `N + 1` levels. -/
theorem Valid.exists_level (valid : s.Valid v) : ∃ j : Fin (N + 1), ∀ g a, (s.level a : ℕ) ≤ j → v a ∈ s.below v g j := by
  by_contra! fails
  let V (j : ℕ) := span F2 (v '' {a | (s.level a : ℕ) < j})
  have grows (j : Fin (N + 1)) : V j < V (j + 1) := by
    obtain ⟨g, a, low, outside⟩ := fails j
    have spanned : V j ≤ s.below v g j := span_le.2 fun _ ⟨b, lower, eq⟩ => eq ▸ below_mono lower ((valid.2 g).2 b)
    exact SetLike.lt_iff_le_and_exists.2 ⟨span_mono (Set.image_mono fun _ => Nat.lt_succ_of_lt), v a,
      subset_span ⟨a, Nat.lt_succ_of_le low, rfl⟩, fun inside => outside (spanned inside)⟩
  have large (j : ℕ) (le : j ≤ N + 1) : j ≤ Module.finrank F2 (V j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (grows ⟨j, le⟩))
  simpa using (large _ le_rfl).trans (finrank_le _)

/-! ## The two moves -/

/-- The exchange lemma: a combination that lies outside `W` can take the place of one of its terms that does. -/
private theorem exists_exchange {u : Fin N → Str N} {x : Str N} {W : Submodule F2 (Str N)} (inside : x ∈ span F2 (Set.range u))
    (outside : x ∉ W) : ∃ i, u i ∉ W ∧ ∀ U : Submodule F2 (Str N), x ∈ U → (∀ i' ≠ i, u i' ∈ U) → u i ∈ U := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun F2).1 inside
  obtain ⟨i, leaves⟩ : ∃ i, c i • u i ∉ W := not_forall.1 fun all => outside (W.sum_mem fun i _ => all i)
  refine ⟨i, fun mem => leaves (W.smul_mem _ mem), fun U sum others => ?_⟩
  have rest : ∑ i' ∈ Finset.univ.erase i, c i' • u i' ∈ U :=
    U.sum_mem fun i' mem => U.smul_mem _ (others i' (Finset.ne_of_mem_erase mem))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), U.add_mem_iff_left rest] at sum
  exact (U.smul_mem_iff fun zero => leaves (by simp [zero])).1 sum

section
variable [DecidableEq G] {p : G × Fin N}

theorem vector_put : (s.put p a).vector v = update (s.vector v) p (v a) :=
  funext fun q => by by_cases here : q = p <;> simp [vector, put, here]

theorem height_put : (s.put p a).height = update s.height p (s.level a) :=
  funext fun q => by by_cases here : q = p <;> simp [height, put, here]

/-- If the block `g` needs a vector above the row `a` to span it, then `a` can replace such a vector, and no span shrinks. -/
theorem Valid.exists_slot (valid : s.Valid v) (outside : v a ∉ s.below v g (s.level a)) :
    ∃ p, s.level a < s.height p ∧ ∀ g' j, s.below v g' j ≤ (s.put p a).below v g' j := by
  obtain ⟨i, leaves, replaced⟩ := exists_exchange ((valid.2 g).2 a) outside
  have above : s.height (g, i) = s.level a + 1 := by
    split_ifs at leaves with low
    exacts [le_antisymm low (not_le.1 fun lower => leaves (vector_mem_below lower)), absurd (zero_mem _) leaves]
  refine ⟨(g, i), by omega, fun g' j => below_le_iff.2 fun i' low => ?_⟩
  have held (i' : Fin N) := vector_mem_below (s := s.put (g, i) a) (v := v) (g := g') (i := i') (j := j)
  rw [vector_put, height_put] at held
  have kept (i' : Fin N) (other : (g', i') ≠ (g, i)) :
      s.height (g', i') ≤ j → s.vector v (g', i') ∈ (s.put (g, i) a).below v g' j := by
    simpa only [update_of_ne other] using held i'
  rcases ne_or_eq (g', i') (g, i) with other | same
  · exact kept i' other low
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  have new := held i'
  rw [update_self, update_self] at new
  rw [ite_eq_left above.le] at replaced
  refine replaced _ (new (by omega)) fun i other => ?_
  split_ifs
  exacts [kept i (by simpa using other) (by omega), zero_mem _]

end

variable [Fintype ι] [Fintype G]

/-- The first move: an unused row enters a block. -/
theorem Valid.enter [DecidableEq G] (valid : s.Valid v) (unused : s.Unused a) (outside : v a ∉ s.below v g (s.level a)) :
    ∃ p, (s.put p a).Valid v ∧ (s.put p a).potential < s.potential := by
  obtain ⟨p, above, grows⟩ := valid.exists_slot outside
  refine ⟨p, ⟨fun q q' b => ?_, fun g => ⟨?_, fun b => grows g _ ((valid.2 g).2 b)⟩⟩, ?_⟩
  · have := valid.1 q q' b
    have := unused q
    have := unused q'
    simp only [put, update_apply]
    grind
  · exact isUnit_block_iff.2 fun x => grows g _ (isUnit_block_iff.1 (valid.2 g).1 x)
  · rw [potential, height_put]
    exact Nat.add_lt_add_left (Fintype.sum_strictMono (update_lt_self_iff.2 above)) _

/-- The second move: an unused row that can enter no block steps down by one level. -/
theorem Valid.descend [DecidableEq ι] (valid : s.Valid v) (unused : s.Unused a) (inside : ∀ g, v a ∈ s.below v g (s.level a))
    {j : Fin (N + 1)} (next : (j : ℕ) + 1 = s.level a) : (s.relevel a j).Valid v ∧ (s.relevel a j).potential < s.potential := by
  have heights : (s.relevel a j).height = s.height := funext fun p => by
    have := unused p
    cases held : s.row p <;> simp_all [height, relevel]
  have spans : (s.relevel a j).below v = s.below v := by
    unfold below
    rw [heights]
    rfl
  refine ⟨⟨valid.1, fun g => ⟨(valid.2 g).1, fun b => ?_⟩⟩, ?_⟩
  · rw [spans]
    rcases eq_or_ne b a with rfl | other
    · simpa [relevel, next] using inside g
    · simpa [relevel, other] using (valid.2 g).2 b
  · rw [potential, heights]
    exact Nat.add_lt_add_right
      (Fintype.sum_strictMono ((comp_update Fin.val s.level a j).trans_lt (update_lt_self_iff.2 next.le))) _

variable [DecidableEq ι] [DecidableEq G]

open Classical in
/-- The valid states of lower potential that differ from `s` in one slot or in one level. -/
def moves (v : ι → Str N) (s : Packing ι G N) : Finset (Packing ι G N) :=
  {t ∈ (Finset.univ.image fun x : (G × Fin N) × ι => s.put x.1 x.2) ∪
    (Finset.univ.image fun x : ι × Fin (N + 1) => s.relevel x.1 x.2) | t.Valid v ∧ t.potential < s.potential}

/-- When the search stops, the unused rows are at the bottom. -/
theorem Valid.level_eq_zero (valid : s.Valid v) (stopped : s.moves v = ∅) (unused : s.Unused a) : (s.level a : ℕ) = 0 := by
  by_contra high
  refine absurd stopped (Finset.Nonempty.ne_empty ?_)
  simp only [Finset.Nonempty, moves, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  by_cases inside : ∀ g, v a ∈ s.below v g (s.level a)
  · exact ⟨_, .inr ⟨(a, ⟨s.level a - 1, by omega⟩), rfl⟩, valid.descend unused inside (Nat.sub_one_add_one high)⟩
  · obtain ⟨g, outside⟩ := not_forall.1 inside
    obtain ⟨p, better⟩ := valid.enter unused outside
    exact ⟨_, .inl ⟨(p, a), rfl⟩, better⟩

end Packing

end WorstCaseLpn
