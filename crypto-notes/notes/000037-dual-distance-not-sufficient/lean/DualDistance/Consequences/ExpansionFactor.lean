import DualDistance.Background.ParityChecks
import DualDistance.Statements
import Shared.Algebra.Graphs.Multigraph

/-!
# The range of the expansion factor

Two standard facts from the introduction. A factor above `k / 2` rules out short parity checks, and on large sets the
factor cannot be much above `k - 1`, because a connected set of `j` equations has at most `(k - 1) j + 1` variables.
-/

namespace DualDistance
open Bipartite Finset

/-- A set that expands by more than `k / 2` has a variable that it contains only once. -/
theorem expansion_gives_dual_distance : ExpansionGivesDualDistance := by
  intro S k D α arity hα expands
  refine System.dualDistanceAtLeast_of_unique fun T nonempty small => ?_
  have many := IsExpander.isBoundaryExpander expands (fun e => (arity e).le) T small
  have positive : 0 < (2 * α - k) * #T := mul_pos (by linarith) (Nat.cast_pos.2 nonempty.card_pos)
  obtain ⟨x, hx⟩ := card_pos.1 (Nat.cast_pos.1 (positive.trans_le many))
  exact ⟨x, (mem_uniqueNeighbors _).1 hx⟩

namespace System
variable (S : System) {T U : Finset (Fin S.M)} {k : ℕ}

/-- A nonempty set of equations is *crowded* if it has no more variables than equations. -/
def Crowded (T : Finset (Fin S.M)) : Prop := T.Nonempty ∧ #(neighbors S.vars T) ≤ #T

/-- A minimal crowded set is connected, since of two separate parts one would be crowded. -/
theorem exists_adjacent (hT : Minimal S.Crowded T) (hU : U ⊂ T) (nonempty : U.Nonempty) :
    ∃ e ∈ T \ U, (S.vars e ∩ neighbors S.vars U).Nonempty := by
  by_contra apart
  have roomy {V} (hV : V ⊂ T) (h : V.Nonempty) : #V < #(neighbors S.vars V) :=
    not_le.1 fun le => hV.2 (hT.2 ⟨h, le⟩ hV.1)
  have disjoint : Disjoint (neighbors S.vars (T \ U)) (neighbors S.vars U) := disjoint_left.2 fun x hx hx' =>
    let ⟨e, he, hxe⟩ := (mem_neighbors _).1 hx
    apart ⟨e, he, x, mem_inter.2 ⟨hxe, hx'⟩⟩
  have union : neighbors S.vars (T \ U) ∪ neighbors S.vars U ⊆ neighbors S.vars T := fun x => by
    simp only [mem_union, mem_neighbors]
    rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    exacts [⟨e, sdiff_subset he, hx⟩, ⟨e, hU.1 he, hx⟩]
  have := (card_union_of_disjoint disjoint).ge.trans ((card_le_card union).trans hT.1.2)
  have := roomy hU nonempty
  have := roomy (sdiff_ssubset hU.1 nonempty) (sdiff_nonempty.2 hU.2)
  have := card_sdiff_add_card_eq_card hU.1
  omega

/-- Growing a connected set inside a minimal crowded set, each new equation brings at most `k - 1` new variables. -/
theorem exists_few_variables (arity : S.HasArity k) (hT : Minimal S.Crowded T) {j : ℕ} (hj : 1 ≤ j) (hjT : j ≤ #T) :
    ∃ U ⊆ T, #U = j ∧ #(neighbors S.vars U) + j ≤ k * j + 1 := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨e, he⟩ := hT.1.1
    exact ⟨{e}, by simpa, rfl, by simp [neighbors, arity e]⟩
  | succ j hj ih =>
    obtain ⟨U, hU, rfl, few⟩ := ih (by omega)
    obtain ⟨e, he, shared⟩ := S.exists_adjacent hT ⟨hU, fun h => by have := card_le_card h; omega⟩ (card_pos.1 hj)
    rw [mem_sdiff] at he
    refine ⟨insert e U, insert_subset he.1 hU, card_insert_of_notMem he.2, ?_⟩
    have grown : neighbors S.vars (insert e U) = S.vars e ∪ neighbors S.vars U := by ext; simp [mem_neighbors]
    have := card_union_add_card_inter (S.vars e) (neighbors S.vars U)
    have := shared.card_pos
    have := arity e
    rw [grown, mul_add]
    omega

end System

/-- A minimal crowded set is either small, and then it does not expand at all, or it has large connected parts. -/
theorem expansion_is_nearly_optimal : ExpansionIsNearlyOptimal := by
  intro S k D α arity hk hN hM hD expands
  have all : S.Crowded univ := ⟨⟨⟨0, hN.trans_le hM⟩, mem_univ _⟩, (card_le_univ _).trans (by simpa)⟩
  obtain ⟨T, hT⟩ := exists_minimal_of_wellFoundedLT S.Crowded ⟨_, all⟩
  have positive : (0 : ℝ) < D := Nat.cast_pos.2 hD
  obtain small | large := le_total #T D
  · have : α * #T ≤ 1 * #T := (expands T (Nat.cast_le.2 small)).trans (by simpa using hT.1.2)
    have := le_of_mul_le_mul_right this (Nat.cast_pos.2 hT.1.1.card_pos)
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith [one_div_pos.2 positive]
  · obtain ⟨U, -, rfl, few⟩ := S.exists_few_variables arity hT hD large
    have : (#(neighbors S.vars U) + #U : ℝ) ≤ k * #U + 1 := by exact_mod_cast few
    rw [← sub_le_iff_le_add', le_div_iff₀ positive]
    linarith [expands U le_rfl]

open Filter

/-- The number of variables tends to infinity. -/
theorem Sparse.tendsto_N {S : ℕ → System} {k : ℕ} (sparse : Sparse S k) : Tendsto (fun n => (S n).N) atTop atTop := by
  obtain ⟨C, linear⟩ := sparse.linear_size
  refine tendsto_atTop_atTop.2 fun b => ⟨C * b + 1, fun n hn => le_of_not_gt fun small => ?_⟩
  have := Nat.mul_le_mul_left C small.le
  have := (sparse.grows n).trans (linear n).2
  omega

/-- On sets of unbounded size, no sparse family expands by a constant factor above `k - 1`. -/
theorem Sparse.le_of_expanding {S : ℕ → System} {k : ℕ} {D : ℕ → ℝ} {α : ℝ} (sparse : Sparse S k) (hk : 2 ≤ k)
    (large : Tendsto D atTop atTop) (expands : ∀ n, (S n).Expanding (D n) α) : α ≤ k - 1 := by
  obtain ⟨C, linear⟩ := sparse.linear_size
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, pos⟩ :=
    ((large.eventually_ge_atTop (d + 1 : ℕ)).and (sparse.tendsto_N.eventually_gt_atTop 0)).exists
  have := expansion_is_nearly_optimal (S n) k (d + 1) α (sparse.arity n) hk pos (linear n).1 d.succ_pos
    fun T small => expands n T (small.trans hn)
  push_cast at this
  linarith

end DualDistance
