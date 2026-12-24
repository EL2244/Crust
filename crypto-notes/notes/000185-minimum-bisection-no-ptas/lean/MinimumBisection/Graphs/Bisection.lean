import MinimumBisection.Graphs.Network
import MinimumBisection.Statements

/-!
# Minimum Bisection (Section 8.1)

A cheap bisection splits no clique. It must then separate the anchors and balance the variables, so it pays for the gadgets
of a balanced assignment, and those count the violated equations.
-/

noncomputable section

namespace MinimumBisection

open Complexity Constants Finset Node

variable {U J : Type} [Fintype U] [DecidableEq U] [Fintype J] (eqn : J → Σ n, Equation n U)

/-- The graph for Minimum Bisection has `B = k² |E|`, no new edges, and the isolated vertices. -/
abbrev bisectionNetwork : WeightedGraph (Node eqn) := network eqn (k ^ 2 * Fintype.card J) 0 1

/-- The threshold `b`. -/
def bisectionThreshold : ℕ := ⌊Fintype.card J * honestCost eqn⌋.toNat

variable {eqn} {B D : ℕ}

/-- A balanced assignment gives sides of equal weight. -/
theorem size_place {A : U → ZMod 2} (balanced : Balanced A) :
    (network eqn B D 1).size (place eqn A) 0 = (network eqn B D 1).size (place eqn A) 1 := by
  have bits : ∀ b : ZMod 2, (b + 1 = 0 ↔ b = 1) ∧ (b + 1 = 1 ↔ b = 0) := by decide
  have opposite (x) : place eqn A (isolated x) = place eqn A (aux x) + 1 := rfl
  have vars : #{u | place eqn A (var u) = 0} = #{u | place eqn A (var u) = 1} := balanced
  simp only [(place_anchored A).size_eq, opposite, bits, vars]
  ring

/-- Conversely, sides of equal weight separate the anchors and balance the variables, because all the other vertices
together weigh less than one variable. -/
theorem anchored_and_balanced [Nonempty U] (heavy : 2 * Fintype.card (Aux eqn) < B) {side : Node eqn → ZMod 2}
    (h0 : side (anchor 0) = 0) (equal : (network eqn B D 1).size side 0 = (network eqn B D 1).size side 1) :
    Anchored side ∧ Balanced fun u => side (var u) := by
  have vars := congrArg (· * B) (card_zeros_add_card_ones fun u => side (var u))
  have auxs := card_zeros_add_card_ones fun x => side (aux x)
  have others := card_zeros_add_card_ones fun x => side (isolated x)
  have anchors : B ≤ Fintype.card U * B := Nat.le_mul_of_pos_left B Fintype.card_pos
  simp only [add_mul] at vars
  have anchored : Anchored side := ⟨h0, F2.eq_one_of_ne_zero fun h1 => by
    simp only [size_network, h0, h1, ite_true, zero_ne_one, ite_false] at equal
    omega⟩
  simp only [anchored.size_eq] at equal
  have close {a b : ℕ} (h : a * B < b * B + B) : a ≤ b :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := B) (by rwa [Nat.succ_mul]))
  exact ⟨anchored, le_antisymm (close (by beta_reduce; omega)) (close (by beta_reduce; omega))⟩

namespace Encodes

variable [Nonempty J] {satisfiable : Prop} (h : Encodes (g / 2) (law eqn) satisfiable)
include h

theorem bisectionNetwork_fits : (bisectionNetwork eqn).Fits :=
  have := h.nonempty
  network_fits (fun j => (h.arity_eqn j).2.2.trans (le_trans (by decide) (Nat.le_mul_of_pos_right _ Fintype.card_pos)))
    (Nat.zero_le _)

omit [DecidableEq U] in
theorem le_threshold_iff (c : ℕ) : c ≤ bisectionThreshold eqn ↔ (c : ℝ) ≤ Fintype.card J * honestCost eqn := by
  have nonneg : 0 ≤ Fintype.card J * honestCost eqn := mul_nonneg (Nat.cast_nonneg _) (mod_cast h.honestCost_nonneg)
  rw [bisectionThreshold, Int.le_toNat (Int.floor_nonneg.2 nonneg), Int.le_floor, ← Rat.cast_le (K := ℝ)]
  simp

/-- **Completeness.** -/
theorem exists_small_bisection [Coded U] [Coded J] (sat : satisfiable) :
    ∃ S : (bisectionNetwork eqn).toGraph.Cut, S.IsBisection ∧ S.edges ≤ bisectionThreshold eqn := by
  obtain ⟨A, balanced, cheap⟩ := h.exists_cheap sat
  obtain ⟨S, realizes⟩ := h.bisectionNetwork_fits.exists_realizes (place eqn A)
  refine ⟨S, realizes.isBisection_iff.2 (size_place balanced), ?_⟩
  rwa [h.le_threshold_iff, realizes.edges, cut_place, mul_zero, zero_add]

/-- **Soundness.** Every bisection cuts `g / 4 = 2⁻⁶⁵` edges per equation more than the honest one. -/
theorem bisection_large [Coded U] [Coded J] (unsat : ¬satisfiable) {S : (bisectionNetwork eqn).toGraph.Cut}
    (bisection : S.IsBisection) : Fintype.card J * (honestCost eqn + g / 4 : ℝ) ≤ S.edges := by
  have := h.nonempty
  have one : 1 ≤ Fintype.card J := Fintype.card_pos
  rcases h.bisectionNetwork_fits.splits_or_realizes S (anchor 0) with ⟨c, two, split⟩ | ⟨side, h0, realizes⟩
  · have split := (le_weight le_rfl c two).trans split
    have large : Fintype.card J * (2 ^ 24 + 1) ≤ S.edges := by rw [k] at split; omega
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith [h.honestCost_lt, g_eq]) (Nat.cast_nonneg _))
      (show (Fintype.card J * (2 ^ 24 + 1) : ℝ) ≤ S.edges from mod_cast large)
  · have light := card_aux_le fun j => (h.arity_eqn j).2.2
    obtain ⟨anchored, balanced⟩ :=
      anchored_and_balanced (by rw [k] at light ⊢; omega) h0 (realizes.isBisection_iff.1 bisection)
    have pays : totalCost eqn (fun u => side (var u)) ≤ S.edges :=
      realizes.edges ▸ (Nat.le_add_left ..).trans anchored.le_cut
    simpa [balanced.mean_eq_zero] using (h.expensive unsat _).trans (Nat.cast_le.2 pays)

omit [DecidableEq U] in
/-- The factor is `2⁻⁶⁵` divided by the bound `2²⁴` on the cost of a gadget. -/
theorem factor_lt : (1 + 1 / 2 ^ 89 : ℝ) * bisectionThreshold eqn < Fintype.card J * (honestCost eqn + g / 4) := by
  rw [g_eq]
  linarith [(h.le_threshold_iff _).1 le_rfl,
    mul_lt_mul_of_pos_left h.honestCost_lt (Nat.cast_pos.2 (Fintype.card_pos (α := J)))]

end Encodes

/-- **Theorem 1.1,** from Proposition 7.2. -/
theorem bisectionIsHard_of_hardEquations (hard : HardEquations (g / 2)) : BisectionIsHard := by
  obtain ⟨m, _, hm, ⟨N, eqn, time, eq⟩, encodes⟩ := hard
  simp only [eq] at encodes
  have count := PTime.fintypeCard time.ptime.listed
  refine ⟨fun C => (bisectionNetwork (eqn C)).toGraph, fun C => bisectionThreshold (eqn C), ?graph, ?threshold,
    fun C => ⟨trivial, ?even, (encodes C).exists_small_bisection,
      fun unsat S bisection => (encodes C).factor_lt.trans_le ((encodes C).bisection_large unsat bisection)⟩⟩
  case graph => exact (ptime_network (.fin hm.ptime) time.ptime (.mulNat (.const _) count) (.const 0) 1).polyTime
  case threshold =>
    refine (((count.btime.natCastRat.mulRat (btime_honestCost time.ptime)).floorRat.toNat).ptime
      ((count.pbound.mul (.const (2 ^ 24))).of_le fun C => ?_)).polyTime
    exact_mod_cast (((encodes C).le_threshold_iff _).1 le_rfl).trans
      (mul_le_mul_of_nonneg_left (encodes C).honestCost_lt.le (Nat.cast_nonneg _))
  case even =>
    rw [WeightedGraph.toGraph_n, sum_weight]
    exact (((encodes C).even_card.mul_right _).mul_left 3).add (even_two.mul_left _)

end MinimumBisection
