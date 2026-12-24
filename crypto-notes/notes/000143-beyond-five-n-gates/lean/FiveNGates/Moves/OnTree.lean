import FiveNGates.Background.Means
import FiveNGates.Moves.RandomPicture

/-!
# The moves on the tree, in expectation (Lemma 9.6, Steps 2 and 3)

Parts (a) and (c) of the lemma come from taking expectations in the relations that hold in each picture. Part (b) holds
because moves are rare, so that they cannot lower by much the probability that a vertex is held or that an edge is cut.
-/

noncomputable section

namespace FiveNGates.RandomPicture

open Finset MeasureTheory
open Bisection hiding Vertex

variable {r : ℕ} (Q : RandomPicture r) (kind : Node → Kind) (ς : Bool) {u v : Node}

/-- The probability `p_v` that the party holds `v`. -/
def holds (v : Node) : ℝ := prob fun Z => (Q.of Z).Holds kind ς v

/-- By how much the moves of `v` lower the probability that the edge to `u` is cut. -/
def gain (v u : Node) : ℝ := prob (fun Z => (Q.of Z).Heals kind ς v u) - prob fun Z => (Q.of Z).Breaks kind ς v u

/-- The number `c_e`: a bound on the probability that the edge `uv` is cut after the moves. -/
def cut (u v : Node) : ℝ := cutRate - (Q.gain kind ς u v + Q.gain kind ς v u)

/-- The number `P_uv` that is charged for a wire from `u` to `v`. -/
def charge (u v : Node) : ℝ := (Q.cut kind ς u v + Q.holds kind ς u - Q.holds kind ς v) / 2

variable {kind} in
/-- An automorphism that respects the kinds respects the gains. -/
theorem gain_shift {kind' : Node → Kind} {γ : tree ≃g tree} (keeps : ∀ u, kind' (γ u) = kind u) (v u : Node) :
    Q.gain kind ς v u = Q.gain kind' ς (γ v) (γ u) := by
  rw [gain, ← prob_shift γ (Q.measurable_heals _ ς v u), ← prob_shift γ (Q.measurable_breaks _ ς v u)]
  simp only [gain, Picture.Heals, Picture.Breaks, Q.moved_shift ς keeps, Q.color_shift]

theorem holds_of_other (h : kind v = .other) : Q.holds kind ς v = Q.ρ ς := by
  simp only [holds, Picture.holds_of_other h, Q.prob_color]

theorem gain_of_other (h : kind v = .other) : Q.gain kind ς v u = 0 := by
  have (p : Picture) : ¬p.Moved kind ς v := fun moved => moved.kind_ne h
  simp [gain, Picture.Heals, Picture.Breaks, this]

/-! ## Taking expectations -/

theorem hasMean_holds (v : Node) : HasMean (gaussians _) (fun Z => ind ((Q.of Z).Holds kind ς v)) (Q.holds kind ς v) :=
  .event (Q.measurable_holds kind ς v)

theorem hasMean_gain (v u : Node) : HasMean (gaussians _) (fun Z => (Q.of Z).gain kind ς v u) (Q.gain kind ς v u) :=
  .sub (.event (Q.measurable_heals kind ς v u)) (.event (Q.measurable_breaks kind ς v u))

theorem hasMean_change (v : Node) : HasMean (gaussians _)
    (fun Z => ind ((Q.of Z).Holds kind ς v) - ind ((Q.of Z).color v = ς)) (Q.holds kind ς v - Q.ρ ς) :=
  Q.prob_color v ς ▸ .sub (Q.hasMean_holds kind ς v) (.event (Q.measurable_is v ς))

/-- **Part (a)** on the tree. -/
theorem prob_sends_le (adj : tree.Adj u v) :
    prob (fun Z => (Q.of Z).Holds kind ς u ∧ ¬(Q.of Z).Holds kind ς v) ≤ Q.charge kind ς u v := by
  have sends := HasMean.event (P := gaussians _) ((Q.measurable_holds kind ς u).and (Q.measurable_holds kind ς v).not)
  have edge := HasMean.event (Q.measurable_same u v).not |>.sub (Q.hasMean_gain kind ς u v)
    |>.sub (Q.hasMean_gain kind ς v u) |>.add (Q.hasMean_holds kind ς u) |>.sub (Q.hasMean_holds kind ς v)
  have := sends.mul.le edge fun Z => ((Q.of Z).cut_eq kind ς adj).le
  rw [charge, cut]
  linarith [Q.prob_cut u v adj]

/-- **Part (c)** at one vertex of the tree. -/
theorem le_vertexGain (v : Node) :
    ∑ i, (prob (fun Z => (Q.of Z).MovedPair kind ς v (v.step i)) + prob fun Z => (Q.of Z).MovedStar kind ς (v.step i)) -
      prob (fun Z => (Q.of Z).MovedStar kind ς v) ≤
        (kind v).sign * (Q.holds kind ς v - Q.ρ ς) + ∑ i, Q.gain kind ς v (v.step i) :=
  have pair (u) := HasMean.event (P := gaussians _) (Q.measurable_movedPair kind ς v u)
  have star (u) := HasMean.event (P := gaussians _) (Q.measurable_movedStar kind ς u)
  HasMean.le (.sub (.sum fun _ => .add (pair _) (star _)) (star v))
    (.add (Q.hasMean_change kind ς v).mul (.sum fun _ => Q.hasMean_gain kind ς v _))
    fun Z => (Q.of Z).le_vertexGain kind ς v

/-! ## Moves are rare (Step 2) -/

theorem prob_movedPair (adj : tree.Adj v u) :
    prob (fun Z => (Q.of Z).MovedPair kind ς v u) = ind (kind v ≠ .other ∧ kind u = kind v) * pairRate :=
  (prob_const_and ..).trans (congrArg _ (Q.prob_pair u v _ adj.symm))

theorem prob_movedStar (v : Node) : prob (fun Z => (Q.of Z).MovedStar kind ς v) =
    ind (kind v ≠ .other ∧ ∀ u, tree.Adj v u → kind u = (kind v).opposite) *
      starRate ((kind v).opposite.movedColor ς) :=
  (prob_const_and ..).trans (congrArg _ (Q.prob_star v _))

/-- An edge lies in a moved cluster with probability at most `s*`. If its ends are of one kind, the cluster is a pair,
and otherwise it is one of two stars, which have different colors. -/
theorem prob_edge_moved_le (adj : tree.Adj v u) :
    prob (fun Z => (Q.of Z).MovedWith kind ς v u) + prob (fun Z => (Q.of Z).MovedStar kind ς v) ≤ pairRate := by
  have star {v u} (adj : tree.Adj v u) : prob (fun Z => (Q.of Z).MovedStar kind ς v) ≤
      ind (kind v ≠ .other ∧ kind u = (kind v).opposite) * starRate ((kind v).opposite.movedColor ς) := by
    rw [Q.prob_movedStar]
    exact mul_le_mul_of_nonneg_right (ind_mono (.imp_right (· u adj))) (starRate_nonneg _)
  have either := (prob_le_add fun _ => id).trans (add_le_add (Q.prob_movedPair kind ς adj).le (star adj.symm))
  refine (add_le_add either (star adj)).trans ?_
  cases kind v <;> cases kind u <;> cases ς <;> simp [Kind.opposite, Kind.movedColor] <;> norm_num [starRate, pairRate]

/-- So a vertex is moved with probability at most `3 s*`. -/
theorem prob_moved_le (v : Node) : prob (fun Z => (Q.of Z).Moved kind ς v) ≤ 3 * pairRate := calc
  _ ≤ prob fun Z => ∃ i, (Q.of Z).MovedWith kind ς v (v.step i) ∨ (Q.of Z).MovedStar kind ς v := by
    refine measureReal_mono ?_
    rintro Z (star | ⟨u, adj, h⟩)
    · exact ⟨0, .inr star⟩
    · obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
      exact ⟨i, .inl h⟩
  _ ≤ ∑ _i : Fin 3, pairRate := (measureReal_exists_le _).trans <| sum_le_sum fun i _ =>
    (prob_le_add fun _ => id).trans (Q.prob_edge_moved_le kind ς (v.adj_step i))
  _ = 3 * pairRate := by simp

/-- A vertex that is moved with one neighbor has the other color at just one of its other two neighbors. A reflection of
the tree shows that this is each of them half the time. -/
theorem prob_movedWith_and_cut_le (v : Node) {i j : Fin 3} (ne : j ≠ i) :
    prob (fun Z => (Q.of Z).MovedWith kind ς v (v.step j) ∧ (Q.of Z).color (v.step i) ≠ (Q.of Z).color v) ≤
      pairRate / 2 := by
  let A (i : Fin 3) (Z) := (Q.of Z).MovedWith kind ς v (v.step j) ∧ (Q.of Z).color (v.step i) ≠ (Q.of Z).color v
  have measurable (i) : Measurable (A i) := .and (Q.measurable_movedWith ..) (Q.measurable_same ..).not
  obtain ⟨k, hj, hi⟩ := (by decide : ∀ i j : Fin 3, ∃ k, j ≠ k ∧ i ≠ k) i j
  have mirror : prob (A i) = prob (A k) := by
    obtain ⟨γ, fixed, step⟩ := exists_automorphism v v (Equiv.swap i k)
    rw [← prob_shift γ (measurable i)]
    simp only [A, Picture.MovedWith, Picture.MovedPair, Picture.MovedStar, Q.selected_shift, Q.color_shift,
      image_starAt, Set.image_pair, step, fixed, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ne hj]
  have not_both : Disjoint {Z | A i Z} {Z | A k Z} := Set.disjoint_left.2 fun Z h h' =>
    hi (v.step_injective ((h.1.boundary (v.adj_step j)).2.unique ⟨v.adj_step i, h.2⟩ ⟨v.adj_step k, h'.2⟩))
  have sum : prob (A i) + prob (A k) ≤ prob fun Z => (Q.of Z).MovedWith kind ς v (v.step j) :=
    (measureReal_union not_both (measurable k).setOf).symm.trans_le
      (measureReal_mono fun Z h => h.elim And.left And.left)
  have : 0 ≤ prob fun Z => (Q.of Z).MovedStar kind ς v := measureReal_nonneg
  show prob (A i) ≤ _
  linarith [Q.prob_edge_moved_le kind ς (v.adj_step j)]

/-- So the moves of `v` heal a given edge with probability at most `s*`. -/
theorem prob_heals_le (adj : tree.Adj v u) : prob (fun Z => (Q.of Z).Heals kind ς v u) ≤ pairRate := by
  obtain ⟨i, rfl⟩ := adj_iff_step.1 adj
  have half (j) := Q.prob_movedWith_and_cut_le kind ς v (i := i) (j := j)
  refine (prob_le_add ?_).trans ((add_le_add (half (i + 1) (by omega)) (half (i + 2) (by omega))).trans (by simp))
  rintro Z ⟨star | ⟨u, adj', h⟩, differ⟩
  · exact (differ (of_star ((Q.of Z).isCluster _ star.2.1) adj).1.symm).elim
  · obtain ⟨j, rfl⟩ := adj_iff_step.1 adj'
    obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by omega
    exacts [(differ (h.boundary adj').1).elim, .inl ⟨h, differ⟩, .inr ⟨h, differ⟩]

theorem gain_le (adj : tree.Adj v u) : Q.gain kind ς v u ≤ pairRate :=
  (sub_le_self _ measureReal_nonneg).trans (Q.prob_heals_le kind ς adj)

/-- Next to a vertex that is never moved, every move heals or breaks the edge. -/
theorem abs_change_le (adj : tree.Adj v u) (other : kind u = .other) :
    |Q.holds kind ς v - Q.ρ ς| ≤ 2 * pairRate - Q.gain kind ς v u := by
  have signed (s : ℝ) (hs : s = 1 ∨ s = -1) :
      s * (Q.holds kind ς v - Q.ρ ς) + Q.gain kind ς v u ≤ 2 * prob fun Z => (Q.of Z).Heals kind ς v u := by
    refine ((Q.hasMean_change kind ς v).mul.add (Q.hasMean_gain kind ς v u)).le
      (HasMean.event (Q.measurable_heals kind ς v u)).mul fun Z => ?_
    have fixed : ¬(Q.of Z).Moved kind ς u := fun moved => moved.kind_ne other
    by_cases moved : (Q.of Z).Moved kind ς v <;> by_cases same : (Q.of Z).color u = (Q.of Z).color v <;>
      simp [Picture.gain, Picture.Holds, Picture.Heals, Picture.Breaks, fixed, moved, same, ind_not] <;>
      obtain rfl | rfl := hs <;> linarith [ind_nonneg ((Q.of Z).color v = ς), ind_le_one ((Q.of Z).color v = ς)]
  have := Q.prob_heals_le kind ς adj
  exact abs_le.2 ⟨by linarith [signed (-1) (.inr rfl)], by linarith [signed 1 (.inl rfl)]⟩

theorem sendRate_eq : sendRate = cutRate / 2 - pairRate := by norm_num [sendRate, cutRate, pairRate]

/-- **Part (b)** for a vertex. -/
theorem le_holds (v : Node) : Q.ρ ς - 3 * pairRate ≤ Q.holds kind ς v := by
  have : prob (fun Z => (Q.of Z).color v = ς) ≤ Q.holds kind ς v + prob fun Z => (Q.of Z).Moved kind ς v :=
    prob_le_add fun Z color => (em _).symm.imp_left (iff_of_true color)
  linarith [Q.prob_color v ς, Q.prob_moved_le kind ς v]

/-- **Part (b)** for an edge. -/
theorem le_cut (adj : tree.Adj u v) : 2 * sendRate ≤ Q.cut kind ς u v := by
  rw [cut, sendRate_eq]
  linarith [Q.gain_le kind ς adj, Q.gain_le kind ς adj.symm]

/-- **Part (b)** for an edge at a vertex that is never moved, such as an AND gate. -/
theorem le_charge (adj : tree.Adj u v) (other : kind u = .other ∨ kind v = .other) :
    sendRate ≤ Q.charge kind ς u v := by
  rw [charge, cut, sendRate_eq]
  obtain other | other := other <;> rw [Q.gain_of_other kind ς other, Q.holds_of_other kind ς other]
  · linarith [(abs_le.1 (Q.abs_change_le kind ς adj.symm other)).2]
  · linarith [(abs_le.1 (Q.abs_change_le kind ς adj other)).1]

end FiveNGates.RandomPicture
