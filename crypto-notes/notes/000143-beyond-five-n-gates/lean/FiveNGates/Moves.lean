import FiveNGates.Moves.RollUp

/-!
# Choosing the regions (Lemma 9.6)

The lemma is stated in `Moves/Statement`. The moves are made on the tree, where each of them gains at least two
(`Moves/Picture`) and where they are rare (`Moves/OnTree`). The proof of the transfer lemma carries the regions back to
the graph (`Moves/RollUp`). It remains to sum the gain over one lift of each vertex.
-/

noncomputable section

namespace FiveNGates

open Finset MeasureTheory
open Bisection hiding Vertex

/-- The probability that party `ς` moves the star at a vertex of this kind, if its neighbors are of the opposite
kind. -/
def Kind.centerRate (ς : Bool) (κ : Kind) : ℝ := ind (κ ≠ .other) * starRate (κ.opposite.movedColor ς)

namespace RandomPicture

variable {V E : Type} {G : Multigraph V E} {r : ℕ} (Q : RandomPicture r) (kind : V → Kind) (ς : Bool)

/-- A star is moved equally often at all lifts of its center. The neighbors of the center are all of the opposite kind,
unless one of the three edges says otherwise. -/
theorem exists_star : ∃ star : V → ℝ, ∀ (π : Cover G) v,
    prob (fun Z => (Q.of Z).MovedStar (kind ∘ π.vertex) ς v) = star (π.vertex v) ∧
    (∑ i, ind (kind (π.vertex (v.step i)) = (kind (π.vertex v)).opposite) - 2) * (kind (π.vertex v)).centerRate ς ≤
      star (π.vertex v) := by
  refine ⟨fun w => ind (∀ h, endpoint G h = w → kind (endpoint G h.swap) = (kind w).opposite) * (kind w).centerRate ς,
    fun π v => ?_⟩
  simp only [← π.exists_half_iff, forall_exists_index, forall_apply_eq_imp_iff, ← π.vertex_step]
  constructor
  · simp only [Q.prob_movedStar, Kind.centerRate, adj_iff_step, forall_exists_index, forall_eq_apply_imp_iff, ind_and,
      Function.comp_apply]
    ring
  · have all (P : Fin 3 → Prop) : ∑ i, ind (P i) - 2 ≤ ind (∀ i, P i) := by
      by_cases h₀ : P 0 <;> by_cases h₁ : P 1 <;> by_cases h₂ : P 2 <;>
        norm_num [Fin.sum_univ_three, Fin.forall_fin_succ, h₀, h₁, h₂]
    exact mul_le_mul_of_nonneg_right (all _) (mul_nonneg (ind_nonneg _) (starRate_nonneg _))

/-- **Step 3.** The total gain is at least twice the expected number of moves. An edge with two ends of one kind spoils
two stars but offers a pair. Since `s* = s₊ + s₋` and the graph is cubic, the numbers of such edges drop out. -/
theorem le_total_gain [Fintype V] [Fintype E] (cubic : G.IsRegularOfDegree 3) {p : V → ℝ} {gain : E ⊕ E → ℝ}
    (holds : ∀ (π : Cover G) v, p (π.vertex v) = Q.holds (kind ∘ π.vertex) ς v)
    (gains : ∀ (π : Cover G) v i, gain (π.half v i) = Q.gain (kind ∘ π.vertex) ς v (v.step i)) :
    (3 * starRate (!ς) - starRate ς) * ∑ v, ind (kind v = .xor) +
      (3 * starRate ς - starRate (!ς)) * ∑ v, ind (kind v = .fork) -
      pairRate * ∑ e, ind (kind (G.tail e) = .other ↔ kind (G.head e) ≠ .other) ≤
        ∑ v, (kind v).sign * (p v - Q.ρ ς) + ∑ e, (gain (.inl e) + gain (.inr e)) := by
  obtain ⟨star, stars⟩ := Q.exists_star (G := G) kind ς
  -- We spread the inequality at each vertex over its half-edges. This is the share of the half-edge from `w` towards
  -- `w'`, apart from its gain.
  let share (w w' : V) := (kind w).sign * (p w - Q.ρ ς) / 3 - ind (kind w ≠ .other ∧ kind w' = kind w) * pairRate +
    (star w - star w') - 2 * (ind (kind w' = (kind w).opposite) - 2 / 3) * (kind w).centerRate ς
  have total := sum_half_nonneg cubic (φ := fun h => share (endpoint G h) (endpoint G h.swap) + gain h) fun π v => by
    have here := Q.le_vertexGain (kind ∘ π.vertex) ς v
    have center := (stars π v).2
    simp only [(stars π _).1, Q.prob_movedPair _ ς (v.adj_step _), ← holds, ← gains, Fin.sum_univ_three,
      Function.comp_apply] at here center
    simp only [share, π.endpoint_half, ← π.vertex_step, Fin.sum_univ_three]
    linarith
  -- The claim is a sum over the edges too, and the two sums agree edge by edge.
  have by_edges (φ : V → ℝ) : ∑ v, φ v = ∑ e, (φ (G.tail e) + φ (G.head e)) / 3 := by
    rw [← sum_div, ← G.sum_degree_mul, sum_div]
    exact sum_congr rfl fun v _ => by rw [cubic v]; push_cast; ring
  refine sub_nonneg.1 (total.trans_eq ?_)
  simp only [by_edges, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have pairs : pairRate = starRate ς + starRate (!ς) := by cases ς <;> norm_num [pairRate, starRate]
  simp only [share, endpoint, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr, pairs]
  cases kind (G.tail e) <;> cases kind (G.head e) <;> simp [Kind.centerRate, Kind.opposite, Kind.movedColor] <;> ring

/-- **Lemma 9.6.** -/
theorem hasMovedRegions (Q : RandomPicture r) : HasMovedRegions (3 * 2 ^ r) := by
  intro V E _ _ G cubic kind
  obtain ⟨X, disjoint, holds, sends⟩ := Q.exists_regions kind cubic
  refine ⟨X, disjoint, fun ς => ?_⟩
  obtain ⟨gain, gains⟩ := Q.exists_gain kind ς cubic
  let c (e : E) := cutRate - (gain (.inl e) + gain (.inr e))
  -- Parts (a) and (b) are read off at a lift of the edge or the vertex.
  have lift (e : E) : ∃ (π : Cover G) (u v : Node),
      tree.Adj u v ∧ G.tail e = π.vertex u ∧ G.head e = π.vertex v ∧ c e = Q.cut (kind ∘ π.vertex) ς u v := by
    obtain ⟨π, u, i, h⟩ := exists_half cubic (.inl e)
    refine ⟨π, u, u.step i, u.adj_step i, by rw [← π.endpoint_half u i, h]; rfl, by rw [π.vertex_step, h]; rfl, ?_⟩
    have back := gains π (u.step i) i
    rw [π.half_step, u.step_step] at back
    rw [cut, ← gains, ← back, h]
    rfl
  refine ⟨Q.ρ ς, c, {
    le_rho := Q.le_rho ς
    sends_le := fun e => ?sends
    le_holds := fun w => ?holds
    holds_other := fun w => ?other
    le_cut := fun e => ?cut
    le_charge := fun e => ?charge
    gain := by simpa only [c, sub_sub_cancel] using Q.le_total_gain kind ς cubic (holds ς) gains }⟩
  case sends =>
    obtain ⟨π, u, v, adj, tail, head, cut⟩ := lift e
    rw [RandomRegions.charge, tail, head, cut, holds, holds]
    exact sends ς π u v adj
  case holds =>
    obtain ⟨π, rfl⟩ := exists_cover cubic w
    exact holds ς π root ▸ Q.le_holds _ ς root
  case other =>
    obtain ⟨π, rfl⟩ := exists_cover cubic w
    exact fun other => (holds ς π root).trans (Q.holds_of_other _ ς other)
  case cut =>
    obtain ⟨π, u, v, adj, -, -, cut⟩ := lift e
    exact cut ▸ Q.le_cut _ ς adj
  case charge =>
    obtain ⟨π, u, v, adj, tail, head, cut⟩ := lift e
    rw [RandomRegions.charge, tail, head, cut, holds, holds]
    exact Q.le_charge (kind ∘ π.vertex) ς adj

end RandomPicture

end FiveNGates
