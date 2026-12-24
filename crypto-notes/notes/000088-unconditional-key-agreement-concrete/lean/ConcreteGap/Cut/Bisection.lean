import ConcreteGap.Cut.Defs
import Shared.Probability.Concentration.SubGaussian
import Shared.LinearAlgebra.Estimates
import Shared.Algebra.Graphs.Multigraph

/-!
# Bisections with explicit error terms

A random cut takes `c N` edges on average, and its sides differ from one half by about `√(Λ N) / 2` vertices. These can be moved
across at the price of one edge each.
-/

namespace ConcreteGap
open Finset Real

/-- A bound on the moment generating function bounds the second moment. -/
theorem ex_sq_le_of_ex_exp_le {α : Type} {μ : Law α} {X : α → ℝ} {v : ℝ} (v0 : 0 ≤ v)
    (h : ∀ s, (μ.ex fun a => exp (s * X a)) ≤ exp (v * s ^ 2 / 2)) : (μ.ex fun a => X a ^ 2) ≤ v := by
  by_contra! large
  generalize second : (μ.ex fun a => X a ^ 2) = m at large
  have m0 : 0 < m := v0.trans_lt large
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = (m - v) / m ^ 2 := ⟨_, sq_sqrt (div_nonneg (by linarith) (sq_nonneg m))⟩
  have s0 : 0 < s ^ 2 := hs ▸ div_pos (by linarith) (by positivity)
  have lower := μ.ex_mono fun a => show 2 + s ^ 2 * X a ^ 2 ≤ exp (s * X a) + exp (-s * X a) by
    have := one_add_sq_div_two_le_cosh (s * X a)
    rw [cosh_eq, ← neg_mul] at this
    linarith
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, second] at lower
  have both : 1 + s ^ 2 * m / 2 ≤ exp (v * s ^ 2 / 2) := by linarith [h s, neg_sq s ▸ h (-s)]
  have logarithm := (sub_sq_div_two_le_log_one_add (by positivity)).trans ((log_le_iff_le_exp (by positivity)).2 both)
  rw [eq_div_iff (by positivity)] at hs
  nlinarith [mul_pos s0 (sub_pos.2 large), congrArg (s ^ 2 * ·) hs]

namespace CubicGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : CubicGraph V)

/-- The edges that leave `W`, each given by its half inside `W`. -/
def leaving (W : Finset V) : Finset (V × Fin 3) := {h | h.1 ∈ W ∧ (G.mate h).1 ∉ W}

theorem card_leaving_compl (W : Finset V) : #(G.leaving Wᶜ) = #(G.leaving W) :=
  card_nbij' G.mate G.mate (fun h => by simp [leaving, G.mate_mate, and_comm]) (fun h => by simp [leaving, G.mate_mate, and_comm])
    (fun h _ => G.mate_mate h) fun h _ => G.mate_mate h

/-- Adding a neighbor costs at most one edge, and if there is none, any vertex costs at most three. -/
theorem exists_insert {W : Finset V} (room : #W < Fintype.card V) :
    ∃ v ∉ W, #(G.leaving (insert v W)) ≤ max #(G.leaving W) 2 + 1 := by
  rcases (G.leaving W).eq_empty_or_nonempty with empty | ⟨h, mem⟩
  · obtain ⟨v, new⟩ : ∃ v, v ∉ W := not_forall.1 fun all => room.ne (by rw [eq_univ_of_forall all, card_univ])
    refine ⟨v, new, (card_le_card (t := {v} ×ˢ univ) fun e he => ?_).trans (by simp)⟩
    have := eq_empty_iff_forall_notMem.1 empty e
    simp only [leaving, mem_filter, mem_univ, true_and, mem_insert, mem_product, mem_singleton, and_true] at he this ⊢
    tauto
  · obtain ⟨inside, outside⟩ := (mem_filter.1 mem).2
    refine ⟨_, outside, (card_le_card (t := (G.leaving W).erase h ∪ ({(G.mate h).1} ×ˢ univ).erase (G.mate h))
      fun e he => ?_).trans ((card_union_le _ _).trans ?_)⟩
    · have := G.mate_mate h
      simp only [leaving, mem_filter, mem_univ, true_and, mem_insert, mem_product, mem_singleton, and_true, mem_union,
        mem_erase] at he ⊢
      grind
    · have := card_pos.2 ⟨h, mem⟩
      rw [card_erase_of_mem mem, card_erase_of_mem (mem_product.2 ⟨mem_singleton_self _, mem_univ _⟩), card_product,
        card_singleton, card_univ, Fintype.card_fin]
      omega

/-- **Rebalancing.** A cut becomes a bisection at the price of one edge for each vertex that is moved, and two more. -/
theorem exists_balanced {n : ℕ} (even : Fintype.card V = 2 * n) (W : Finset V) :
    ∃ W' : Finset V, #W' = n ∧ (#(G.leaving W') : ℝ) ≤ #(G.leaving W) + |(#W : ℝ) - n| + 2 := by
  have grow (W : Finset V) (k : ℕ) (small : #W + k ≤ n) :
      ∃ W' : Finset V, #W' = #W + k ∧ #(G.leaving W') ≤ #(G.leaving W) + k + 2 := by
    induction k with
    | zero => exact ⟨W, rfl, by omega⟩
    | succ k ih =>
      obtain ⟨W', card, cut⟩ := ih (by omega)
      obtain ⟨v, new, step⟩ := G.exists_insert (W := W') (by omega)
      exact ⟨insert v W', by rw [card_insert_of_notMem new]; omega, by omega⟩
  have compl := card_compl W
  have := card_le_univ W
  rcases le_total #W n with small | large
  · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le small
    obtain ⟨W', card, cut⟩ := grow W k e.ge
    exact ⟨W', by omega, by rw [show |(#W : ℝ) - n| = k by simp [e]]; exact_mod_cast cut⟩
  · obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le large
    obtain ⟨W', card, cut⟩ := grow Wᶜ k (by omega)
    rw [card_leaving_compl] at cut
    exact ⟨W', by omega, by rw [show |(#W : ℝ) - n| = k by simp [e]]; exact_mod_cast cut⟩

/-- The vertices of the color `true`. -/
def side (x : V → FourColors) : Finset V := {v | (x v).1}

variable {G} {c Λ : ℝ} {μ : Law (V → FourColors)}

/-- On average at most `c N` edges leave a side, because one half of each such edge disagrees with its vertex. -/
theorem IsRandomCut.ex_leaving_le (cut : G.IsRandomCut c Λ μ) : (μ.ex fun x => #(G.leaving (side x))) ≤ c * Fintype.card V := by
  let disagree (x : V → FourColors) : Finset (V × Fin 3) := {h | (x h.1).2 h.2 ≠ (x h.1).1}
  refine (Law.ex_mono_support (ψ := fun x => #(disagree x)) _ fun x mem => Nat.cast_le.2 (card_le_card_of_surjOn
    (fun h => if (x h.1).1 then h else G.mate h) fun h leaves => ?_)).trans ?_
  · obtain ⟨inside, outside⟩ : (x h.1).1 ∧ (x (G.mate h).1).1 = false := by simpa [leaving, side] using leaves
    cases color : (x h.1).2 h.2
    · exact ⟨h, by simp [disagree, color, inside], ite_eq_left inside⟩
    · exact ⟨G.mate h, by simp [disagree, cut.consistent x mem h, color, outside], by simp [outside, G.mate_mate]⟩
  · rw [Law.ex_card_filter]
    exact (sum_le_sum fun (h : V × Fin 3) _ => cut.vertex_differs h.1 h.2).trans_eq (by simp; ring)

/-- The size of a side has mean `N / 2` by symmetry, and variance at most `Λ N / 4` by concentration. -/
theorem IsRandomCut.variance_side_le (cut : G.IsRandomCut c Λ μ) (Λ0 : 0 ≤ Λ) {n : ℕ} (even : Fintype.card V = 2 * n) :
    (μ.ex fun x => (#(side x) - n : ℝ) ^ 2) ≤ Λ * Fintype.card V / 4 := by
  have flip (x : V → FourColors) : side (fun v => (!(x v).1, fun i => !(x v).2 i)) = (side x)ᶜ := by ext; simp [side]
  have symmetric (f : ℝ → ℝ) : (μ.ex fun x => f (-(#(side x) - n))) = μ.ex fun x => f (#(side x) - n) := by
    conv_rhs => rw [← cut.symmetric, Law.ex_map]
    refine congrArg _ (funext fun x => congrArg f ?_)
    rw [flip, card_compl, Nat.cast_sub (card_le_univ _), even]; push_cast; ring
  have mean : (μ.ex fun x => #(side x)) = n := by
    have := symmetric id
    simp only [id, Law.ex_neg, Law.ex_sub, Law.ex_const] at this
    linarith
  have upper {s : ℝ} (s0 : 0 ≤ s) : (μ.ex fun x => exp (s * (#(side x) - n))) ≤ exp (Λ * Fintype.card V / 4 * s ^ 2 / 2) := by
    have := cut.concentrated (fun _ a => if a.1 then s else 0) (fun _ _ => 0) (fun _ => s) (fun _ => 0)
      (fun _ a b le => by have := Bool.le_iff_imp.1 le.1; dsimp only; split_ifs <;> simp_all) (fun _ => monotone_const)
      (fun _ a b => by split_ifs <;> linarith) fun _ _ _ => (sub_self _).le
    have count (x : V → FourColors) : ∑ v, ((if (x v).1 then s else 0) - 0) = s * #(side x) := by
      simp [← sum_filter, side, mul_comm]
    simp only [count, Law.ex_const_mul, mean, ← mul_sub] at this
    exact this.trans_eq (congrArg exp (by simp; ring))
  refine ex_sq_le_of_ex_exp_le (X := fun x => #(side x) - n) (by positivity) fun s => ?_
  rcases le_total 0 s with s0 | s0
  · exact upper s0
  · simpa only [← symmetric fun y => exp (s * y), neg_mul, mul_neg, neg_sq] using upper (neg_nonneg.2 s0)

end CubicGraph

open CubicGraph in
/-- **Every cubic multigraph on `N` vertices has a bisection with at most `c N + √(Λ N) / 2 + 2` edges.** -/
theorem RandomCuts.exists_bisection {c Λ : ℝ} (cuts : RandomCuts c Λ) (Λ0 : 0 ≤ Λ) {V : Type} [Fintype V] [DecidableEq V]
    (G : CubicGraph V) (even : Even (Fintype.card V)) :
    ∃ W : Finset V, 2 * #W = Fintype.card V ∧ #(G.leaving W) ≤ c * Fintype.card V + √(Λ * Fintype.card V) / 2 + 2 := by
  obtain ⟨n, even⟩ := even.two_dvd
  obtain ⟨μ, cut⟩ := cuts V G
  have balance : 2 * (μ.ex fun x => |(#(side x) : ℝ) - n|) ≤ √(Λ * Fintype.card V) := le_sqrt_of_sq_le (by
    have := μ.ex_sq_le fun x => |(#(side x) : ℝ) - n|
    simp only [sq_abs] at this
    linarith [cut.variance_side_le Λ0 even])
  obtain ⟨x, -, good⟩ := μ.exists_mem_ex_le fun x => -(#(G.leaving (side x)) + |(#(side x) : ℝ) - n|)
  obtain ⟨W, half, small⟩ := G.exists_balanced even (side x)
  rw [Law.ex_neg, Law.ex_add] at good
  exact ⟨W, by omega, by linarith [cut.ex_leaving_le]⟩

/-- A multigraph that is regular of degree three is a cubic graph, once the ends of edges at each vertex are numbered. -/
theorem exists_cubicGraph {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Multigraph V E}
    (cubic : G.IsRegularOfDegree 3) : ∃ H : CubicGraph V, ∀ W, #(G.cut W) ≤ #(H.leaving W) := by
  let vertex : E ⊕ E → V := Sum.elim G.tail G.head
  have three (v : V) : Fintype.card {d // vertex d = v} = 3 := by
    rw [← cubic v, G.degree_eq, Fintype.card_subtype]
    simp only [card_filter, Fintype.sum_sum_type]
    rfl
  obtain ⟨number, at_vertex⟩ : ∃ number : E ⊕ E ≃ V × Fin 3, ∀ d, (number d).1 = vertex d :=
    ⟨(Equiv.sigmaFiberEquiv vertex).symm.trans (Equiv.sigmaEquivProdOfEquiv fun v => Fintype.equivFinOfCardEq (three v)),
      fun _ => rfl⟩
  refine ⟨⟨fun h => number (number.symm h).swap, by simp⟩, fun W =>
    card_le_card_of_surjOn (fun h => (number.symm h).elim id id) fun e mem => ?_⟩
  have cut := G.mem_cut.1 mem
  by_cases inside : G.tail e ∈ W
  · exact ⟨number (.inl e), by simp [CubicGraph.leaving, at_vertex, vertex, inside, cut.1 inside], by simp⟩
  · exact ⟨number (.inr e), by simp [CubicGraph.leaving, at_vertex, vertex, inside, not_not.1 (mt cut.2 inside)], by simp⟩

/-- The same for the library's multigraphs, with the bound `c N + b √N` for any `b ≥ √Λ / 2 + 2`. -/
theorem RandomCuts.exists_small_bisection {c Λ b : ℝ} (cuts : RandomCuts c Λ) (Λ0 : 0 ≤ Λ) (two : 2 ≤ b)
    (large : Λ ≤ (2 * (b - 2)) ^ 2) {N M : ℕ} {G : Multigraph (Fin N) (Fin M)} (cubic : G.IsRegularOfDegree 3) :
    ∃ W : Finset (Fin N), 2 * #W = N ∧ #(G.cut W) ≤ c * N + b * √N := by
  rcases N.eq_zero_or_pos with rfl | pos
  · exact ⟨∅, rfl, by simp⟩
  have handshake : N * 3 = 2 * M := by simpa [cubic _] using G.sum_degrees_eq_twice_card_edges
  obtain ⟨H, same⟩ := exists_cubicGraph cubic
  obtain ⟨W, half, small⟩ := cuts.exists_bisection Λ0 H (by rw [Fintype.card_fin, Nat.even_iff]; omega)
  rw [Fintype.card_fin] at half small
  rw [sqrt_mul Λ0] at small
  refine ⟨W, half, (Nat.cast_le.2 (same W)).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right (sqrt_le_iff.2 ⟨by linarith, large⟩) (sqrt_nonneg N),
    one_le_sqrt.2 (Nat.one_le_cast.2 pos)]

end ConcreteGap
