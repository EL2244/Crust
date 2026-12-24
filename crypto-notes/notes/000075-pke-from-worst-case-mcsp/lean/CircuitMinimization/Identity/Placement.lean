import Foundations.Prob.Uniform

/-! # Placing a circuit in the grid

If the nodes of a graph of small degree are thrown into cells at random, then all pairs of cells are joined by almost the same number of
edges. The proof counts the pairs of edges that join the same cells. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

variable {Node Edge Cell : Type} [Fintype Node] [Fintype Edge] [Fintype Cell] [AddCommGroup Cell]

/-- Two edges without a common node join independent pairs of cells. -/
theorem pr_same_cells {a b a' b' : Node} (ab : a ≠ b) (aa' : a' ≠ a) (ab' : b' ≠ a) (ba' : a' ≠ b) (bb' : b' ≠ b) :
    ((unif (Node → Cell)).pr fun p => (p a, p b) = (p a', p b')) = 1 / Fintype.card (Cell × Cell) := by
  let gap : (Node → Cell) →+ Cell × Cell := AddMonoidHom.mk' (fun p => (p a, p b) - (p a', p b')) fun p p' =>
    add_sub_add_comm (p a, p b) (p' a, p' b) (p a', p b') (p' a', p' b')
  have onto : Function.Surjective gap := fun z => ⟨fun x => if x = a then z.1 else if x = b then z.2 else 0, by
    show ((_, _) : Cell × Cell) - (_, _) = z
    simp only [ite_eq_right ab.symm, ite_eq_right aa', ite_eq_right ab', ite_eq_right ba', ite_eq_right bb', ite_true]
    exact sub_zero z⟩
  rw [← pr_eq_of_unif (law_of_surjective gap onto) 0]
  exact congrArg _ (funext fun p => propext sub_eq_zero.symm)

/-- If items collide little more often than they must, then no bin is much fuller than the average. -/
theorem load_le_of_collisions {Bin : Type} [Fintype Bin] [DecidableEq Bin] (bin : Edge → Bin) {excess : ℝ}
    (rare : ∑ e', (#{e | bin e = bin e'} : ℝ) ≤ (Fintype.card Edge : ℝ) ^ 2 / Fintype.card Bin + excess)
    (z : Bin) : #{e | bin e = z} ≤ (Fintype.card Edge : ℝ) / Fintype.card Bin + √excess := by
  have : Nonempty Bin := ⟨z⟩
  have pos : (0 : ℝ) < Fintype.card Bin := Nat.cast_pos.2 Fintype.card_pos
  let load (z : Bin) : ℝ := #{e | bin e = z}
  have weigh (f : Bin → ℝ) : ∑ z, load z * f z = ∑ e, f (bin e) := by
    rw [← sum_fiberwise_of_maps_to' (t := univ) (fun e _ => mem_univ (bin e)) f]
    exact sum_congr rfl fun z _ => by rw [sum_const, nsmul_eq_mul]
  obtain ⟨mean, total⟩ : ∃ mean : ℝ, (Fintype.card Edge : ℝ) = mean * Fintype.card Bin := ⟨_, (div_mul_cancel₀ _ pos.ne').symm⟩
  have variance : ∑ z, (load z - mean) ^ 2 ≤ excess := by
    have expand (z) : (load z - mean) ^ 2 = load z * (load z - 2 * mean) + mean ^ 2 := by ring
    simp only [expand, sum_add_distrib]
    rw [weigh, sum_sub_distrib]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [total] at rare ⊢
    rw [show (mean * Fintype.card Bin) ^ 2 = mean ^ 2 * Fintype.card Bin * Fintype.card Bin by ring,
      mul_div_cancel_right₀ _ pos.ne'] at rare
    have rare : ∑ e, load (bin e) ≤ _ := rare
    linarith
  have := Real.le_sqrt_of_sq_le ((single_le_sum (fun z _ => sq_nonneg (load z - mean)) (mem_univ z)).trans variance)
  rw [total, mul_div_cancel_right₀ _ pos.ne']
  show load z ≤ _
  linarith

/-- **Lemma 10.4.** A directed multigraph without loops, with E edges and degree at most Δ, can be placed so that at most
E / |Cell|² + √(2 Δ E) edges lead from any one cell to any other. -/
theorem exists_even_placement [DecidableEq Node] [DecidableEq Cell] (source target : Edge → Node) {Δ : ℕ}
    (loopless : ∀ e, source e ≠ target e) (degree : ∀ a, #{e | source e = a ∨ target e = a} ≤ Δ) :
    ∃ place : Node → Cell, ∀ cells : Cell × Cell, #{e | (place (source e), place (target e)) = cells} ≤
      (Fintype.card Edge : ℝ) / Fintype.card (Cell × Cell) + √(2 * Δ * Fintype.card Edge) := by
  let bin (p : Node → Cell) (e : Edge) : Cell × Cell := (p (source e), p (target e))
  have partners (e' : Edge) : ((unif (Node → Cell)).ex fun p => (#{e | bin p e = bin p e'} : ℝ)) ≤
      (Fintype.card Edge : ℝ) / Fintype.card (Cell × Cell) + 2 * Δ := by
    let near : Finset Edge := (univ.filter fun e => source e = source e' ∨ target e = source e') ∪
      univ.filter fun e => source e = target e' ∨ target e = target e'
    have few : (#near : ℝ) ≤ 2 * Δ := by
      have : #near ≤ 2 * Δ := (card_union_le _ _).trans (two_mul Δ ▸ Nat.add_le_add (degree _) (degree _))
      exact_mod_cast this
    have each (e : Edge) : ((unif (Node → Cell)).pr fun p => bin p e = bin p e') ≤
        1 / Fintype.card (Cell × Cell) + if e ∈ near then 1 else 0 := by
      split_ifs with close
      · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_left (by positivity))
      · simp only [near, mem_union, mem_filter, mem_univ, true_and, not_or] at close
        rw [add_zero]
        exact (pr_same_cells (loopless e) (Ne.symm close.1.1) (Ne.symm close.2.1) (Ne.symm close.1.2) (Ne.symm close.2.2)).le
    simp only [natCast_card_filter]
    rw [Law.ex_sum]
    refine (sum_le_sum fun e _ => (Law.pr_eq _ _).ge.trans (each e)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    exact add_le_add le_rfl (le_trans (by simp) few)
  obtain ⟨place, lucky⟩ := (unif (Node → Cell)).exists_le_ex fun p => ∑ e', (#{e | bin p e = bin p e'} : ℝ)
  refine ⟨place, load_le_of_collisions (bin place) (lucky.trans ?_)⟩
  rw [Law.ex_sum]
  refine (sum_le_sum fun e' _ => partners e').trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end CircuitMinimization.Identity
