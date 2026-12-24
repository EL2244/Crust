import MaxCutOneWay.Function.Hypergraph
import MerklePuzzles.Method.Resampling

/-!
# Retries (Section 4)

An inverter may always fail on the puzzle that we care about. A retry selects each vertex with probability `1 / m`,
keeps the edges between selected vertices, and redraws the others. It is *lucky* if it selects the `k` vertices of the
answer, which happens with probability `m ^ (-k)`. A lucky retry keeps so little else that it is almost as good as a
fresh puzzle.

The paper shows this with Shearer's inequality. Here the vertices get `m` random colours, and one colour is selected.
The lucky retries for different colours share no edge outside the answer, so they are independent puzzles, and Jensen's
inequality does the rest.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Real

variable {V : Type} [Finite V] [Nonempty V] {m : ℕ} [NeZero m]

/-- Suppose that for each `c`, the `m` functions `g c i` read disjoint parts of a table, and that each has mean at least
`p`. Then for almost every table their sum is large, on average over `c`. -/
theorem ex_exp_le_of_disjoint {Ω E : Type} [Finite E] (μ : Law Ω) (part : Ω → E → ZMod m)
    (g : Ω → ZMod m → (E → V) → ℝ) {p : ℝ} (nonneg : ∀ c i W, 0 ≤ g c i W) (le_one : ∀ c i W, g c i W ≤ 1)
    (reads : ∀ c i, DependsOn (g c i) {e | part c e = i})
    (mean : ∀ c i, p ≤ (unif (E → V)).ex (g c i)) :
    ((unif (E → V)).ex fun W => exp (-μ.ex fun c => ∑ i, g c i W)) ≤ exp (-(m * (p / 2))) := by
  have one (c : Ω) (i : ZMod m) : ((unif (E → V)).ex fun W => exp (-g c i W)) ≤ exp (-(p / 2)) := by
    refine (Law.ex_mono _ fun W => exp_neg_le_one_sub_half (nonneg c i W) (le_one c i W)).trans ?_
    rw [Law.ex_sub, Law.ex_const, Law.ex_div_const]
    linarith [mean c i, add_one_le_exp (-(p / 2))]
  calc _ ≤ (unif (E → V)).ex fun W => μ.ex fun c => ∏ i, exp (-g c i W) := Law.ex_mono _ fun W => by
        rw [← Law.ex_neg]
        exact (Law.jensen_exp _ _).trans_eq (by simp only [← Finset.sum_neg_distrib, exp_sum])
    _ = μ.ex fun c => ∏ i, (unif (E → V)).ex fun W => exp (-g c i W) := by
        rw [Law.ex_comm]
        exact Law.ex_congr _ fun c => ex_prod_colours (part c) (fun i W => exp (-g c i W))
          fun i W W' same => congrArg (exp <| -·) (reads c i same)
    _ ≤ exp (-(p / 2)) ^ m := Law.ex_le_const _ fun c =>
        (Finset.prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => (exp_pos _).le) fun i _ => one c i).trans_eq
          (by simp)
    _ = _ := by rw [← exp_nat_mul, mul_neg]

variable {k b : ℕ}

/-- Keep the labels of the edges between selected vertices, and take the others from `fresh`. -/
def keepBetween (selected : Fin k × Fin b → Bool) (W fresh : Labels k b V) : Labels k b V := fun e =>
  if selected ((nthPair e.1).1, e.2.1) ∧ selected ((nthPair e.1).2, e.2.2) then W e else fresh e

variable (m) in
/-- **A retry.** It selects the vertices that get the colour 0. -/
def retry (W : Labels k b V) : Law (Labels k b V) :=
  law fun c : (Fin k × Fin b → ZMod m) × Labels k b V => keepBetween (fun v => c.1 v = 0) W c.2

variable [Fact (2 ≤ k)] [NeZero b] (j : Clique k b) (a : Fin (k.choose 2) → V)

/-- The retry that selects the colour `i` and the vertices of `j`, on a table that has the labels `a` on `j`. -/
def luckyRetry (colour : Fin k × Fin b → ZMod m) (i : ZMod m) (W : Labels k b V) : Law (Labels k b V) :=
  law fun fresh => (cliques k b).plant j a (keepBetween (fun v => v.2 = j v.1 ∨ colour v = i) W fresh)

/-- An edge has the colour of an end that does not lie in `j`. -/
def edgeColour (colour : Fin k × Fin b → ZMod m) (e : Fin (k.choose 2) × Fin b × Fin b) : ZMod m :=
  if e.2.1 = j (nthPair e.1).1 then colour ((nthPair e.1).2, e.2.2) else colour ((nthPair e.1).1, e.2.1)

omit [NeZero m] in
/-- A lucky retry reads only the edges of its own colour. -/
theorem luckyRetry_congr {colour : Fin k × Fin b → ZMod m} {i : ZMod m} {W W' : Labels k b V}
    (same : ∀ e, edgeColour j colour e = i → W e = W' e) : luckyRetry j a colour i W = luckyRetry j a colour i W' := by
  refine law_congr fun fresh => funext fun e => ?_
  have := same e
  simp only [Hypergraph.plant, keepBetween, cliques, edgeColour, Prod.ext_iff, decide_eq_true_eq] at this ⊢
  grind

omit [NeZero m] in
/-- A lucky retry on a uniform table is a fresh puzzle. -/
theorem ex_luckyRetry (colour : Fin k × Fin b → ZMod m) (i : ZMod m) (success : Labels k b V → ℝ) :
    ((unif (Labels k b V)).ex fun W => (luckyRetry j a colour i W).ex success) =
      (unif (Labels k b V)).ex fun W => success ((cliques k b).plant j a W) := by
  let selected (v : Fin k × Fin b) : Bool := v.2 = j v.1 ∨ colour v = i
  conv_rhs => rw [← ex_unif_comp (law_piecewise (K := fun _ => V) fun e : Fin (k.choose 2) × Fin b × Fin b =>
    selected ((nthPair e.1).1, e.2.1) ∧ selected ((nthPair e.1).2, e.2.2)), ex_unif_pair, Law.ex_comm]
  rfl

/-- It makes no difference which colour is selected. -/
theorem ex_luckyRetry_colour (i : ZMod m) (W : Labels k b V) (success : Labels k b V → ℝ) :
    ((unif (Fin k × Fin b → ZMod m)).ex fun colour => (luckyRetry j a colour i W).ex success) =
      (unif (Fin k × Fin b → ZMod m)).ex fun colour => (luckyRetry j a colour 0 W).ex success := by
  rw [← ex_unif_comp (law_add_right fun _ : Fin k × Fin b => i)]
  exact Law.ex_congr _ fun colour => by simp only [luckyRetry, Pi.add_apply, add_eq_right]

/-- **A lucky retry is almost as good as a fresh puzzle,** for all but an exponentially small share of the tables. -/
theorem lucky_retry_is_fresh {success : Labels k b V → ℝ} (nonneg : ∀ W, 0 ≤ success W) (le_one : ∀ W, success W ≤ 1)
    {p : ℝ} (fresh : p ≤ (unif (Labels k b V)).ex fun W => success ((cliques k b).plant j a W)) :
    ((unif (Labels k b V)).ex fun W =>
      exp (-(m * (unif (Fin k × Fin b → ZMod m)).ex fun colour => (luckyRetry j a colour 0 W).ex success))) ≤
        exp (-(m * (p / 2))) := by
  have independent := ex_exp_le_of_disjoint (unif (Fin k × Fin b → ZMod m)) (edgeColour j)
    (fun colour i W => (luckyRetry j a colour i W).ex success)
    (nonneg := fun _ _ _ => Law.ex_nonneg _ _ nonneg) (le_one := fun _ _ _ => Law.ex_le_const _ le_one)
    (reads := fun _ _ _ _ same => congrArg (Law.ex · success) (luckyRetry_congr j a same))
    (mean := fun colour i => fresh.trans (ex_luckyRetry j a colour i success).ge)
  refine le_of_eq_of_le (Law.ex_congr _ fun W => ?_) independent
  rw [Law.ex_sum, Finset.sum_congr rfl fun i _ => ex_luckyRetry_colour j a i W success, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- **A retry is lucky with probability `m ^ (-k)`.** -/
theorem retry_is_lucky {success : Labels k b V → ℝ} (nonneg : ∀ W, 0 ≤ success W) (W : Labels k b V) :
    ((unif (Fin k × Fin b → ZMod m)).ex fun colour => (luckyRetry j a colour 0 W).ex success) ≤
      (m : ℝ) ^ k * (retry m ((cliques k b).plant j a W)).ex success := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  -- A colouring is a table too, whose positions are the vertices. Draw the colours of `j` first.
  let vertices : Hypergraph (Clique k b) (Fin k) (Fin b) := ⟨fun p j => j p, fun _ _ _ => rfl, fun _ _ => funext⟩
  simp only [retry, luckyRetry, ex_law, ex_unif_pair]
  rw [← div_le_iff₀' (by positivity)]
  conv_rhs => rw [vertices.ex_plant j]
  -- If they are all 0, then the retry is lucky.
  have lucky (colour : Fin k × Fin b → ZMod m) (fresh : Labels k b V) :
      keepBetween (fun v => vertices.plant j 0 colour v = 0) ((cliques k b).plant j a W) fresh =
        (cliques k b).plant j a (keepBetween (fun v => v.2 = j v.1 ∨ colour v = 0) W fresh) := by
    funext e
    simp only [Hypergraph.plant, keepBetween, cliques, vertices, Prod.ext_iff, decide_eq_true_eq, Pi.zero_apply]
    grind
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => nonneg _) 0)
  simp only [lucky]
  simp [mass_unif, div_eq_inv_mul]

variable (m) in
/-- Fix the labels on `j`, and let `A` find `j` with probability `p` when the other labels are uniform. Then
`m ^ (k + 1)` retries on one such table all miss `j` with probability at most `exp (-m p / 2)`. -/
theorem retries_find (A : Labels k b V → Law (Clique k b)) {p : ℝ}
    (finds : p ≤ (unif (Labels k b V)).ex fun W => (A ((cliques k b).plant j a W)).pr (· = j)) :
    ((unif (Labels k b V)).ex fun W => ((retry m ((cliques k b).plant j a W)).bind A).pr (· ≠ j) ^ m ^ (k + 1)) ≤
      exp (-(m * (p / 2))) := by
  refine le_trans (Law.ex_mono _ fun W => ?_) (lucky_retry_is_fresh j a (success := fun W => (A W).pr (· = j))
    (fun _ => Law.pr_nonneg _ _) (fun _ => Law.pr_le_one _ _) finds)
  rw [Law.pr_not _ (· = j)]
  refine (one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (exp_le_exp.2 (neg_le_neg ?_))
  rw [Law.pr_bind, Nat.cast_pow, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (retry_is_lucky j a (fun _ => Law.pr_nonneg _ _) W) m.cast_nonneg

end MaxCutOneWay
