import Shared.Cryptography.Ideal.Basic
import OneQuantumParty.Picture.Influence

/-!
# Drawing again the values that a decision tree has read

A decision tree reads some entries of a uniform table, and these entries are then drawn again. How far does this move a
function of the table? We follow the tree one query at a time, as in the proof of the inequality of O'Donnell, Saks,
Schramm and Servedio. This is the second half of the proof of Lemma 10.8.

The tree sees the table through a fixed partial table `D`, which will hold Bob's answers and Eve's record.
-/

noncomputable section
namespace OneQuantumParty.Surprises
open Finset Function Shared.Quantum Cryptography
variable {X Y Q α : Type} [DecidableEq X]

/-- The table `G`, with the values of `G'` at the points that `A` queries in G[D]. -/
def redraw (A : QueryAlg X Y α) (D : PartialTable X Y) (G G' : X → Y) : X → Y :=
  fun x => if x ∈ A.asked (overwrite G D) then G' x else G x

/-- Fixing the value of `G` at `x` is the same as adding the answer at `x` to `D`. -/
theorem asked_ask_update (x : X) (next : Y → QueryAlg X Y α) (D : PartialTable X Y) (G : X → Y) (y : Y) :
    (QueryAlg.ask x next).asked (overwrite (update G x y) D) =
      x :: (next ((D x).getD y)).asked (overwrite G (update D x (some ((D x).getD y)))) := by
  have same : overwrite (update G x y) D = overwrite G (update D x (some ((D x).getD y))) := by
    funext z
    by_cases hz : z = x <;> simp [overwrite, hz]
  rw [same, QueryAlg.asked_ask, overwrite_of_some (update_self ..)]

theorem redraw_ask_update (x : X) (next : Y → QueryAlg X Y α) (D : PartialTable X Y) (G G' : X → Y) (y y' : Y) :
    redraw (.ask x next) D (update G x y) (update G' x y') =
      update (redraw (next ((D x).getD y)) (update D x (some ((D x).getD y))) G G') x y' := by
  funext z
  rw [redraw, asked_ask_update]
  by_cases hz : z = x <;> simp [redraw, hz]

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q]

/-- The new table is uniform, and independent of the tree's output. -/
theorem ex_redraw (A : QueryAlg X Y α) (D : PartialTable X Y) (φ : α → (X → Y) → ℝ) :
    ((unif (X → Y)).ex fun G => (unif (X → Y)).ex fun G' => φ (A.run (overwrite G D)) (redraw A D G G')) =
      (unif (X → Y)).ex fun G => (unif (X → Y)).ex (φ (A.run (overwrite G D))) := by
  -- Exchange the two tables at the points that were not queried. The tree does not notice.
  let kept (G G' : X → Y) (x : X) : Y := if x ∈ A.asked (overwrite G D) then G x else G' x
  have same (G G' : X → Y) (x : X) (hx : x ∈ A.asked (overwrite G D)) :
      overwrite (kept G G') D x = overwrite G D x := congrArg (D x).getD (ite_eq_left hx)
  let exchange (p : (X → Y) × (X → Y)) := (kept p.1 p.2, redraw A D p.1 p.2)
  have twice : Involutive exchange := fun p => by
    have asked := QueryAlg.asked_congr (same p.1 p.2)
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · show (if x ∈ A.asked (overwrite (kept p.1 p.2) D) then kept p.1 p.2 x else redraw A D p.1 p.2 x) = _
      rw [asked]
      split_ifs with hx <;> simp [kept, redraw, hx]
    · show (if x ∈ A.asked (overwrite (kept p.1 p.2) D) then redraw A D p.1 p.2 x else kept p.1 p.2 x) = _
      rw [asked]
      split_ifs with hx <;> simp [kept, redraw, hx]
  simpa only [ex_unif_pair, Involutive.coe_toPerm, exchange, QueryAlg.run_congr (same _ _)] using
    ex_unif_equiv twice.toPerm fun p => φ (A.run (overwrite p.1 D)) p.2

/-! ## Influence after one value is fixed or averaged -/

/-- Fixing the value at `x` removes its influence, and leaves the others as they are on average. -/
theorem ex_influence_update (U : (X → Y) → Ket Q) (x z : X) :
    ((unif Y).ex fun y => influence (fun G => U (update G x y)) z) = if z = x then 0 else influence U z := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  simp only [← Law.ex_const_mul, two_mul_influence]
  split_ifs with hz
  · simp [hz]
  · rw [two_mul_influence, Law.ex_comm]
    simp only [update_comm hz]
    exact ex_resample x fun G => (unif Y).ex fun y => normSq (U (update G z y) - U G)

/-- Averaging does not increase the mean squared length. -/
theorem mass_meanAt_le (U : (X → Y) → Ket Q) (x : X) : mass (meanAt x U) ≤ mass U := by
  refine (Law.ex_mono _ fun G => ?_).trans (ex_resample x _).le
  have split := ex_normSq_update_sub x U G 0
  simp only [sub_zero, zero_sub, normSq_neg] at split
  exact split ▸ le_add_of_nonneg_left (Law.ex_nonneg _ _ fun _ => normSq_nonneg _)

/-- Averaging over the value at `x` removes its influence, and does not raise the others. -/
theorem influence_meanAt_le (U : (X → Y) → Ket Q) (x z : X) :
    influence (meanAt x U) z ≤ if z = x then 0 else influence U z := by
  refine le_of_mul_le_mul_left ?_ (two_pos (α := ℝ))
  split_ifs with hz
  · simp [two_mul_influence, hz]
  · simp only [two_mul_influence, Law.ex_comm _ (unif Y)]
    refine Law.ex_mono _ fun y => le_trans (le_of_eq ?_) (mass_meanAt_le (fun G => U (update G z y) - U G) x)
    simp only [mass, meanAt, expect_sub_distrib, update_comm hz]

/-- ⟨U, ∇ₓV⟩ = ⟨∇ₓU, ∇ₓV⟩, so it is bounded by the two influences. -/
theorem ex_re_braket_sub_meanAt_le {c : ℝ} (hc : 0 < c) (U V : (X → Y) → Ket Q) (x : X) :
    ((unif (X → Y)).ex fun G => (braket (U G) (V G - meanAt x V G)).re) ≤
      c * influence U x + influence V x / (4 * c) := by
  have orthogonal : ((unif (X → Y)).ex fun G => (braket (meanAt x U G) (V G - meanAt x V G)).re) = 0 := by
    rw [← ex_resample x]
    simp [braket_sub_right, Law.ex_sub, ex_re_braket_update]
  have young (φ ψ : Ket Q) : (braket φ ψ).re ≤ c * normSq φ + normSq ψ / (4 * c) := by
    refine (re_braket_le φ ψ).trans ?_
    rw [← norm₂_sq, ← norm₂_sq, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (2 * c * ‖φ‖₂ - ‖ψ‖₂)]
  have averaged := (unif (X → Y)).ex_mono fun G => young (U G - meanAt x U G) (V G - meanAt x V G)
  simpa only [braket_sub_left, Complex.sub_re, Law.ex_sub, orthogonal, sub_zero, Law.ex_add, Law.ex_const_mul,
    Law.ex_div_const, influence] using averaged

/-! ## The inequality -/

/-- The inner product of `U` with the change in `V`. -/
def drift (A : QueryAlg X Y α) (D : PartialTable X Y) (U V : (X → Y) → Ket Q) : ℝ :=
  (unif (X → Y)).ex fun G => (unif (X → Y)).ex fun G' => (braket (U G) (V G - V (redraw A D G G'))).re

/-- The first query contributes ⟨U, ∇ₓV⟩. For the later ones, the value at `x` is fixed in `U` and averaged in `V`. -/
theorem drift_ask (x : X) (next : Y → QueryAlg X Y α) (D : PartialTable X Y) (U V : (X → Y) → Ket Q) :
    drift (.ask x next) D U V = ((unif (X → Y)).ex fun G => (braket (U G) (V G - meanAt x V G)).re) +
      (unif Y).ex fun y =>
        drift (next ((D x).getD y)) (update D x (some ((D x).getD y))) (fun G => U (update G x y)) (meanAt x V) := by
  simp only [drift]
  rw [← ex_resample x, ← ex_resample x fun G => (braket (U G) (V G - meanAt x V G)).re, Law.ex_comm (unif Y),
    ← Law.ex_add]
  refine Law.ex_congr _ fun G => ?_
  rw [← Law.ex_add]
  refine Law.ex_congr _ fun y => ?_
  rw [← ex_resample x]
  simp only [redraw_ask_update, meanAt_update, braket_sub_right, Complex.sub_re, Law.ex_sub, Law.ex_const,
    ex_re_braket_update]
  ring

/-- The probability that the tree queries `x`. -/
def queryProb (A : QueryAlg X Y α) (D : PartialTable X Y) (x : X) : ℝ :=
  (unif (X → Y)).pr fun G => x ∈ A.asked (overwrite G D)

theorem drift_le {c : ℝ} (hc : 0 < c) {F : Finset X} (A : QueryAlg X Y α) (D : PartialTable X Y)
    (within : ∀ G, ∀ x ∈ A.asked (overwrite G D), x ∈ F) (U V : (X → Y) → Ket Q) :
    drift A D U V ≤ ∑ x ∈ F, (c * influence U x + queryProb A D x * influence V x / (4 * c)) := by
  induction A generalizing D U V with
  | ret a =>
    have still (G G' : X → Y) : redraw (.ret a) D G G' = G := funext fun x => by simp [redraw]
    simpa [drift, still, queryProb] using sum_nonneg fun x _ => mul_nonneg hc.le (influence_nonneg U x)
  | ask x next ih =>
    have hx : x ∈ F := within (Classical.arbitrary _) x (by simp)
    have rest := (unif Y).ex_mono fun y => ih _ (update D x (some ((D x).getD y)))
      (fun G z hz => within (update G x y) z (asked_ask_update x next D G y ▸ List.mem_cons_of_mem _ hz))
      (fun G => U (update G x y)) (meanAt x V)
    simp only [Law.ex_sum, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_mul_const,
      ex_influence_update] at rest
    have first := ex_re_braket_sub_meanAt_le hc U V x
    rw [← sum_ite_eq_of_mem' F x (fun z => c * influence U z + influence V z / (4 * c)) hx] at first
    rw [drift_ask]
    refine (add_le_add first rest).trans (sum_add_distrib.symm.trans_le (sum_le_sum fun z _ => ?_))
    have later : ((unif Y).ex fun y => queryProb (next ((D x).getD y)) (update D x (some ((D x).getD y))) z) ≤
        queryProb (.ask x next) D z := by
      rw [queryProb, unif_fun, Law.pr_pi_update _ x, ← unif_pi]
      simp only [queryProb, Law.pr_eq, asked_ask_update]
      rw [Law.ex_comm]
      exact Law.ex_mono _ fun G => Law.ex_mono _ fun y => by split_ifs <;> simp_all
    have product := div_le_div_of_nonneg_right (mul_le_mul later (influence_meanAt_le V x z) (influence_nonneg _ _)
      (Law.pr_nonneg _ _)) (by positivity : 0 ≤ 4 * c)
    by_cases hz : z = x
    · have sure : queryProb (.ask x next) D z = 1 := Law.pr_eq_one _ fun G => by simp [hz]
      simp only [ite_eq_left hz, sure, mul_zero, zero_div, one_mul] at product ⊢
      linarith
    · simp only [ite_eq_right hz] at product ⊢
      linarith

/-- **Redrawing moves `U` little if the points that the tree is likely to query have little influence.** The best choice
of `c` gives the geometric mean of the two sums, as in the paper. -/
theorem ex_normSq_sub_redraw_le {c : ℝ} (hc : 0 < c) {F : Finset X} (A : QueryAlg X Y α) (D : PartialTable X Y)
    (within : ∀ G, ∀ x ∈ A.asked (overwrite G D), x ∈ F) (U : (X → Y) → Ket Q) :
    ((unif (X → Y)).ex fun G => (unif (X → Y)).ex fun G' => normSq (U G - U (redraw A D G G'))) ≤
      2 * (c * ∑ x ∈ F, influence U x + (∑ x ∈ F, queryProb A D x * influence U x) / (4 * c)) := by
  have bound := drift_le hc A D within U U
  have uniform := ex_redraw A D fun _ G => normSq (U G)
  simp only [drift, braket_sub_right, Complex.sub_re, ← normSq_eq_re, normSq_sub, Law.ex_add, Law.ex_sub,
    Law.ex_const_mul, Law.ex_const, sum_add_distrib, ← mul_sum, ← sum_div] at bound uniform ⊢
  linarith

end OneQuantumParty.Surprises
