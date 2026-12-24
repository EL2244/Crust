import CollisionMemory.Planting

/-!
# Planting a collision with a value from a given set (Lemma 9.5, Steps 1 and 2)

We want the effect of only those planted collisions whose value lies in a set `C`. So we compare the algorithm with a second
one, which replaces every value in `C` by a fresh value from `C`. That leaves a uniform function uniform, and destroys
exactly those collisions.
-/

noncomputable section
namespace CollisionMemory
open Finset Function
variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Nonempty Z] {C : Finset Z} (hC : C.Nonempty)

/-- The second algorithm. -/
def refresh (a : (X → Z) → ℝ) (z : X → Z) : ℝ := ((unifOn C hC).iid X).ex fun c => a fun l => if z l ∈ C then c l else z l

theorem Accepts.refresh {T S : ℕ} {a : (X → Z) → ℝ} (h : Accepts T S a) : Accepts T S (refresh hC a) :=
  .mix _ fun c : X → Z => h.substitute id fun l w => if w ∈ C then c l else w

theorem ex_restrict (φ : Z → ℝ) :
    (unif Z).ex (fun w => if w ∈ C then φ w else 0) = #C / Fintype.card Z * (unifOn C hC).ex φ := by
  have : (#C : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hC.card_pos.ne'
  rw [ex_unif, ex_unifOn, sum_ite_mem, univ_inter]
  field_simp

theorem ex_refresh (a : (X → Z) → ℝ) : (unif (X → Z)).ex (refresh hC a) = (unif (X → Z)).ex a := by
  have one : (unif Z).bind (fun w => (unifOn C hC).map fun c => if w ∈ C then c else w) = unif Z := Law.ext' fun φ => by
    have := ex_restrict hC fun w => (unifOn C hC).ex φ - φ w
    rw [Law.ex_sub, Law.ex_const, sub_self, mul_zero] at this
    rw [← sub_eq_zero, Law.ex_bind, ← Law.ex_sub]
    exact Eq.trans (Law.ex_congr _ fun w => by by_cases h : w ∈ C <;> simp [h]) this
  have all := Law.pi_bind (fun _ : X => unif Z) fun _ w => (unifOn C hC).map fun c => if w ∈ C then c else w
  rw [one] at all
  rw [unif_fun]
  refine Eq.trans (Law.ex_congr _ fun z => ?_) (congrArg (·.ex a) all).symm
  exact (congrArg (·.ex a) (Law.pi_map (fun _ : X => unifOn C hC) fun l c => if z l ∈ C then c else z l)).symm

theorem copyEffect_sub_refresh (a : (X → Z) → ℝ) {i j : X} (ne : i ≠ j) :
    copyEffect a i j - copyEffect (refresh hC a) i j = #C / Fintype.card Z * (unif (X → Z)).ex fun z =>
      (unifOn C hC).ex (fun w => a (update (update z i w) j w)) -
        (unifOn C hC).ex fun w => (unifOn C hC).ex fun w' => a (update (update z i w) j w') := by
  have copy (b : (X → Z) → ℝ) : (unif (X → Z)).ex (fun z => b (update z j (z i))) =
      (unif Z).ex fun w => (unif (X → Z)).ex fun z => b (update (update z i w) j w) := by
    rw [ex_redraw i, Law.ex_comm]
    simp only [update_self]
  have refreshed (w : Z) : (unif (X → Z)).ex (fun z => refresh hC a (update (update z i w) j w)) =
      (unif (X → Z)).ex fun z => (unifOn C hC).ex fun u => (unifOn C hC).ex fun u' =>
        a (update (update z i (if w ∈ C then u else w)) j (if w ∈ C then u' else w)) := by
    refine Eq.trans (Law.ex_congr _ fun z => ?_) (ex_refresh hC _)
    refine ((Law.ex_pi_update _ j _).trans (Law.ex_pi_update _ i _)).trans ?_
    refine Law.ex_congr _ fun c => Law.ex_congr _ fun u => Law.ex_congr _ fun u' => congrArg a (funext fun l => ?_)
    simp only [update_apply]
    by_cases hj : l = j <;> by_cases hi : l = i <;> simp only [hj, hi, ne, ite_true, ite_false]
  rw [copyEffect, copyEffect, ex_refresh, sub_sub_sub_cancel_right, copy a, copy (refresh hC a), Law.ex_congr _ refreshed,
    Law.ex_comm (unif Z), Law.ex_comm (unif Z), ← Law.ex_sub, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun z => ?_
  have := ex_restrict hC fun w => a (update (update z i w) j w) -
    (unifOn C hC).ex fun u => (unifOn C hC).ex fun u' => a (update (update z i u) j u')
  rw [Law.ex_sub, Law.ex_const] at this
  rw [← this, ← Law.ex_sub]
  exact Law.ex_congr _ fun w => by by_cases h : w ∈ C <;> simp [h]

end CollisionMemory
