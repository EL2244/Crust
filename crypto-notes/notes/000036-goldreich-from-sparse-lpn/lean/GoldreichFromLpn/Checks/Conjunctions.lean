import GoldreichFromLpn.Statements
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient
import Shared.LinearAlgebra.GrowthTactic

/-! # A class that can be learned

Valiant's learner for a single AND keeps the variables that are 1 in every positive example. The result agrees with all
the examples, and there are few ANDs, so it is accurate by Occam's razor. -/

namespace GoldreichFromLpn
open Complexity Cryptography Filter Finset

variable {n q : ℕ}

/-- **Occam's razor.** In a small class, an inaccurate function rarely agrees with many examples. -/
theorem pr_misleading_le {C : Type} [Fintype C] (h : C → Str n → F2) (f : Str n → F2) (q : ℕ) :
    ((unif (Fin q → Str n)).pr fun z =>
        ∃ c, ((unif (Str n)).pr fun y => h c y = f y) < 3 / 4 ∧ ∀ i, h c (z i) = f (z i)) ≤
      Fintype.card C * (3 / 4) ^ q := by
  refine Law.pr_exists_le_card_mul_const _ fun c => ?_
  by_cases inaccurate : ((unif (Str n)).pr fun y => h c y = f y) < 3 / 4
  · refine (Law.pr_mono _ fun _ => And.right).trans ?_
    rw [pr_unif_forall fun y => h c y = f y, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) inaccurate.le q
  · exact (Law.pr_eq_zero _ fun _ h => inaccurate h.1).trans_le (by positivity)

/-- The variables that are 1 in every positive example. -/
def alwaysOne (E : Fin q → Str n × F2) : Finset (Fin n) := {i | ∀ j, (E j).2 = 1 → (E j).1 i = 1}

/-- Their AND agrees with the examples of any AND. -/
theorem alwaysOne_consistent (S : Finset (Fin n)) (z : Fin q → Str n) (j : Fin q) :
    ∏ i ∈ alwaysOne fun j => (z j, ∏ i ∈ S, z j i), z j i = ∏ i ∈ S, z j i := by
  refine (by decide : ∀ a b : F2, (a = 1 ↔ b = 1) → a = b) _ _ ?_
  simp only [alwaysOne, prod_eq_one_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h i mem => h i fun _ positive => positive i mem, fun positive i always => always j positive⟩

theorem conjunctions_are_learnable : ConjunctionsAreLearnable := by
  let Input := Σ n : ℕ, Fin (n ^ 2) → Str n × F2
  obtain ⟨circuit, efficient, runs⟩ := PTime.exists_netlist (e := (enc : Input → Tree))
    (f := fun p z (_ : Unit) => ∏ i ∈ alwaysOne p.2, z i) (by unfold alwaysOne; polytime) (by polytime)
  refine ⟨2, fun n E => .pure (circuit ⟨n, E⟩), samplable_iff.2 (.pure efficient), ?_⟩
  have few : ∀ᶠ n : ℕ in atTop, (2 ^ n * (3 / 4) ^ n ^ 2 : ℝ) ≤ 1 / 4 := by growth
  filter_upwards [few] with n few f ⟨S, eq⟩
  obtain rfl := funext eq
  have rare := pr_misleading_le (fun (T : Finset (Fin n)) z => ∏ i ∈ T, z i) (fun z => ∏ i ∈ S, z i) (n ^ 2)
  rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← sub_le_sub_iff_left 1,
    ← Law.pr_not] at rare
  refine le_trans (by linarith) (rare.trans (Law.pr_mono (unif (Fin (n ^ 2) → Str n)) fun z fine => ?_))
  simpa only [runs] using not_lt.1 fun inaccurate => fine ⟨_, inaccurate, alwaysOne_consistent S z⟩

end GoldreichFromLpn
