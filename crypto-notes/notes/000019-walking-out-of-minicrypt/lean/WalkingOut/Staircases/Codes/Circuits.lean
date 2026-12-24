import WalkingOut.Codes.Circuits
import WalkingOut.Staircases.Codes.Valid
import WalkingOut.Staircases.Efficiency
import Shared.Complexity.PolyTime.Calculus.Blocks

/-!
# The staircase of codes is efficient

Bob's rule solves one linear system, and then updates one vector at each step. This takes polynomial time, as do the
product, the action and the test, so all of them have circuits of polynomial size.
-/

noncomputable section
namespace WalkingOut.CodeStaircase
open Complexity Cryptography Filter
open scoped Classical RightActions

section
universe u
variable {α : Type u} {e : α → Complexity.Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Finite (F a)] [∀ a, Coded (F a)]
  {n k D : α → ℕ} [∀ a, NeZero (D a)] {x : ∀ a, Code (F a) (n a) (k a)} {u : ∀ a, Fin (n a) → F a}
  {moves : ∀ a, Fin (D a) → GL (Fin (n a)) (F a)} (field : PRing e F) (hn : PTime e n)
include field hn

@[ptime] theorem ptime_firstRelation (hk : PTime e k) (hx : PTime e x) : PTime e fun a => firstRelation (x a) := by
  unfold firstRelation kernelVector
  ptime

@[ptime] theorem ptime_choice (hD : PTime e D) (hmoves : PTime e moves) (hu : PTime e u) :
    PTime e fun a => choice (moves a) (u a) := by
  unfold choice Shortens hammingNorm carry
  ptime

@[ptime] theorem ptime_relationAfter {masks : ∀ a, List (GL (Fin (n a)) (F a))} (hk : PTime e k) (hD : PTime e D)
    (hmoves : PTime e moves) (hx : PTime e x) (hmasks : PTime e masks) :
    PTime e fun a => relationAfter (moves a) (x a) (masks a) := by
  unfold relationAfter carry
  ptime

end

/-- Bob's rule has small circuits. The list of moves, the public code and the number of the step are wired in. -/
theorem rule_is_efficient : ∀ᶠ c in atTop, ∀ (p : Parameters) (x : Code p.F p.n p.k), ∀ j ≤ p.k,
    HasCirc (fun route : GL (Fin p.n) p.F × (Fin p.k → (staircase x).H) =>
      (staircase x).index route.1 ((staircase x).earlier route.2 j)) (p.size ^ c) := by
  have count : PTime Parameters.encoding fun p => numMoves p.F p.n := by unfold numMoves; ptime
  filter_upwards [Parameters.hasCirc fun p
      (data : (Fin (numMoves p.F p.n) → GL (Fin p.n) p.F) × Code p.F p.n p.k × Fin (p.k + 1))
      (route : GL (Fin p.n) p.F × (Fin p.k → GL (Fin p.n) p.F)) =>
    choice data.1 (relationAfter data.1 (data.2.1 <• route.1) ((List.ofFn route.2).take data.2.2))] with c rule p x j le
  have masks : IsProj fun route : GL (Fin p.n) p.F × (Fin p.k → (staircase x).H) =>
      (route.1, fun i => (route.2 i : GL (Fin p.n) p.F)) :=
    IsProj.id.fst.prodMk (.pi fun i => Staircase.isProj_mask (by fun_prop))
  simpa only [staircase_index, Staircase.earlier] using
    (rule p (allMoves p.F p.n, x, ⟨j, Nat.lt_succ_of_le le⟩)).comp_proj masks

/-- Every part of the staircase has size `poly(n, q)`. -/
theorem staircase_efficient :
    ∀ᶠ c in atTop, ∀ (p : Parameters) (x : Code p.F p.n p.k), (staircase x).Efficient (p.size ^ c) := by
  filter_upwards [
    Parameters.le_pow (fun p => numMoves p.F p.n + p.k + len (GL (Fin p.n) p.F) + len (Code p.F p.n p.k))
      (by unfold numMoves; ptime),
    Parameters.hasCirc fun p (_ : Unit) (g : GL (Fin p.n) p.F × GL (Fin p.n) p.F) => g.1 * g.2,
    Parameters.hasCirc fun p (_ : Unit) (y : Code p.F p.n p.k × GL (Fin p.n) p.F) => y.1 <• y.2,
    Parameters.hasCirc fun p (_ : Unit) (y : Code p.F p.n p.k) => hasZeroColumn y,
    rule_is_efficient] with c short product action test rule p x
  exact
    { short := by have := short p; omega
      product := product p ()
      action := action p ()
      test := test p ()
      index := rule p x
      correction := fun _ _ => (IsProj.const _).hasCirc }

end WalkingOut.CodeStaircase
