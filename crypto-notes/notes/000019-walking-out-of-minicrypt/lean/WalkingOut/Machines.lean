import WalkingOut.Statements
import WalkingOut.Codes.PolynomialTime
import WalkingOut.Runs.Machines

/-!
# The walk on codes runs in polynomial time

The paper says this in one sentence. Here it takes three steps.

1. A request, an answer and a guess each take polynomial time, since they are made of moves, masks and row reductions
   (`onCodes_polynomial`).
2. Masks, matrices and plans can be drawn from fair coins, up to an exponentially small error (this file).
3. Any walk with these two properties is carried out by two Turing machines (`PConversation.runsOnMachines`).

The library's words for polynomial time are explained in `Runs/PolynomialTime`, and `PUniform` in `Runs/Sampling`.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography

section
variable {α : Type} {e : α → Complexity.Tree} (F : Type) [Field F] [Finite F] [Coded F] {n k : α → ℕ}

/-- A mask is a permutation and a list of nonzero scalars. -/
theorem masks_can_be_drawn (hn : PTime e n) : PUniform e fun a => Mask F (n a) :=
  puniform_of_bijective ((PUniform.perm hn).prod (.arrow (.fin hn) (puniform_const Fˣ)))
    (fun _ parts => ⟨parts.1, parts.2⟩) (ptime_maskMk PTime.var.fst PTime.var.snd) fun _ =>
    Function.bijective_iff_has_inverse.2 ⟨fun g => (g.perm, g.scalar), fun _ => rfl, fun _ => rfl⟩

theorem moves_can_be_listed (hn : PTime e n) : Listed e fun a => MoveIndex F (n a) :=
  ((Listed.fin hn).prod ((Listed.fin hn).prod (.const F))).option

theorem alices_coins_can_be_drawn (hn : PTime e n) (hk : PTime e k) : PUniform e fun a => AliceMasks F (n a) (k a) :=
  .arrow (.fin hk.succ) (.arrow (moves_can_be_listed F hn) (masks_can_be_drawn F hn))

theorem bobs_coins_can_be_drawn (hn : PTime e n) (hk : PTime e k) : PUniform e fun a => BobCoins F (n a) (k a) :=
  have matrix := PUniform.matrix (.fin hk) (.fin (hn.subNat hk)) (puniform_const F)
  have plan : PUniform e fun a => BobPlan (k a) := .fin (by ptime)
  have masks := PUniform.arrow (.fin hk.succ) (masks_can_be_drawn F hn)
  matrix.prod (plan.prod (masks.prod (puniform_const Bool)))

end

/-- **The walk runs in polynomial time.** The field is fixed, so its tables are part of the machines. -/
theorem walk_runs_in_polynomial_time : Statements.WalkRunsInPolynomialTime := by
  intro F _ _ _ _
  let := Coded.ofFinite F
  let := Coded.ofFinite (Idx F)
  have field : PRing enc fun _ : ℕ => F := by constructor <;> ptime
  have written : PSpace enc fun _ : ℕ => F := .const F
  have length : PTime enc fun n : ℕ => n := .self
  have dimension : PTime enc fun n : ℕ => n / 2 := by ptime
  have runs : PTime enc fun n => numRuns (n / 2) n := by unfold numRuns; ptime
  have code : PSpace enc fun n => Code F n (n / 2) := by ptime
  exact (onCodes_polynomial field length dimension).runsOnMachines (fun _ => Nat.succ_pos _) dimension.succ runs
    (alices_coins_can_be_drawn F length dimension) (bobs_coins_can_be_drawn F length dimension)
    code code (code.arrow (moves_can_be_listed F length))

end WalkingOut
