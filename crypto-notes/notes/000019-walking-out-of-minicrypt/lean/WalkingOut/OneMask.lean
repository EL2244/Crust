import WalkingOut.Statements
import WalkingOut.Codes.Moves
import Shared.Complexity.Circuit.Bool
import Shared.Cryptography.OneWay.Counting

/-!
# The walk is no stronger than one mask (Section 5)

The many rounds give agreement, not added hardness. If `a = 0`, every answer is equivalent to the base code. If `a = 1`,
some answer to the first request is not, since an orbit that no move leaves would contain the whole staircase. So
whoever can decide equivalence learns Alice's bits, and can vote as she does.
-/

noncomputable section
namespace WalkingOut.OneMask
open Complexity Cryptography Finset
open scoped RightActions
variable {F : Type} [Field F] {n k N T : ℕ}

/-- Unless the base code has a zero column, some move takes a masked copy of it to another orbit. -/
theorem some_move_leaves_the_orbit [Fact (k < n)] {A : Matrix (Fin k) (Fin (n - k)) F}
    (top : ¬hasZeroColumn (baseCode A)) (g : Mask F n) :
    ∃ u : MoveIndex F n, ∀ f : Mask F n, baseCode A <• f ≠ baseCode A <• g <• move u := by
  by_contra! stays
  -- Otherwise that copy is a masked copy of every stair in turn.
  have every_stair (t : ℕ) (le : t ≤ k) : ∃ g' : Mask F n, stair A t <• g' = baseCode A <• g := by
    induction t with
    | zero => exact ⟨g, by rw [stair_zero]⟩
    | succ t ih =>
      obtain ⟨g', request⟩ := ih (by omega)
      obtain ⟨f, moved⟩ := stays (correctIndex A t g')
      rw [← request, moves_under_a_mask A g' le] at moved
      exact ⟨g' * (f⁻¹ * g), by rw [op_smul_mul, ← moved, op_smul_op_smul, mul_inv_cancel_left]⟩
  obtain ⟨g', bottom⟩ := every_stair k le_rfl
  exact top (by simpa using congrArg hasZeroColumn bottom.symm)

/-- Whatever his strategy, Bob's first request is a masked copy of the base code. These are Alice's answers to it. -/
theorem first_answers [Fact (k ≤ n)] (a : Bool) (h : AliceMasks F n k) (A : Matrix (Fin k) (Fin (n - k)) F)
    (plan : BobPlan k) (g : Fin (k + 1) → Mask F n) (coin : Bool) (u : MoveIndex F n) :
    (((onCodes F n k).play (a, h) (A, plan, g, coin)).view.2 0).2 u =
      (if a then baseCode A <• g 0 <• move u else baseCode A) <• h 0 u := by
  have first (strategy : Strategy) (x : Code F n k) : strategy.sends 0 x x x = x := by
    cases strategy <;> simp [Strategy.sends]
  simp [Conversation.play, Conversation.lastAnswer, onCodes, first]

/-! ## The eavesdropper -/

variable [Fintype F] (test : Code F n k × Code F n k → Bool)

/-- Eve compares each answer in Alice's first list with the base code, and takes `a = 1` if some comparison fails. -/
def readBit (τ : CodeTranscript F n k) : Bool := !decide (∀ u, test (τ.1, (τ.2 0).2 u))

/-- She does this in every run, and then votes as Alice does. -/
def eve (view : Fin N → CodeTranscript F n k × Bool) : Bool := N < 2 * #{i | (view i).2 ^^ readBit test (view i).1}

variable {test}

section
variable [Fact (k < n)] (decides : ∀ x y, test (x, y) ↔ ∃ g : Mask F n, x <• g = y)
include decides

/-- Eve reads Alice's bit correctly, unless the base code has a zero column. -/
theorem readBit_eq (alice : Bool × AliceMasks F n k) {bob : BobCoins F n k} (top : ¬hasZeroColumn (baseCode bob.1)) :
    readBit test ((onCodes F n k).play alice bob).view = alice.1 := by
  obtain ⟨a, h⟩ := alice
  obtain ⟨A, plan, g, coin⟩ := bob
  cases a
  · exact congrArg not (decide_eq_true fun u => (decides _ _).2 ⟨h 0 u, rfl⟩)
  · obtain ⟨u, leaves⟩ := some_move_leaves_the_orbit top (g 0)
    refine congrArg not (decide_eq_false fun all => ?_)
    obtain ⟨f, (same : baseCode A <• f = _)⟩ := (decides _ _).1 (all u)
    exact leaves (f * (h 0 u)⁻¹) (by rw [op_smul_mul, same, first_answers]; simp)

/-- So her key is Alice's, unless the base code of some run has a zero column. -/
theorem eve_votes_as_alice (N : ℕ) :
    ((majorityVote (onCodes F n k).run N).pr fun o => eve test o.view ≠ o.alice) ≤ N * zeroColumnChance F n k := by
  have one_run : ((onCodes F n k).run.pr fun o => readBit test o.view ≠ o.alice) ≤ zeroColumnChance F n k :=
    calc _ ≤ (unif ((Bool × AliceMasks F n k) × BobCoins F n k)).pr fun coins => hasZeroColumn (baseCode coins.2.1) :=
          (unif _).pr_mono fun coins wrong => by_contra fun top => wrong (readBit_eq decides coins.1 top)
      _ = zeroColumnChance F n k :=
          (pr_unif_snd fun bob : BobCoins F n k => hasZeroColumn (baseCode bob.1)).trans
            (pr_unif_fst fun A => hasZeroColumn (baseCode A))
  refine (unif Bool).ex_le_const fun κ => ?_
  calc ((onCodes F n k).run.iid (Fin N)).pr fun runs => eve test (tally κ runs).view ≠ (tally κ runs).alice
    _ ≤ ((onCodes F n k).run.iid (Fin N)).pr fun runs => ∃ i, readBit test (runs i).view ≠ (runs i).alice :=
      Law.pr_mono _ fun runs differs => by contrapose! differs; simp only [eve, tally, differs]
    _ ≤ Fintype.card (Fin N) * zeroColumnChance F n k :=
      Law.pr_exists_le_card_mul_const _ fun i =>
        (Law.pr_pi_apply (fun _ => (onCodes F n k).run) i fun o => readBit test o.view ≠ o.alice).trans_le one_run
    _ = N * zeroColumnChance F n k := by rw [Fintype.card_fin]

end

/-- Eve runs the test once for each move in each run. The rest of her work is a count. -/
theorem hasCirc_eve [Bits F] (size : HasCirc test T) :
    HasCirc (eve (N := N) test) (N * numMoves F n * T + (N + numMoves F n + 2) ^ 3) := by
  have bit : HasCirc (readBit test) (numMoves F n * (T + 1) + 1) :=
    card_moveIndex F n ▸ .not (.decideForall fun u => size.comp_proj (by fun_prop))
  have vote (i : Fin N) : HasCirc (fun view : Fin N → CodeTranscript F n k × Bool =>
      (view i).2 ^^ readBit test (view i).1) _ :=
    .boolOp xor (IsProj.hasCirc (s := 0) (by fun_prop)) (bit.comp_proj (by fun_prop))
  have count := (hasCirc_majority_of (fun i => (vote i).ofBool) (Fintype.card_fin N).le).toBool
  refine (count.congr fun view => by simp [eve, majority, F2.toBool]).mono ?_
  have : N ≤ N * numMoves F n := Nat.le_mul_of_pos_right N (Nat.succ_pos _)
  ring_nf
  omega

end OneMask

open OneMask in
/-- **The walk is no stronger than one mask.** -/
theorem no_stronger_than_one_mask : Statements.NoStrongerThanOneMask := by
  refine ⟨3, fun F _ _ _ n k lam T _ test size decides => ⟨eve test, hasCirc_eve size, ?_⟩⟩
  have as_alice : ((walk F n k lam).pr fun o => eve test o.view ≠ o.alice) ≤ _ := eve_votes_as_alice decides _
  have fails : ((walk F n k lam).pr fun o => ¬eve test o.view = o.bob) ≤
      ((walk F n k lam).pr fun o => eve test o.view ≠ o.alice) + error (walk F n k lam) :=
    Law.pr_le_add _ fun _ wrong => not_and_or.1 fun both => wrong (both.1.trans both.2)
  rw [Law.pr_not] at fails
  linarith

end WalkingOut
