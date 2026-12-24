import MerklePuzzles.Merkle.Batches
import MerklePuzzles.Merkle.GoldreichLevin
import Shared.Probability.Concentration.Hoeffding

/-!
# From a key that is hard to find to a bit that is hard to guess

In the outer layer of the protocol, Bob hides his bit under a random parity of each of `m` keys, and Alice takes the
majority. The majority makes the error exponentially small. An eavesdropper who guesses the bit predicts a parity of
one key (Step 1 of Theorem 9.4), and so finds that key (Step 2).
-/

noncomputable section
namespace MerklePuzzles.Merkle.Exchange
open Finset

variable {A B Q R K ι : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Fintype ι]
  (E : Exchange A B Q R K) (code : K → ι → ZMod 2) {m : ℕ}

/-- All the coins of the protocol, grouped by exchange or by party. -/
def regroup (A B Z : Type) (m : ℕ) :
    ZMod 2 × (Fin m → (A × B) × Z) ≃ (Fin m → A) × ZMod 2 × (Fin m → B) × (Fin m → Z) where
  toFun c := (fun t => (c.2 t).1.1, c.1, fun t => (c.2 t).1.2, fun t => (c.2 t).2)
  invFun p := (p.2.1, fun t => ((p.1 t, p.2.2.1 t), p.2.2.2 t))
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## The error -/

/-- Alice's vote from one exchange with the coins `c.1` and the parity `c.2`, when Bob's bit is `b`. -/
def vote (b : ZMod 2) (c : (A × B) × (ι → ZMod 2)) : ZMod 2 :=
  b + c.2 ⬝ᵥ code (E.key c.1) - c.2 ⬝ᵥ code (E.keep (c.1.1, (E.view c.1).2))

/-- **Theorem 9.4(a).** Alice is right whenever most of the exchanges agree. -/
theorem error_protocol (small : E.error ≤ 1 / 4) : (E.protocol code m).error ≤ Real.exp (-(1 / 8)) ^ m := by
  classical
  -- Fix Bob's bit, and group the other coins by exchange.
  have coins : (E.protocol code m).error =
      (unif ((Fin m → A) × ZMod 2 × (Fin m → B) × (Fin m → ι → ZMod 2))).pr fun (a, b, coins, ζ) =>
        decide ((majority fun t => E.vote code b ((a t, coins t), ζ t)) = 1) ≠ decide (b = 1) := by
    rw [pr_unif_prod]
    rfl
  rw [coins, ← pr_unif_equiv (regroup A B (ι → ZMod 2) m), pr_unif_prod]
  refine Law.ex_le_const _ fun b => ?_
  -- An exchange that agrees votes for this bit.
  have right (c : Fin m → (A × B) × (ι → ZMod 2)) (most : Fintype.card (Fin m) < 2 * #{t | E.Agree (c t).1}) :
      (majority fun t => E.vote code b (c t)) = b := by
    refine majority_eq (most.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun t mem => ?_)))
    have agree : E.keep ((c t).1.1, (E.view (c t).1).2) = E.key (c t).1 := (mem_filter.1 mem).2
    exact mem_filter.2 ⟨mem_univ t, by rw [vote, agree, add_sub_cancel_right]⟩
  -- By Hoeffding's inequality, most of them do.
  have often : 1 / 2 + 1 / 4 ≤ (unif ((A × B) × (ι → ZMod 2))).pr fun c => E.Agree c.1 := by
    rw [error, Law.pr_not] at small
    rw [pr_unif_fst E.Agree]
    linarith
  have hoeffding := Law.hoeffding_majority (fun _ : Fin m => unif ((A × B) × (ι → ZMod 2)))
    (fun _ c => E.Agree c.1) (fun _ => often) (by norm_num)
  rw [unif_fun]
  refine le_trans (Law.pr_mono _ fun c wrong => ?_) (hoeffding.trans (le_of_eq ?_))
  · exact not_lt.1 fun most => wrong (congrArg (fun z => decide (z = 1)) (right c most))
  · rw [← Real.exp_nat_mul, Fintype.card_fin]
    exact congrArg _ (by ring)

/-! ## The eavesdropper -/

/-- What Eve sees of one exchange, when Bob's bit is `b`. -/
def seen (b : ZMod 2) (c : (A × B) × (ι → ZMod 2)) : (Q × R) × (ι → ZMod 2) × ZMod 2 :=
  (E.view c.1, c.2, b + c.2 ⬝ᵥ code (E.key c.1))

variable (eve : (Fin m → Q) × (Fin m → R × (ι → ZMod 2) × ZMod 2) → Law Bool)

/-- Eve, with her input grouped by exchange. -/
def listen (z : Fin m → (Q × R) × (ι → ZMod 2) × ZMod 2) : Law Bool :=
  eve (fun t => (z t).1.1, fun t => ((z t).1.2, (z t).2))

/-- To guess the bit is to tell `m` exchanges that carry a one from `m` exchanges that carry a zero. -/
theorem advantage_protocol :
    (E.protocol code m).advantage eve =
      (accepts (listen eve) (fun (c : Fin m → _) t => E.seen code 1 (c t)) -
        accepts (listen eve) (fun (c : Fin m → _) t => E.seen code 0 (c t))) / 2 := by
  let right (b : ZMod 2) : ℝ := (unif (Fin m → (A × B) × (ι → ZMod 2))).ex fun c =>
    (listen eve fun t => E.seen code b (c t)).pr (· = decide (b = 1))
  have one : right 1 = accepts (listen eve) fun (c : Fin m → _) t => E.seen code 1 (c t) := rfl
  have zero : right 0 = 1 - accepts (listen eve) fun (c : Fin m → _) t => E.seen code 0 (c t) := by
    rw [accepts, ← Law.ex_one (unif (Fin m → (A × B) × (ι → ZMod 2))), ← Law.ex_sub]
    exact Law.ex_congr _ fun c => (Law.pr_congr _ (by decide)).trans (Law.pr_not _ (· = true))
  calc _ = ((unif ((Fin m → A) × ZMod 2 × (Fin m → B) × (Fin m → ι → ZMod 2))).ex fun (a, b, coins, ζ) =>
          (listen eve fun t => E.seen code b ((a t, coins t), ζ t)).pr (· = decide (b = 1))) - 1 / 2 := by
        rw [ex_unif_pair]
        rfl
    _ = (right 0 + right 1) / 2 - 1 / 2 := by
        rw [← ex_unif_equiv (regroup A B (ι → ZMod 2) m), ex_unif_pair, ex_unif_F2]
        rfl
    _ = _ := by
        rw [zero, one]
        ring

/-- A test that tells `p + 1` from `p` predicts `p`: try a random bit, and flip it if the test accepts. -/
theorem pr_predict (D : ZMod 2 → Law Bool) (p : ZMod 2) :
    ((unif (ZMod 2)).bind fun u => (D u).map fun accepted => if accepted then u - 1 else u).pr (· = p) =
      1 / 2 + ((D (1 + p)).pr (· = true) - (D (0 + p)).pr (· = true)) / 2 := by
  rw [Law.pr_bind, ← ex_unif_comp (law_add_right p), ex_unif_F2, Law.pr_map, Law.pr_map,
    Law.pr_congr (D (0 + p)) (F := fun a => ¬ a = true) (by revert p; decide),
    Law.pr_congr (D (1 + p)) (F := (· = true)) (by revert p; decide), Law.pr_not]
  ring

variable [NeZero m]

/-- A predictor for the parity `ζ` of the key of the exchange whose messages are `z`. -/
def predictor (z : Q × R) (ζ : ι → ZMod 2) : Law (ZMod 2) :=
  (unif (ZMod 2)).bind fun u => (hybridTest (E.seen code 0) (E.seen code 1) (listen eve) (z, ζ, u)).map
    fun accepted => if accepted then u - 1 else u

/-- **Step 1 of Theorem 9.4.** The predictor has one `m`-th of Eve's advantage. -/
theorem agreement_predictor :
    ((unif (A × B)).ex fun c => agreement (E.predictor code eve (E.view c)) (code (E.key c))) =
      1 / 2 + (E.protocol code m).advantage eve / m := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  rw [advantage_protocol, hybrid, mul_div_assoc, mul_div_cancel_left₀ _ pos.ne', accepts, accepts,
    ex_unif_pair (Ξ := A × B), ex_unif_pair (Ξ := A × B)]
  simp only [agreement, predictor, pr_predict, Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sub]
  rfl

variable [DecidableEq ι]

/-- An attacker who finds the key of one exchange, by running the decoder of Goldreich and Levin on the predictor. -/
def attackKey (uncode : (ι → ZMod 2) → K) (h : ℕ) (z : Q × R) : Law K :=
  (decode h (E.predictor code eve z)).map uncode

/-- **Step 2 of Theorem 9.4.** If the predictor has the advantage `2 ε`, then about `ε⁻²` questions find the key with
probability about `ε³`. -/
theorem le_success_attackKey {uncode : (ι → ZMod 2) → K} (inverse : ∀ k, uncode (code k) = k) {h : ℕ} {ε : ℝ}
    (hε : 0 < ε) (enough : 2 * Fintype.card ι ≤ 2 ^ h * ε ^ 2)
    (advantage : 2 * ε ≤ (E.protocol code m).advantage eve / m) :
    ε ≤ 2 ^ (h + 1) * E.success (E.attackKey code eve uncode h) :=
  calc ε ≤ (unif (A × B)).ex fun c => agreement (E.predictor code eve (E.view c)) (code (E.key c)) - (1 / 2 + ε) := by
        rw [Law.ex_sub, agreement_predictor, Law.ex_const]
        linarith
    _ ≤ _ := by
        rw [success, ← Law.ex_const_mul]
        refine Law.ex_mono _ fun c => (goldreich_levin h _ _ hε enough).trans ?_
        rw [attackKey, Law.pr_map]
        exact mul_le_mul_of_nonneg_left (Law.pr_mono _ fun w hw => by rw [hw, inverse]) (by positivity)

end MerklePuzzles.Merkle.Exchange
