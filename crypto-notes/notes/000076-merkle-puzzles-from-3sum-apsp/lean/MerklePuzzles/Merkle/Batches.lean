import MerklePuzzles.Definitions.Construction.Merkle
import MerklePuzzles.Merkle.Planting

/-!
# Batches

The error of a batch is at most the sum of the errors of its copies. An attacker who finds all the keys of a batch gives
an attacker on one copy, who succeeds on the keys that are hard to find (Step 3 of Theorem 9.4). The paper goes on to
repeat this attacker until she has a constant probability of success. Here she is called once.
-/

noncomputable section
namespace MerklePuzzles.Merkle.Exchange

variable {A B Q R K : Type} (E : Exchange A B Q R K)

/-- The two messages, when the parties' coins are `c`. -/
def view (c : A × B) : Q × R := (E.ask c.1, (E.answer (E.ask c.1, c.2)).1)

/-- Bob's key. -/
def key (c : A × B) : K := (E.answer (E.ask c.1, c.2)).2

/-- Alice has the same key. -/
def Agree (c : A × B) : Prop := E.keep (c.1, (E.view c).2) = E.key c

variable [Finite A] [Nonempty A] [Finite B] [Nonempty B] {m : ℕ}

/-- The probability that the two keys differ. -/
def error : ℝ := (unif (A × B)).pr (¬ E.Agree ·)

/-- The probability that the attacker finds Bob's key from the messages. -/
def success (attacker : Q × R → Law K) : ℝ := (unif (A × B)).ex fun c => (attacker (E.view c)).pr (· = E.key c)

/-- The same, counting only the keys that are `hard`. -/
def successOn (hard : K → Prop) (attacker : Q × R → Law K) : ℝ :=
  (unif (A × B)).ex fun c => (attacker (E.view c)).pr fun k => hard (E.key c) ∧ k = E.key c

/-- The union bound over the copies. -/
theorem error_batch : (E.batch m).error ≤ m * E.error := by
  rw [error, ← pr_unif_equiv (Equiv.arrowProdEquivProdArrow ..)]
  calc _ ≤ (unif (Fin m → A × B)).pr fun c => ∃ t, ¬ E.Agree (c t) :=
        Law.pr_mono _ fun c differ => not_forall.1 fun all => differ (funext all)
    _ ≤ Fintype.card (Fin m) * E.error := Law.pr_exists_le_card_mul_const _ fun t => by
        rw [unif_fun, Law.pr_pi_apply (fun _ => unif (A × B)) t (¬ E.Agree ·), error]
    _ = _ := by rw [Fintype.card_fin]

variable [NeZero m] (attacker : (Fin m → Q) × (Fin m → R) → Law (Fin m → K))

/-- An attacker on one copy, from an attacker on the batch. -/
def attackOne : Q × R → Law K := oneOfMany E.view fun z => attacker (fun t => (z t).1, fun t => (z t).2)

/-- **Step 3 of Theorem 9.4.** The first term is the probability that no key of the batch is hard. -/
theorem success_batch (hard : K → Prop) :
    (E.batch m).success attacker ≤
      ((unif (A × B)).pr fun c => ¬ hard (E.key c)) ^ m + m * E.successOn hard (E.attackOne attacker) := by
  rw [success, ← ex_unif_equiv (Equiv.arrowProdEquivProdArrow ..)]
  refine le_trans (Law.ex_mono _ fun c => ?_)
    (le_oneOfMany E.view (fun z => attacker (fun t => (z t).1, fun t => (z t).2)) (fun c => hard (E.key c))
      fun c k => k = E.key c)
  exact Law.pr_mono _ fun k => congrFun

end MerklePuzzles.Merkle.Exchange
