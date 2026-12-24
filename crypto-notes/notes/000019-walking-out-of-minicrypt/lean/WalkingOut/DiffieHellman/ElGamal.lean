import WalkingOut.DiffieHellman.Groups
import WalkingOut.DiffieHellman.Hiding
import Shared.Probability.Part

/-!
# One step is ElGamal encryption

On a staircase of one step Bob has only one plan, which is Read. So there is nothing to cancel, and he never relays. If
the group is abelian, he reads Alice's bit in private, and that bit can itself be the key.
-/

noncomputable section
namespace WalkingOut.ElGamal
open Complexity Cryptography Descent MulAction
open scoped RightActions
variable {G X : Type} [Group G] [MulAction Gᵐᵒᵖ X] [DecidableEq X] (x : X) {S action : ℕ} {ε : ℝ}

/-- One encryption of the bit `a`, with Bob's secrets `g`, Alice's mask `h`, and the elements `r` that give her a fresh
pair. -/
def encryption (a : Bool) (g : G × G) (h : G) (r : G × G) : Outcome ((X × X) × X × X) :=
  let ciphertext := if a then (x <• g.1 <• h, x <• g.2 <• h) else (x <• r.1, x <• r.2)
  { view := ((x <• g.1, x <• g.2), ciphertext), alice := a, bob := ciphertext.1 = ciphertext.2 <• offsetOf g }

variable (G) in
/-- The staircase of one step, in which Bob corrects by the offset. -/
abbrev oneStep : Staircase (G × G) (X × X) 1 1 := (correctByOffset G).onPairs 1 x

/-- The one request of a run is the public key, and the one answer is the ciphertext. -/
def asEncryption (o : Outcome (Transcript 1 Unit (X × X) (Fin 1 → X × X))) : Outcome ((X × X) × X × X) :=
  ⟨((o.view.2 0).1, (o.view.2 0).2 0), o.alice, o.bob⟩

/-- A run uses only the start of Bob's route, and Alice's coins for her one answer. -/
theorem play_eq (a : Bool) (coins : (oneStep G x).AliceCoins) (plan : StairPlan 1) (g : G × G) (unused) :
    asEncryption ((oneStep G x).conversation.play (a, coins) (plan, g, unused)) =
      encryption x a g (coins 0 0).1.val.1 (coins 0 0).2 := by
  obtain rfl : plan = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨h, mask⟩ := exists_eq_of_mask _ x (coins 0 0).1
  let key := (x <• g.1, x <• g.2)
  let answer := if a then key <• (1 * (coins 0 0).1.val) else (x, x) <• (coins 0 0).2
  show Outcome.mk (key, answer) a (answer.1 <• (1 : G) = answer.2 <• offsetOf g) = _
  simp only [answer, mask, one_mul, MulOpposite.op_one, one_smul]
  rfl

variable [Finite G]

theorem ex_elGamal (φ : Outcome ((X × X) × X × X) → ℝ) : (elGamal G x).ex φ =
    (unif Bool).ex fun a => (unif (G × G)).ex fun g => (unif G).ex fun h => (unif (G × G)).ex fun r =>
      φ (encryption x a g h r) := by
  simp only [elGamal, ex_law, ex_unif_pair]
  rfl

/-- **A run of one step is an ElGamal encryption,** in every group. -/
theorem run_is_encryption : (oneStep G x).conversation.run.map asEncryption = elGamal G x := by
  have one_entry : (law fun coins : (oneStep G x).AliceCoins => coins 0 0) = unif _ :=
    (law_comp (law_apply (K := fun _ : Fin 1 => Fin 1 → (oneStep G x).H × G × G) 0) (· 0)).trans (law_apply _)
  ext φ
  rw [ex_elGamal, Conversation.run, law_map, ex_law, ex_unif_pair, ex_unif_pair]
  refine Law.ex_congr _ fun a => ?_
  -- Average over the coins that Bob does not use, and then pass to the one entry of Alice's.
  calc _ = (unif (G × G)).ex fun g => (unif (oneStep G x).AliceCoins).ex fun coins =>
          φ (encryption x a g (coins 0 0).1.val.1 (coins 0 0).2) := by
        rw [Law.ex_comm]
        simp only [ex_unif_pair, play_eq, Law.ex_const]
    _ = _ := Law.ex_congr _ fun g => by
        rw [ex_unif_comp one_entry fun c => φ (encryption x a g c.1.val.1 c.2), ex_unif_pair, unif_masks, ex_law]

/-- **Bob reads Alice's bit.** In an abelian group her mask leaves the offset unchanged. So he errs only when a fresh
pair happens to have the same offset. -/
theorem error_le [IsMulCommutative G] : error (elGamal G x) ≤ 1 / Nat.card (orbit Gᵐᵒᵖ x) := by
  rw [error, Law.pr, ex_elGamal]
  refine Law.ex_le_const _ fun a => Law.ex_le_const _ fun g => Law.ex_le_const _ fun h => ?_
  show ((unif (G × G)).pr fun r => a ≠ (encryption x a g h r).bob) ≤ _
  cases a
  · rw [← unif_prod_unif, Law.pr_prod']
    exact Law.ex_le_const _ fun r' => by simpa [encryption, mul_smul] using (pr_point_eq x (r' * offsetOf g)).le
  · have intact : x <• g.2 <• h <• offsetOf g = x <• g.1 <• h := by
      rw [op_smul_op_smul _ h, mul_comm' h, op_smul_op_smul, offsetOf, mul_assoc, mul_inv_cancel_left, op_smul_mul]
    simp [encryption, intact]

variable {x} [Bits X]

/-- **Eve does not.** To guess Alice's bit is to tell a masked pair from a fresh one. -/
theorem bit_is_hidden (hides : maskedPairs G x ≈[S, ε] unrelatedPairs G x) {E : (X × X) × X × X → Bool}
    (size : HasCirc E S) : ((elGamal G x).pr fun o => E o.view = o.alice) ≤ 1 / 2 + ε / 2 := by
  have gap : |((maskedPairs G x).pr fun v => E v) - (unrelatedPairs G x).pr fun v => E v| ≤ ε := by
    simpa using hides _ size.ofBool
  have split : ((elGamal G x).pr fun o => E o.view = o.alice) =
      (((unrelatedPairs G x).pr fun v => ¬E v) + (maskedPairs G x).pr fun v => E v) / 2 := by
    simp [Law.pr_eq, ex_elGamal, ex_unif_bool, ex_unif_pair, encryption, maskedPairs, unrelatedPairs]
  rw [split, Law.pr_not]
  linarith [(abs_le.1 gap).2]

/-- If Eve guesses Bob's bit, then she has guessed Alice's or the two differ. -/
theorem secure [IsMulCommutative G] (hides : maskedPairs G x ≈[S, ε] unrelatedPairs G x) :
    Secure (elGamal G x) S (ε + 1 / Nat.card (orbit Gᵐᵒᵖ x)) := fun E size =>
  calc ((elGamal G x).pr fun o => E o.view = o.bob)
    _ ≤ (elGamal G x).pr fun o => E o.view = o.alice ∨ o.alice ≠ o.bob := Law.pr_mono _ (by grind)
    _ ≤ ((elGamal G x).pr fun o => E o.view = o.alice) + error (elGamal G x) := Law.pr_or_le ..
    _ ≤ _ := by linarith [bit_is_hidden hides size, error_le (G := G) x, hides.nonneg]

end WalkingOut.ElGamal
