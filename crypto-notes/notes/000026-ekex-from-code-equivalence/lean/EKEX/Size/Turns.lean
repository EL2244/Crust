import EKEX.Definitions.Run

/-! # The turn in which each bit is sent

An encoding is of use to the parties only if the sender can write each message when its turn comes, and the receiver can read it at once. -/

noncomputable section
namespace EKEX
open Complexity

/-- Each output bit depends only on input bits that are not later than itself. -/
def Causal {A B : Type} (inputTime : A → ℕ) (outputTime : B → ℕ) (f : (A → Bool) → B → Bool) : Prop :=
  ∀ x y j, (∀ i, inputTime i ≤ outputTime j → x i = y i) → f x j = f y j

/-- In round `r` Alice sends message `2 r`, and Bob message `2 r + 1`. -/
def Schedule.turn (S : Schedule) (p : ℕ) [Modulus p] : ∀ r, Idx (S.Past p r) → ℕ
  | 0 => fun _ => 0
  | r + 1 => Sum.elim (turn S p r) (Sum.elim (fun _ => 2 * r) fun _ => 2 * r + 1)

/-- Then come Alice's last commitment, Bob's cosets, Alice's samples, and Bob's decisions. In eKEX these make 244 messages, and the
confirmation is the 245th. -/
def Parameters.turnInRun (P : Parameters) : Idx P.View → ℕ
  | .inl past => P.schedule.turn 37 P.last past
  | .inr (.inl _offer) => 2 * P.last
  | .inr (.inr (.inl _cosets)) => 2 * P.last + 1
  | .inr (.inr (.inr (.inl _samples))) => 2 * P.last + 2
  | .inr (.inr (.inr (.inr _kept))) => 2 * P.last + 3

/-- The runs in which the roles are swapped are one turn behind, so that one party sends in all even turns and the other in all odd
ones. -/
def Parameters.turn (P : Parameters) (swap : Bool) (i : Idx (P.protocol swap).Messages) : ℕ :=
  P.turnInRun i.2 + if swap then (Fin.modNat i.1).val else 0

end EKEX
