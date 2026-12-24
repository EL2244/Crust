import LogDepthKeys.Circuits.Depth

/-! # Conversations

A conversation records who says what and when, as a function of the coins, without naming any gates. -/

noncomputable section

namespace LogDepthKeys

open Complexity

def Party.other : Party → Party
  | .alice => .bob
  | .bob => .alice

instance : Fintype Party := ⟨{.alice, .bob}, fun p => by cases p <;> simp⟩

@[simp] theorem Party.card : Fintype.card Party = 2 := by decide

@[simp] theorem Party.other_other (p : Party) : p.other.other = p := by cases p <;> rfl

/-- Every coin belongs to a party, every bit that is sent to a message, and every message has a sender. That each sender
can compute what it says is not part of the definition. `Conversation.exists_protocol` asks for it. -/
structure Conversation where
  Coin : Type
  /-- The positions in the transcript. -/
  Bit : Type
  [coinFintype : Fintype Coin]
  [bitFintype : Fintype Bit]
  owner : Coin → Party
  messages : ℕ
  sender : ℕ → Party
  /-- The message to which a bit belongs. -/
  turn : Bit → ℕ
  turn_lt : ∀ i, turn i < messages
  transcript : (Coin → F2) → Bit → F2

attribute [instance] Conversation.coinFintype Conversation.bitFintype

namespace Conversation

variable (C : Conversation)

/-- The coins of a party. -/
def coinsOf (p : Party) : Set ((C.Coin → F2) → F2) := (fun c r => r c) '' {c | C.owner c = p}

/-- What a party can compute from its coins in depth `D`, before the conversation starts. -/
def prepared (p : Party) (D : ℕ) : Set ((C.Coin → F2) → F2) := {f | HasDepth (C.coinsOf p) D f}

/-- The bits of the first `j` messages. -/
def heard (j : ℕ) : Set ((C.Coin → F2) → F2) := (fun i r => C.transcript r i) '' {i | C.turn i < j}

/-- The protocol `P` holds this conversation, up to the names of the coins and of the bits. -/
structure IsHeldBy (P : Protocol) (coin : C.Coin ≃ Fin P.coins) (bit : Fin P.length ≃ C.Bit) : Prop where
  messages : P.messages = C.messages
  sender : ∀ j < C.messages, P.party j = C.sender j
  owner : ∀ c, P.owner (.input (coin c)) = C.owner c
  turn : ∀ i, P.turn (P.sent i) = C.turn (bit i)
  transcript : ∀ r i, P.transcript r i = C.transcript (fun c => r (coin c)) (bit i)

end Conversation

end LogDepthKeys
