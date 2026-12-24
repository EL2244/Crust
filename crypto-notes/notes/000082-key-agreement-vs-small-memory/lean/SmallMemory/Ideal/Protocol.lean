import SmallMemory.Protocol
import SmallMemory.Levels.Definitions

/-!
# The ideal protocol (Section 6.1)

Bob's injections and tokens are uniform, and independent of each other and of the hash.
-/

noncomputable section
namespace SmallMemory
variable {n h : ℕ}

instance (n h t : ℕ) : Nonempty (ZMod (size n h t) ↪ ZMod (size n h (t + 1))) :=
  Function.Embedding.nonempty_of_card_le (by simpa only [ZMod.card] using size_le_size_succ t)

/-- `ω`, the injections and the tokens of all vertices. -/
abbrev IdealSecrets (n h : ℕ) :=
  ∀ t : Fin (h + 1), LevelSecrets (Fin (width n h t)) (ZMod (size n h t)) (ZMod (size n h (t + 1))) (Word n)

/-- The same as `Secrets`. The values outside the tree play no part in the protocol. -/
def IdealSecrets.secrets (ω : IdealSecrets n h) : Secrets n h where
  name t v i := if inside : t < h + 1 ∧ v < width n h t then (ω ⟨t, inside.1⟩).1 ⟨v, inside.2⟩ i else 0
  token t v a := if inside : t < h + 1 ∧ v < width n h t then (ω ⟨t, inside.1⟩).2 (⟨v, inside.2⟩, a) else 0

/-- Construction 4.2 with truly random secrets. -/
def ideal (n h : ℕ) : KeyAgreement (Input n) (Output n) (Transcript n h) := fun H => do
  let ω ← unif (IdealSecrets n h)
  let choices ← unif (Choices n h)
  pure (outcome H ω.secrets choices)

end SmallMemory
