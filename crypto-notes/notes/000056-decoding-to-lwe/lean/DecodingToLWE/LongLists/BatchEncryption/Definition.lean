import DecodingToLWE.LongLists.Formulas
import DecodingToLWE.LongLists.Pseudodensity

/-! # Encryption with a short key (our variant of the statement of Lemma 9.2)

This is where the two halves of Section 9 meet: `BatchEncryption` builds such a scheme, and `GarbledProgram` garbles its
decryption. There is a message for each segment of the key and each value of that segment, and a key opens only the messages for
its own values. -/

noncomputable section
namespace DecodingToLWE
local notation "𝔽" => ZMod 2

/-- A one-time batch encryption scheme, whose messages have bits indexed by `Bit`. The key has `g` segments with at most `M`
values each, decryption has the given depth, and the scheme resists attacks of size `L`. -/
structure BatchEncryption [Subroutines] (g : ℕ) (Bit : Type) (depth M L : ℕ) where
  (Seg Ct : Type)
  [finite : Fintype Seg]
  [layout : Layout Ct]
  key : Law (Fin g → Seg)
  /-- The ciphertext. It depends only on the key and the messages that the key opens, which is the paper's (Hiding). -/
  enc : (Fin g → Seg) → (Fin g → Bit → 𝔽) → Law Ct
  /-- A ciphertext that holds nothing. -/
  empty : Law Ct
  dec : Ct → (Fin g → Seg) → Fin g → Bit → 𝔽
  short : Fintype.card Seg ≤ M
  shallow : ∀ j i, Shallow depth (dec · · j i)
  /-- The paper has 0.9, but any constant will do. -/
  correct : ∀ x μ, 1 / 5 ≤ (enc x μ).pr (dec · x = μ)
  /-- This takes the place of (Pseudorandomness) and (Perfect-secrecy). -/
  secure : ∀ μ : Seg → Fin g → Bit → 𝔽, Pseudodense (1 / 2) (key >>= fun x => enc x fun j => μ (x j) j) empty L

attribute [instance] BatchEncryption.finite BatchEncryption.layout

end DecodingToLWE
