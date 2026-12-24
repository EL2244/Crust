import Superlinear.Main

/-!
# Permuting is expensive (Theorem 13.3)

This is the one result that the paper takes from its companion note 000139, and it is proved in the Lean project of that note.
-/

namespace UnconditionalEncryption

/-- **Theorem 13.3.** Below every large `p` there is a word length at which no small circuit, Boolean or quantum, can guess a
random parity of the permuted words. -/
theorem permuting_is_expensive : Superlinear.GuessingIsHard := Superlinear.guessing_is_hard

end UnconditionalEncryption
