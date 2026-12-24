import SpnFromLpn.Explicit
import SpnFromLpn.Scales
import SpnFromLpn.Statements

/-!
# The main theorems

The round keys negate every wire at random, so all that an SPN offers are the keyed gates of `Keyed/Circuit`. The proof
follows the paper, with one file for each step.

* `Decoder`: random shuffles contain a program that cancels a few unseen errors.
* `WeakPRF`: so, under LPN, shuffling and cutting a deck is a weak pseudorandom function.
* `Tree`: so a tree of decks, made of keyed gates, shuffles its root by a pseudorandom function of an address.
* `Feistel`: so a Feistel network is secure, if its round function contains such a tree.
* `Belt`: an SPN can run that network by carrying its registers past a row of S-boxes.

`Cipher` puts these together into one bit permutation, `wiring N`, and `Explicit` shows that it can be printed in polynomial
time. The cipher contains trees of many heights and LPN dimensions, which are called its scales. The last step is to choose
one that suits the size of the attacker (`Scales`).
-/

namespace SpnFromLpn
open Cryptography

/-- **Theorem 1.1.** -/
theorem main : Main := by
  obtain ⟨C, secure⟩ := secure_of_scales
  refine ⟨2 * C, words, wiring, wiring_explicit, fun η low hard R rounds c => ?_⟩
  have scales := polynomial_scale C low hard
  exact secure rounds scales (scales c)

/-- **Theorem 9.19.** -/
theorem more_security : MoreSecurity := by
  obtain ⟨C, secure⟩ := secure_of_scales
  refine ⟨2 * C, words, wiring, wiring_explicit, fun η R rounds => ⟨fun low hard c => ?_, fun β pos low => ?_⟩⟩
  · exact secure rounds (polynomial_scale C low hard) (polynomial_scale C low hard c)
  have polynomial := polynomial_scale C (lowNoise_of_le_rpow _ pos low)
  refine ⟨fun hard c => ?_, fun hard => ?_⟩
  · exact secure rounds (polynomial (Quasipolynomially.polynomially hard (monotonic_lpnHard η)))
      (quasipolynomial_scale C pos low hard c)
  · obtain ⟨c, pos, scales⟩ := subexponential_scale C pos low hard wiring_explicit.short
    exact ⟨c, pos, secure rounds (polynomial (Subexponentially.polynomially hard (monotonic_lpnHard η))) scales⟩

end SpnFromLpn
