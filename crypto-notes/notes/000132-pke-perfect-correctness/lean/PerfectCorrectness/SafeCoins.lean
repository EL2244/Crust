import PerfectCorrectness.Parameters

/-!
# Coins with which a majority never fails

A scheme fails or not depending on its input and on the coins of its two parties. This file says what we want from the coins
of many copies of it. The file `OneKey` constructs such coins.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Finset

/-- One key of `κ n` bits gives a party `m (κ n)` coins for each of `N n` copies, and these look like fresh coins. -/
structure TiedCoins (κ N m : ℕ → ℕ) where
  coins : ∀ n, Str (κ n) → Fin (N n) → Str (m (κ n))
  efficient : Efficient coins
  pseudorandom : Indistinguishable (fun n => law (coins n)) fun n => unif (Fin (N n) → Str (m (κ n)))

open Classical in
/-- `Fails l x r r'` says that a scheme, at the security parameter `l`, fails on the input `x` when the sender has the
coins `r` and the receiver has `r'`. Safe coins make fewer than half of the copies fail, whatever the input and the two
keys are. The copies run at the security parameter `κ n`. -/
structure SafeCoins (κ : ℕ → ℕ) {X : ℕ → Type} {m m' : ℕ → ℕ} (Fails : ∀ l, X l → Str (m l) → Str (m' l) → Prop) where
  copies : ℕ → ℕ
  ptime_copies : PTime enc copies
  sender : TiedCoins κ copies m
  receiver : TiedCoins κ copies m'
  minority : ∀ n x k k', 2 * #{i | Fails (κ n) x (sender.coins n k i) (receiver.coins n k' i)} < copies n

end PerfectCorrectness
