import Shared.Complexity.Definitions.Bits
import Shared.Complexity.Definitions.Encoding
import Shared.Probability.Basic

/-! # Staircases

This is all that the protocols use of a derivation: a list of gadgets with the three properties of Definition 7.1, and a
last line that anybody can read. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- Ways of writing a bit, numbered from `0` at the top to `m` at the bottom, with a round trip for each step. -/
structure Staircase (m : ℕ) (Data Memo Request Reply : Type) : Type where
  /-- With these data Bob holds line `j` with the given value. -/
  Holds : (j : ℕ) → F2 → Data → Prop
  /-- Alice writes a bit at the top. -/
  top : F2 → Law Data
  /-- The request of a given kind in round `j`, and Bob's memo of how he drew it. Kind 0 is empty and kind 1 is real. -/
  ask : (j : ℕ) → F2 → Law (Memo × Request)
  /-- Bob turns what he holds into a request, and may flip its kind. -/
  relay : F2 → Data → Law Request
  /-- Alice answers a request, given her secret. -/
  reply : F2 → Request → Law Reply
  /-- Bob uses his memo on the reply. -/
  read : Memo → Reply → Law Data
  /-- Anybody can read the last line. -/
  bottom : Data → F2
  top_holds : ∀ {v d}, d ∈ (top v).support → Holds 0 v d
  /-- **Hide.** The reply to an empty request does not depend on the secret. -/
  hide : ∀ {j r}, r ∈ (ask j 0).support → ∀ s, reply s r.2 = reply 0 r.2
  /-- **Hold.** After a real request, Bob holds the secret on the next line. -/
  hold : ∀ {j r s y d}, r ∈ (ask j 1).support → y ∈ (reply s r.2).support → d ∈ (read r.1 y).support → Holds (j + 1) s d
  /-- **Relay.** Bob cannot read what he holds, but he can send the request whose kind it is. -/
  relay_eq : ∀ {j v d}, Holds j v d → ∀ u, relay u d = (ask j (u + v)).map Prod.snd
  bottom_eq : ∀ {v d}, Holds m v d → bottom d = v

namespace Staircase
variable {m : ℕ} {D M Q R : Type} (S : Staircase m D M Q R)

/-- The two messages of round `j`, for a request of kind `u` and the secret `s`. -/
def exchange (j : ℕ) (u s : F2) : Law (Q × R) := (S.ask j u).bind fun r => (S.reply s r.2).map fun y => (r.2, y)

/-- The top takes at most `top` bits, and round `j` at most `size j`. -/
def Fits [Coded D] [Coded Q] [Coded R] (top : ℕ) (size : Fin m → ℕ) : Prop :=
  (∀ v, ∀ d ∈ (S.top v).support, codeLength d ≤ top) ∧
    ∀ (j : Fin m) u s, ∀ x ∈ (S.exchange j u s).support, codeLength x.1 + codeLength x.2 ≤ size j

end Staircase
end AnyHardCode
