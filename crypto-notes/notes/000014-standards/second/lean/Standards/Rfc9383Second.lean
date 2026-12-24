import Standards.Rfc9382Second

/-!
# RFC 9383, SPAKE2+, an Augmented Password-Authenticated Key Exchange (September 2023), second text

The group, the primitives, the framing of strings, processes and the generation of `M` and `N` are those of the
second text of RFC 9382. The Prover uses `M`, as A does there, and the Verifier uses `N`.
-/
namespace Standards.Rfc9383Second
open Rfc8032 (ascii)
open Rfc9382Second (Role Process Setting Primitives Abort framed halves SHA MAC primitives)
open Rfc9382Second.Process

/-! ## 3 Definition of SPAKE2+ -/

/-- 3: the parties. -/
@[match_pattern] abbrev Prover := Role.A
@[match_pattern] abbrev Verifier := Role.B

variable {G : Type} (S : Setting G)

/-- 3.2: the parameters `(N, r, p)` of scrypt, and the least number of bits from the PBKDF. -/
def scrypt : Nat × Nat × Nat := (32768, 8, 1)

def leastOutput (p k : Nat) : Nat := 2 * (Sec1.clog2 p + k)

/-- 3.2: `w0` and `w1` are the two digits of the output in the base that halves it, modulo `p`. -/
def scalars {n : Nat} (output : Vector Byte n) (_h : leastOutput S.p 64 ≤ 8 * n := by bound) : Fin S.p × Fin S.p :=
  (.ofNat S.p (natOfBytesBE output / 16 ^ n), .ofNat S.p (natOfBytesBE output % 16 ^ n))

def register {n : Nat} (PBKDF : Bytes → Option (Vector Byte n)) (pw : Bytes) (identity : Role → Bytes)
    (h : leastOutput S.p 64 ≤ 8 * n := by bound) : Option (Fin S.p × Fin S.p) := do
  return scalars S (← PBKDF (← framed [pw, identity Prover, identity Verifier]))

variable [Zero G] [Add G] [Sub G] [SMul Nat G] [DecidableEq G]

/-- 3.2. -/
def L (w1 : Fin S.p) : G := w1.val • S.P

/-- 3.3: what both parties have. `element` gives `M` and `N`. -/
structure Shared where
  context : Option Bytes
  identity : Role → Bytes
  element : Role → G
  w0 : Fin S.p

/-- 6: the element that a message represents, if it is in the subgroup and the cofactor does not cancel it. -/
def accept (message : Bytes) : Option G := (S.decode message).filter fun X => S.p • X = 0 ∧ S.h • X ≠ 0

namespace Shared
variable {S} (s : Shared S) {n k : Nat} (F : Primitives n k)

/-- 3.3: `X` and `Y`, from `x` and `y`. -/
def share (r : Role) (x : Fin S.p) : G := x.val • S.P + s.w0.val • s.element r

/-- 3.3: `h * (X - w0 * M)` and `h * (Y - w0 * N)`. -/
def unmasked (sender : Role) (share : G) : G := S.h • (share - s.w0.val • s.element sender)

/-- 3.3: `Z` and `V`. -/
def proverValues (w1 x : Fin S.p) (Y : G) : G × G := (x.val • s.unmasked Verifier Y, w1.val • s.unmasked Verifier Y)

def verifierValues (L : G) (y : Fin S.p) (X : G) : G × G := (y.val • s.unmasked Prover X, y.val • S.h • L)

/-- 3.3. -/
def TT (shareP shareV : G) : G × G → Option Bytes
  | (Z, V) => framed (s.context.toList ++ [s.identity Prover, s.identity Verifier] ++
      [s.element Prover, s.element Verifier, shareP, shareV, Z, V].map S.encode ++ [(S.scalar s.w0).toList])

end Shared

/-- 3.4: `K_confirmP` and `K_confirmV`, and `K_shared`. -/
def keys {n k : Nat} (F : Primitives n k) (TT : Bytes) : Option ((Role → Vector Byte k) × Vector Byte n) := do
  let K_main ← F.Hash TT
  return (halves (← F.KDF K_main [] (ascii "ConfirmationKeys") (k + k)), ← F.KDF K_main [] (ascii "SharedKey") n)

namespace Shared
variable {S} (s : Shared S) {n k : Nat} (F : Primitives n k)

/-- 3.4: `confirmP`, `confirmV` and `K_shared`. -/
def secrets (shareP shareV : G) (values : G × G) : Option (Bytes × Bytes × Vector Byte n) := do
  let (K_confirm, K_shared) ← keys F (← s.TT shareP shareV values)
  return (← F.MAC (K_confirm Prover) (S.encode shareV), ← F.MAC (K_confirm Verifier) (S.encode shareP), K_shared)

/-- 3.1: the two columns of the trace. -/
def prover (w1 x : Fin S.p) : Process Bytes Abort (Vector Byte n) := do
  let X := s.share Prover x
  send (S.encode X)
  let Y ← orAbort (accept S (← expect)) .element
  let (confirmP, confirmV, K_shared) ← orAbort (s.secrets F X Y (s.proverValues w1 x Y)) .domain
  require ((← expect) = confirmV) .confirmation
  send confirmP
  return K_shared

def verifier (L : G) (y : Fin S.p) : Process Bytes Abort (Vector Byte n) := do
  let X ← orAbort (accept S (← expect)) .element
  let Y := s.share Verifier y
  send (S.encode Y)
  let (confirmP, confirmV, K_shared) ← orAbort (s.secrets F X Y (s.verifierValues L y X)) .domain
  send confirmV
  require ((← expect) = confirmP) .confirmation
  return K_shared

end Shared

/-! ## 4 Ciphersuites -/

/-- Table 1: the functions of a ciphersuite. -/
abbrev suite (f : SHA) (m : MAC) := primitives f m (f.half + f.half)

end Standards.Rfc9383Second
