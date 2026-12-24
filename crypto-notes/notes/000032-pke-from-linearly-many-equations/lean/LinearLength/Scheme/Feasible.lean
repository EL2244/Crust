import Shared.Cryptography.Approximate
import Shared.Cryptography.Basic

/-!
# Schemes that run in polynomial time, up to sampling errors

The paper ignores the negligible errors caused by sampling with random bits.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography

variable {α : Type} {PK SK C : α → Type} [∀ a, Coded (PK a)] [∀ a, Bits (PK a)] [∀ a, Coded (Idx (PK a))]
  [∀ a, Coded (SK a)] [∀ a, Coded (C a)] [∀ a, Bits (C a)] [∀ a, Coded (Idx (C a))]

/-- Given the code `e a`, the three algorithms run in polynomial time, and they sample to any desired precision. -/
structure Feasible (e : α → Tree) (E : ∀ a, Encryption (PK a) (SK a) F2 (C a)) : Prop where
  gen : PApprox e fun a => (E a).gen
  enc : PApprox (ext e fun a => PK a × F2) fun p => (E p.1).enc p.2.1 p.2.2
  dec : PTime (ext e fun a => SK a × C a) fun p => (E p.1).dec p.2.1 p.2.2
  keys : PSpace e PK
  ciphertexts : PSpace e C

end LinearLength
