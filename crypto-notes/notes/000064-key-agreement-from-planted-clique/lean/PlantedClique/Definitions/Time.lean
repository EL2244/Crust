import Mathlib
import Shared.Cryptography.Definitions.KeyAgreement

/-!
# Key agreement in a given time

The shared library's `KeyAgreementIn R L` asks for a protocol that agrees on a bit in polynomial time and at most `R n`
messages, and is correct and secure at the level `L`. This file has the same notion with an explicit bound on the time.
The security parameter, the paper's λ, is called `n`. Machines read and write data in that library's encoding, in which
a string of `c` bits takes about `c²` cells; this only makes a bound on the time harder to meet.
-/

noncomputable section

namespace PlantedClique

open Complexity Cryptography Filter

/-- One Turing machine computes `f` from `n` in unary, a party's coins and at most `R n` messages, within `t n`
steps. -/
def TurnIn {A M Y : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (M n)] [∀ n, Coded (Y n)] (t R : ℕ → ℕ)
    (f : ∀ n, A n → List (M n) → Y n) : Prop :=
  ∃ machine : TuringMachine, ∀ n coins heard, heard.length ≤ R n →
    machine.Outputs (encode (n, coins, heard)) (encode (f n coins heard)) (t n)

/-- The secret of each party consists of `c n` fair coins. It takes at most `t n` steps to compute the numbers of coins
and of messages, any one message, or a key. -/
structure PartiesTake {c m : ℕ → ℕ} (t : ℕ → ℕ) (P : ∀ n, Protocol (Str (c n)) (Str (c n)) (Str (m n)) F2) : Prop where
  fair : ∀ n, (P n).secretA = unif _ ∧ (P n).secretB = unif _
  sizes : ∃ machine : TuringMachine, machine.ComputesIn (fun n => (c n, (P n).messages)) t
  sayA : TurnIn t (fun n => (P n).messages) fun n => (P n).sayA
  sayB : TurnIn t (fun n => (P n).messages) fun n => (P n).sayB
  keyA : TurnIn t (fun n => (P n).messages) fun n => (P n).keyA
  keyB : TurnIn t (fun n => (P n).messages) fun n => (P n).keyB

/-- Some protocol agrees on a bit in `O(T n)` steps altogether and at most `R n` messages, and is correct and secure at
the level `L`. -/
def KeyAgreementInTime (T R : ℕ → ℕ) (L : Level) : Prop :=
  ∃ (c m t : ℕ → ℕ) (P : ∀ n, Protocol (Str (c n)) (Str (c n)) (Str (m n)) F2),
    PartiesTake t P ∧ (fun n => (((P n).messages + 1) * t n : ℝ)) =O[atTop] (fun n => (T n : ℝ)) ∧
    (∀ n, (P n).messages ≤ R n) ∧ L fun n S ε => (P n).error ≤ ε ∧ (P n).Secure S ε

end PlantedClique
