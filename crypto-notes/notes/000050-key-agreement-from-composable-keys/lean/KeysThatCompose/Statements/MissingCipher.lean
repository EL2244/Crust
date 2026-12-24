import KeysThatCompose.Definitions
import Shared.Cryptography.Definitions.Queries

/-! # The missing cipher: what a designer has to do -/

namespace KeysThatCompose
open Complexity Cryptography Filter

/-- **The three rules.** Round functions `r i` are the encryptions under the swaps of neighbors, for one and only one
action of the permutations, exactly if each undoes itself, adjacent ones satisfy `r s r = s r s`, and distant ones
commute. -/
def ThreeRules : Prop :=
  ∀ (n : ℕ) (X : Type) (r : Fin n → X → X),
    (∃! _ : MulAction (Key (n + 1)) X, ∀ i x, Equiv.swap i.castSucc i.succ • x = r i x) ↔
      (∀ i, r i ∘ r i = id) ∧ (∀ i j, i.val + 1 = j.val → r i ∘ r j ∘ r i = r j ∘ r i ∘ r j) ∧
        ∀ i j, i.val + 2 ≤ j.val → r i ∘ r j = r j ∘ r i

/-- **Only the rounds have to be designed.** A cipher is efficient as soon as encryption under the swaps of neighbors
is. -/
def EfficientRoundsSuffice : Prop :=
  ∀ C : ∀ n, Cipher (Key n), (PolyTime fun n => (C n).length) →
    (Efficient fun n (p : Fin n × (C (n + 1)).Block) => Equiv.swap p.1.castSucc p.1.succ • p.2) → Cipher.IsEfficient C

/-- **The demands are consistent in an ideal model.** Every permutation has a random name, and an oracle encrypts the
name of `y` under `h` to the name of `h * y`. An attacker with `t` known pairs, `q` queries and unlimited time is
unlikely to find the key until `t + q` is about `√(n!)`. No other key works here, even on a single block. -/
def RandomNamesResistKeyRecovery : Prop :=
  ∀ (n t q : ℕ) (A : (Fin t → Key n × Key n) → QueryAlg (Key n × Key n) (Key n) (Key n)), (∀ p, (A p).AtMost q) →
    ((unif (Equiv.Perm (Key n) × Key n × (Fin t → Key n))).pr fun (name, g, y) =>
      (A fun i => (name (y i), name (g * y i))).run (fun (h, x) => name (h * name.symm x)) = g) ≤
        (2 * (t + q) + 1) ^ 2 / n.factorial

/-- **Half as many plaintexts as letters are too few.** With `n / 2` in place of `161 n`, the assumption of the main
theorem is unconditionally true of some efficient cipher, namely the substitution cipher. The theorem would then say
outright that key agreement exists. -/
def HalfAsManyPlaintextsAsLetters : Prop :=
  ∃ (C : ∀ n, Cipher (Key n)) (ν : ∀ n, Law (C n).Block), Cipher.IsEfficient C ∧ Samplable ν ∧
    ∀ᶠ n in atTop, ∀ S, ResistsKeyRecovery (Key n) (plaintexts (Key n) (ν n)) (n / 2) S

end KeysThatCompose
