import Mathlib
import Shared.Complexity.Definitions.Netlist
import Shared.Probability.Definitions

/-!
# Protocols, gaps, and a hard function

Everyone is a Boolean circuit whose gates may compute any of the 16 functions of two bits, with no limit on depth or
fan-out. The shared library describes such a circuit as data (`Gates`), and writes `HasCirc f S` when some circuit with
at most `S` gates computes `f`.
-/

noncomputable section
namespace ConcreteGap
open Complexity

/-! ## Protocols -/

/-- The two parties. -/
abbrev Party : Type := Bool

/-- The first party. -/
abbrev alice : Party := false

/-- The second party. -/
abbrev bob : Party := true

/-- A protocol with keys of `k` bits is a single circuit, whose inputs are uniform coins and whose outputs are the keys
of the two parties. Each coin and each gate belongs to one party. -/
structure Protocol (k : ℕ) : Type where
  (coins gates : ℕ)
  circuit : Gates (Fin coins) (Party × Fin k) gates
  owner : Fin coins ⊕ Fin gates → Party

namespace Protocol
variable {k : ℕ} (P : Protocol k)

/-- A node is a coin or a gate. -/
abbrev Node : Type := Fin P.coins ⊕ Fin P.gates

/-- The size counts all coins and all gates of both parties. Sending a bit costs nothing more. -/
def size : ℕ := P.coins + P.gates

/-- The wire that carries a node. The only other wires are the two constants. -/
def wire : P.Node → Fin P.coins ⊕ F2 ⊕ Fin P.gates := Sum.map id Sum.inr

/-- The party `X` uses the node `v`, as an argument of a gate or as a bit of its key. -/
def Uses (X : Party) (v : P.Node) : Prop :=
  (∃ g, P.owner (.inr g) = X ∧ (P.circuit.left g = P.wire v ∨ P.circuit.right g = P.wire v)) ∨
    ∃ i, P.circuit.out (X, i) = P.wire v

/-- A node is public if the party that does not own it uses it. -/
abbrev PublicNode : Type := {v : P.Node // P.Uses (!P.owner v) v}

/-- The transcript lists the values of the public nodes, when the coins are `r`. -/
def transcript (r : Fin P.coins → F2) : P.PublicNode → F2 := fun v => v.1.elim r (P.circuit.value r)

/-- The key of the party `X`, when the coins are `r`. -/
def key (X : Party) (r : Fin P.coins → F2) : Fin k → F2 := fun i => P.circuit.run r (X, i)

/-- The two keys always agree. -/
def KeysAgree : Prop := ∀ r, P.key alice r = P.key bob r

/-- Given the transcript, no circuit with at most `S` gates guesses a bit of the key with probability above
`1/2 + ε`. -/
def Unpredictable (S : ℕ) (ε : ℝ) : Prop :=
  ∀ eve : (P.PublicNode → F2) → F2, HasCirc eve S → ∀ i,
    (unif _).pr (fun r => eve (P.transcript r) = P.key alice r i) ≤ 1 / 2 + ε

/-- Given the transcript, no circuit with at most `S` gates accepts the key and an independent uniform string with
probabilities that differ by more than `ε`. -/
def Indistinguishable (S : ℕ) (ε : ℝ) : Prop :=
  ∀ eve : (P.PublicNode → F2) × (Fin k → F2) → F2, HasCirc eve S →
    |(unif _).pr (fun r => eve (P.transcript r, P.key alice r) = 1) -
      ((unif _).prod (unif _)).pr (fun (r, u) => eve (P.transcript r, u) = 1)| ≤ ε

/-- A protocol is written out gate by gate, with numbers in unary. -/
instance : Coded (Protocol k) :=
  .comap (β := Σ c s, Gates (Fin c) (Party × Fin k) s × (Fin c ⊕ Fin s → Party))
    (fun P : Protocol k => ⟨P.coins, P.gates, P.circuit, P.owner⟩) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

end Protocol

/-- The family `P` has gap `ρ` from the size `n₀` on, at advantage `2⁻⁴⁰`: for every `n ≥ n₀` the protocol `P n` has size at
most `n`, never fails, and is secure against every circuit with fewer than `ρ n` gates. -/
def HasGap {k : ℕ} (P : ℕ → Protocol k) (ρ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n ≥ n₀, (P n).size ≤ n ∧ (P n).KeysAgree ∧
    ∀ S : ℕ, S < ρ * n → (P n).Unpredictable S (1 / 2 ^ 40) ∧ (P n).Indistinguishable S (1 / 2 ^ 40)

/-! ## A hard function

A statement about *some* polynomial-time function would say nothing at a concrete length, since finitely many lengths
can be filled with random truth tables. So the function is written down. It is a chain of look-ups in a Reed–Solomon
encoding of a long string, in which each answer is the address for the next. -/

/-- At every length `N ≥ N₀`, every circuit with at most `C N` gates agrees with `f` on at most a fraction
`1/2 + 2⁻⁴⁰` of the inputs. -/
def HardOnAverage (f : List F2 → F2) (C : ℝ) (N₀ : ℕ) : Prop :=
  ∀ N ≥ N₀, ∀ S : ℕ, S ≤ C * N → ∀ A : (Fin N → F2) → F2, HasCirc A S →
    (unif _).pr (fun x => A x = f (List.ofFn x)) ≤ 1 / 2 + 1 / 2 ^ 40

open Polynomial Finset

/-- The polynomial over `F₂` whose coefficients are the bits of `x`, beginning with the constant one. -/
def toPolynomial (x : List F2) : F2[X] := ofFn x.length x.get

/-- Cut `t` into pieces of `2d` bits, and take these as the coefficients of a polynomial over `F₂[X] / (X²ᵈ + Xᵈ + 1)`.
The result is the value of this polynomial at `ξ`. If `d` is a power of three, the quotient is a field. -/
def lookUp (d : ℕ) (t ξ : List F2) : List F2 :=
  let value := ∑ i ∈ range t.length, toPolynomial ((t.drop (2 * d * i)).take (2 * d)) * toPolynomial ξ ^ i
  (List.range (2 * d)).map (value %ₘ (X ^ (2 * d) + X ^ d + 1)).coeff

/-- The input is a seed of between `2√N` and `6√N` bits, followed by a string `t`. Look up the seed in `t`, then look up the
answer, and so on, 63 times. The first third of the result is looked up once more, and the output is the inner product of
the answer with the second third. -/
def hardFunction (x : List F2) : F2 :=
  let d := 3 ^ Nat.log 9 x.length
  let t := x.drop (6 * d)
  let σ := (lookUp (3 * d) t)^[63] (x.take (6 * d))
  ∑ i ∈ range (2 * d), (lookUp d t (σ.take (2 * d))).getD i 0 * σ.getD (2 * d + i) 0

end ConcreteGap
