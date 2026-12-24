import OneWayActions.Definitions.KeyAgreement
import OneWayActions.Definitions.Actions
import OneWayActions.Definitions.ZeroKnowledge
import OneWayActions.Definitions.BlackBox
import OneWayActions.Definitions.LinearGroups

/-!
# A one-way group action is not enough for key agreement: the statements

Throughout, *hardness `S`* means that circuits of size `S` have success probability or advantage at most `1 / S`.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Filter MatrixGroups
open Matrix.SpecialLinearGroup (toGL)

/-! ## The three assumptions of Theorem 1.1 -/

namespace Oracle
variable (O : Oracle) (S : ℕ → ℝ)

/-- (a) An efficient action of the symmetric group is one-way and pseudorandom, and every orbit has small probability. -/
def HasHardAction : Prop :=
  ∃ A : ∀ n, Action (Equiv.Perm (Fin n)), Action.IsEfficient O A ∧
    ∀ᶠ n in atTop, (A n).OneWay O (S n) ∧ (A n).Pseudorandom O (S n) ∧ ∀ x, (A n).orbitMass x ≤ 1 / S n

/-- (b) An efficient injective function on `𝔽₂ⁿ` is one-way, although `f (u + v)` is easy to compute from `f u` and
`f v`. -/
def HasHomomorphicOneWayFunction : Prop :=
  ∃ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)) (add : ∀ n, Str (m n) × Str (m n) → Str (m n)),
    PolyTime m ∧ O.Efficient f ∧ O.Efficient add ∧
    (∀ n, (f n).Injective) ∧ (∀ n u v, add n (f n u, f n v) = f n (u + v)) ∧
    ∀ᶠ n in atTop, O.HardToSolve (S n) (law (f n)) fun y v => f n v = y

/-- (c) A language in NP has a statistical zero-knowledge proof, and yes-instances that are sampled together with their
witnesses are hard to tell from samples that are almost always no-instances. -/
def HasHardLanguage : Prop :=
  ∃ (R : WitnessRelation) (yes : ∀ n, Law (Str (R.instanceLength n) × Str (R.witnessLength n)))
    (no : ∀ n, Law (Str (R.instanceLength n))),
    O.Checks R ∧ O.InSZK R.language ∧ O.Samples yes ∧ O.Samples no ∧ (∀ n, ∀ p ∈ (yes n).support, R.holds n p) ∧
    ∀ᶠ n in atTop, ((no n).pr fun x => ⟨n, x⟩ ∈ R.language) ≤ 1 / S n ∧
      O.HardToDistinguish (S n) ((yes n).map Prod.fst) (no n)

/-- All three assumptions hold, with exponential hardness. -/
def HasAllThree : Prop :=
  ∃ c : ℝ, 0 < c ∧ let S (n : ℕ) : ℝ := 2 ^ (c * n)
    O.HasHardAction S ∧ O.HasHomomorphicOneWayFunction S ∧ O.HasHardLanguage S

end Oracle

namespace Statements

/-! ## The main theorem -/

/-- **Theorem 1.1.** Relative to one oracle, every key agreement protocol is broken in polynomial time, and yet there are
a one-way action of the symmetric group, a homomorphic one-way function, and a hard language in NP and SZK. -/
def Main : Prop := ∃ O : Oracle, O.BreaksEveryProtocol ∧ O.HasAllThree

/-- **No relativizing proof** derives key agreement or public-key encryption from these assumptions, even from all three
together. -/
def NoRelativizingProof : Prop := ¬∀ O : Oracle, O.HasAllThree → O.HasKeyAgreement ∨ O.HasEncryption

/-! ## No black-box construction

A black-box construction has to work for every implementation of its assumption, whether that is efficient or not. It is
given the algorithms as black boxes, and it knows the lengths of points, values, instances and messages. -/

/-- A black-box construction from assumption (a). It is given the action and a sampler of points. -/
def BlackBoxFromActions : Prop :=
  ∀ (A : ∀ n, Action (Equiv.Perm (Fin n))) (sampler : Sampler fun n => (A n).points), (PolyTime fun n => (A n).length) →
    GivesPublicKeys [boxOf fun n (p : Equiv.Perm (Fin n) × Str (A n).length) => (A n).act p.1 p.2, boxOf sampler.run]
      fun O n S => (A n).OneWay O S ∧ (A n).Pseudorandom O S ∧ ∀ x, (A n).orbitMass x ≤ 1 / S

/-- A black-box construction from assumption (b). It is given the function and the addition of its values. -/
def BlackBoxFromHomomorphisms : Prop :=
  ∀ (m : ℕ → ℕ) (f : ∀ n, Str n → Str (m n)) (add : ∀ n, Str (m n) × Str (m n) → Str (m n)),
    PolyTime m → (∀ n, (f n).Injective) → (∀ n u v, add n (f n u, f n v) = f n (u + v)) →
    GivesPublicKeys [boxOf f, boxOf add] fun O n S => O.HardToSolve S (law (f n)) fun y v => f n v = y

/-- A black-box construction from assumption (c). It is given the test of witnesses, the two samplers, and the verifier and
the simulator of the zero-knowledge proof. -/
def BlackBoxFromLanguages : Prop :=
  ∀ (R : WitnessRelation) (yes : ∀ n, Law (Str (R.instanceLength n) × Str (R.witnessLength n)))
    (no : ∀ n, Law (Str (R.instanceLength n))) (drawYes : Sampler yes) (drawNo : Sampler no) (Z : ProofSystem R.language),
    PolyTime R.instanceLength → PolyTime R.witnessLength → (∀ n, ∀ p ∈ (yes n).support, R.holds n p) →
    GivesPublicKeys ([boxOf R.holds, boxOf drawYes.run, boxOf drawNo.run] ++ Z.boxes) fun O n S =>
      ((no n).pr fun x => ⟨n, x⟩ ∈ R.language) ≤ 1 / S ∧ O.HardToDistinguish S ((yes n).map Prod.fst) (no n)

/-- **Neither key agreement nor public-key encryption has a fully black-box construction** from any of the three
assumptions. -/
def NoBlackBoxConstruction : Prop := ¬BlackBoxFromActions ∧ ¬BlackBoxFromHomomorphisms ∧ ¬BlackBoxFromLanguages

/-! ## Other groups, and the exponent for the symmetric group -/

/-- What the cases of Theorem 6.1 have in common. Whatever function is `given` in advance, some oracle computes it, makes an
action of the groups `G n` efficient, breaks every protocol, and satisfies the `claim`. -/
def Separation (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Coded (G n)] (claim : Oracle → (∀ n, Action (G n)) → Prop) : Prop :=
  ∀ given : Oracle, ∃ O : Oracle, ∃ A, O.Computes given ∧ Action.IsEfficient O A ∧ O.BreaksEveryProtocol ∧ claim O A

/-- **Theorems 5.1 and 6.1(a).** For all large `n`, a free action of `Sₙ` with `2 ^ r n` orbits of equal probability is
one-way and pseudorandom, with hardness `2 ^ (n / 300)`. This says a little more than either theorem: the first has that
exponent for infinitely many `n`, and the second has some exponent for all large `n`. -/
def SymmetricGroups : Prop :=
  ∀ r : ℕ → ℕ, (∀ n ≥ 2, 1 ≤ r n ∧ 2 * r n ≤ n) →
    Separation (fun n => Equiv.Perm (Fin n)) fun O A => ∀ᶠ n : ℕ in atTop,
      (A n).Free ∧ (∀ x ∈ (A n).points.support, (A n).orbitMass x = 1 / 2 ^ r n) ∧
      (A n).OneWay O (2 ^ (n / 300 : ℝ)) ∧ (A n).Pseudorandom O (2 ^ (n / 300 : ℝ))

/-- A separation in which the action is one-way and pseudorandom with hardness `S n`, has no orbit of probability above
1/2, and is easy to invert within the subgroups in `C`. -/
def SeparationWithEasySubgroups (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)]
    [∀ n, Bits (G n)] (S : ℕ → ℝ) (C : ∀ n, Subgroup (G n) → Prop) : Prop :=
  Separation G fun O A => Action.InvertsWithin O A C ∧
    ∀ᶠ n in atTop, (A n).OneWay O (S n) ∧ (A n).Pseudorandom O (S n) ∧ ∀ x, (A n).orbitMass x ≤ 1 / 2

/-- **Theorem 6.1(b).** Over a field with `q` elements, however these are written, actions of `SLₙ(q)`, `GLₙ(q)` and
`GLₙ(q)³` can have hardness `q ^ (n / c)` without giving key agreement, even though they are easy within every subgroup
that is solvable, is monomial, or preserves a subspace of middle dimension. For `GLₙ(q)³` it is enough that the projection of
the subgroup to one factor is of such a kind. -/
def LinearGroups : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F], (bitsOf : F → _).Injective →
    let S (n : ℕ) : ℝ := Fintype.card F ^ (n / c)
    SeparationWithEasySubgroups (fun n => SL(n, F)) S (fun _ H => IsEasy (H.map toGL)) ∧
    SeparationWithEasySubgroups (fun n => GL (Fin n) F) S (fun _ H => IsEasy H) ∧
    SeparationWithEasySubgroups (fun n => Fin 3 → GL (Fin n) F) S fun _ H => ∃ i, IsEasy (H.map (Pi.evalMonoidHom _ i))

/-- **Theorem 6.1(c).** An action of `GLₙ(q)` on one free orbit can be one-way, and pseudorandom on `n ^ (1 - e)` samples,
with hardness `2 ^ Ω(n ^ e)`, without giving key agreement. -/
def ManySamples : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F], (bitsOf : F → _).Injective → ∀ e : ℝ, 0 < e → e < 1 →
    ∃ c : ℝ, 0 < c ∧ Separation (fun n => GL (Fin n) F) fun O A => ∀ᶠ n : ℕ in atTop,
      (A n).Free ∧ (∃ x, (A n).points = law fun g => (A n).act g x) ∧
      (A n).OneWay O (2 ^ (c * n ^ e)) ∧ (A n).PseudorandomOn O (2 ^ (c * n ^ e)) ⌊(n : ℝ) ^ (1 - e)⌋₊

end Statements
end OneWayActions
