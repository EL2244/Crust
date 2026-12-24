import LogDepthKeys.Statements

/-!
# A puzzle that is quicker to make than to solve (Section 2, Remark 9.4)

The maker draws uniform strings `x₁, …, xᵣ` and publishes `x₁, x₂ + d₁ x₁, …, xᵣ + dᵣ₋₁ xᵣ₋₁`. Her secret is `dᵣ xᵣ`.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Filter Real

/-- A chain of links whose last output has `m` bits. A link consists of a string and a public map `d`, its decoder. Each
string is as long as the output of the link before. -/
inductive Chain : ℕ → Type
  | first (ℓ : ℕ) {m : ℕ} (d : Str ℓ → Str m) : Chain m
  | link (ℓ : ℕ) {m : ℕ} (before : Chain ℓ) (d : Str ℓ → Str m) : Chain m

namespace Chain

def links {m : ℕ} : Chain m → ℕ
  | first _ _ => 1
  | link _ before _ => before.links + 1

/-- The total length of the strings, which are written one after another. -/
@[reducible] def length {m : ℕ} : Chain m → ℕ
  | first ℓ _ => ℓ
  | link ℓ before _ => before.length + ℓ

/-- The secret is the output of the last link. -/
def secret {m : ℕ} : (C : Chain m) → Str C.length → Str m
  | first _ d, x => d x
  | link _ before d, x => d (x ∘ Fin.natAdd before.length)

/-- The first string is published as it is, and each later one masked by the output of the link before. -/
def publish {m : ℕ} : (C : Chain m) → Str C.length → Str C.length
  | first _ _, x => x
  | link ℓ before _, x =>
    let earlier := x ∘ Fin.castAdd ℓ
    let last := x ∘ Fin.natAdd before.length
    Fin.append (before.publish earlier) (last + before.secret earlier)

/-- The joint distribution of the puzzle and its secret, when that is one bit. -/
def puzzle (C : Chain 1) : Law (Str C.length × F2) := law fun x => (C.publish x, C.secret x 0)

end Chain

/-- At the sizes in `I`, no circuit of logarithmic depth finds a preimage under `F` with noticeable probability. -/
def OneWayAgainstNC1 {ℓ : ℕ → ℕ} (F : ∀ n, Str (ℓ n) → Str (ℓ n)) (I : Set ℕ) : Prop :=
  ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, n ∈ I → ∀ E : Str (ℓ n) → Str (ℓ n), (∀ i, HasCircuitOfDepth (E · i) (K * logb 2 n)) →
    ((unif (Str (ℓ n))).pr fun x => F n (E (F n x)) = F n x) < 1 / n ^ K

/-- The counterpart of Theorem 1.1 for one party. -/
structure IsTimeLockPuzzle (P : ℕ → Chain 1) : Prop where
  /-- Publishing is a permutation. -/
  bijective : ∀ n, Function.Bijective (P n).publish
  /-- There are few links, and the maker evaluates them side by side. -/
  make : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (P n).links ≤ (logb 2 n) ^ (0.01 : ℝ) ∧
    HasCircuit ((P n).secret · 0) (n ^ C) (logb 2 n) ∧ ∀ i, HasCircuit ((P n).publish · i) (n ^ C) (logb 2 n + 1)
  /-- If `NC ≠ NC¹`, then at infinitely many sizes logarithmic depth finds neither the secret nor the strings. -/
  hard : Separation → ∃ I : Set ℕ, I.Infinite ∧
    HiddenFromNC1 (fun n => (P n).puzzle) I ∧ OneWayAgainstNC1 (fun n => (P n).publish) I
  /-- A solver with slightly more depth goes through the links in order. -/
  solve : ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∃ E, HasCircuit E (n ^ C) (C * (logb 2 n) ^ (1.01 : ℝ)) ∧
    ∀ x, E ((P n).publish x) = (P n).secret x 0

/-- **The puzzle.** If `NC ≠ NC¹`, then at infinitely many sizes it is a one-way permutation with a hard-core bit
against logarithmic depth. -/
def Puzzle : Prop := ∃ P : ℕ → Chain 1, IsTimeLockPuzzle P

/-- **Solving the puzzle computes the hard function** (Section 2.4). This is the counterpart of Theorem 6.1, and needs
no assumption. Every input of `f` can be disguised so that it is distributed exactly as an honest puzzle. -/
def PuzzleReduction : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (ℓ : ℕ) (f : Str ℓ → F2), HasCircuit f (2 ^ u) ((u : ℝ) ^ (1 + c)) →
    ∃ P : Chain 1,
      (P.links ≤ (u : ℝ) ^ (0.01 : ℝ) ∧ HasCircuit (P.secret · 0) (2 ^ (C * u)) u ∧
        ∀ i, HasCircuit (P.publish · i) (2 ^ (C * u)) (u + 1)) ∧
      Disguises P.puzzle f 0 ∧
      ∃ E, HasCircuit E (2 ^ (C * u)) (C * (u : ℝ) ^ (1.01 : ℝ)) ∧ ∀ x, E (P.publish x) = P.secret x 0

end LogDepthKeys
