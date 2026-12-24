import Shared.Complexity.Definitions.Promise
import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Hard problems, lossy functions and the two ingredients

The definitions of the paper's sections "Problems and primitives" and "The assumption". Honest algorithms are Turing
machines, and attackers are circuits.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function

/-- A string, cut or padded on the right with zeros to `m` bits. -/
def fit {n : ℕ} (m : ℕ) (x : Str n) : Str m := fun j => if h : j.val < n then x ⟨j, h⟩ else 0

/-! ## Hardness -/

section
variable {α : Type} [Coded α]

/-- How a circuit with `s` inputs receives an instance: its code, padded with zeros. No code is a prefix of another. -/
def input (s : ℕ) (a : α) : Str s := fun j => if (encode a).getD j false then 1 else 0

/-- A task is hard if, at every large `s`, each circuit of polynomial size gives a wrong answer on some instance of
size at most `s`. -/
def NoCircuitSolves {Answer : ℕ → Type} [∀ s, Bits (Answer s)] (right : ∀ s, α → Answer s → Prop) : Prop :=
  ∀ c : ℕ, ∀ᶠ s in atTop, ∀ D : Str s → Answer s, HasCirc D (s ^ c) →
    ∃ a : α, codeLength a ≤ s ∧ ¬ right s a (D (input s a))

/-- Worst-case hardness of a decision problem. -/
def HardInWorstCase (A : PromiseProblem α) : Prop :=
  NoCircuitSolves fun _ a (answer : Bool) => (a ∈ A.yes → answer = true) ∧ (a ∈ A.no → answer = false)

/-- Two samplers, one of yes-instances and one of no-instances, have indistinguishable outputs. -/
def HardOnAverage (A : PromiseProblem α) : Prop :=
  ∃ (yes no : ℕ → Law α) (s : ℕ → ℕ), Samplable yes ∧ Samplable no ∧ PolyTime s ∧
    (∀ n, ∀ a ∈ (yes n).support, a ∈ A.yes ∧ codeLength a ≤ s n) ∧
    (∀ n, ∀ a ∈ (no n).support, a ∈ A.no ∧ codeLength a ≤ s n) ∧
    Indistinguishable (fun n => (yes n).map (input (s n))) fun n => (no n).map (input (s n))

end

/-! ## Problems about collisions -/

/-- Every value of `f` occurs exactly `d` times. -/
def Regular {X Y : Type} (d : ℕ) (f : X → Y) : Prop := ∀ x, Nat.card {x' // f x' = f x} = d

/-- The description of a circuit: its numbers of inputs and outputs, and its gates. -/
abbrev AnyCircuit : Type := Σ inputs outputs : ℕ, Netlist (Fin inputs) (Fin outputs)

/-- The function that a circuit computes. -/
def AnyCircuit.run (f : AnyCircuit) : Str f.1 → Str f.2.1 := f.2.2.run

/-- **The collision problem:** is the given circuit one-to-one or two-to-one? -/
def collisionProblem : PromiseProblem AnyCircuit where
  yes := {f | Regular 1 f.run}
  no := {f | Regular 2 f.run}
  disjoint _ one two := absurd ((one 0).symm.trans (two 0)) (by decide)

/-- It is hard in the worst case to find a collision of a circuit that satisfies the promise. -/
def CollisionsHard (promise : AnyCircuit → Prop) : Prop :=
  NoCircuitSolves fun s (f : AnyCircuit) (x : Str s × Str s) =>
    promise f → fit f.1 x.1 ≠ fit f.1 x.2 ∧ f.run (fit f.1 x.1) = f.run (fit f.1 x.2)

/-- It is hard in the worst case to find a claw of two circuits that compute permutations. -/
def ClawsHard : Prop :=
  NoCircuitSolves fun s (f : Σ m : ℕ, Netlist (Fin m) (Fin m) × Netlist (Fin m) (Fin m)) (x : Str s × Str s) =>
    Bijective f.2.1.run → Bijective f.2.2.run → f.2.1.run (fit f.1 x.1) = f.2.2.run (fit f.1 x.2)

/-! ## Lossy functions -/

/-- A keyed function on `n` bits, with two ways of drawing the public key. -/
structure TwoModes (n : ℕ) where
  (keyLength outputLength : ℕ)
  (injective lossy : Law (Str keyLength))
  eval : Str keyLength → Str n → Str outputLength

/-- **A lossy function** with residual leakage `r`. -/
structure IsLossyFunction (F : ∀ n, TwoModes n) (r : ℕ → ℝ) : Prop where
  injective_samplable : Samplable fun n => (F n).injective
  lossy_samplable : Samplable fun n => (F n).lossy
  eval_efficient : Efficient fun n => uncurry (F n).eval
  one_to_one : Negligible fun n => (F n).injective.pr fun key => ¬ Injective ((F n).eval key)
  few_values : Negligible fun n => (F n).lossy.pr fun key => (2 : ℝ) ^ r n < Nat.card (Set.range ((F n).eval key))
  hidden : Indistinguishable (fun n => (F n).injective) fun n => (F n).lossy

/-- **A lossy trapdoor function:** an injective key can be drawn together with a trapdoor that inverts it. -/
structure IsLossyTrapdoorFunction (F : ∀ n, TwoModes n) (r : ℕ → ℝ) : Prop extends IsLossyFunction F r where
  trapdoor : ∃ (t : ℕ → ℕ) (draw : ∀ n, Law (Str (F n).keyLength × Str (t n)))
      (invert : ∀ n, Str (t n) × Str (F n).outputLength → Str n),
    Samplable draw ∧ Efficient invert ∧ ∀ n, (draw n).map Prod.fst = (F n).injective ∧
      ∀ p ∈ (draw n).support, ∀ x, invert n (p.2, (F n).eval p.1 x) = x

/-! ## Claw-free functions -/

/-- A keyed pair of functions on `n` bits, with two ways of drawing a public key and its trapdoor. -/
structure TwoModePair (n : ℕ) where
  (keyLength trapdoorLength outputLength : ℕ)
  (lossy disjoint : Law (Str keyLength × Str trapdoorLength))
  eval : Str keyLength → Bool → Str n → Str outputLength
  invert : Str trapdoorLength → Bool → Str outputLength → Str n

/-- **A dual-mode trapdoor claw-free function.** -/
structure IsDualModeClawFree (F : ∀ n, TwoModePair n) : Prop where
  lossy_samplable : Samplable fun n => (F n).lossy
  disjoint_samplable : Samplable fun n => (F n).disjoint
  eval_efficient : ∀ b, Efficient fun n => uncurry fun key => (F n).eval key b
  invert_efficient : ∀ b, Efficient fun n => uncurry fun trapdoor => (F n).invert trapdoor b
  inverts : ∀ n p, p ∈ (F n).lossy.support ∨ p ∈ (F n).disjoint.support →
    ∀ b x, (F n).invert p.2 b ((F n).eval p.1 b x) = x
  same_images : ∀ n, ∀ p ∈ (F n).lossy.support, Set.range ((F n).eval p.1 false) = Set.range ((F n).eval p.1 true)
  disjoint_images : ∀ n, ∀ p ∈ (F n).disjoint.support, ∀ x x', (F n).eval p.1 false x ≠ (F n).eval p.1 true x'
  hidden : Indistinguishable (fun n => (F n).lossy.map Prod.fst) fun n => (F n).disjoint.map Prod.fst

/-! ## The ingredients -/

/-- An efficient obfuscator that never errs. At the security parameter `s` it takes circuits of size `s`. -/
structure PerfectObfuscator where
  length : ℕ → ℕ
  scheme : ∀ s, Obfuscator s s s (Str (length s))
  efficient : Obfuscator.IsEfficient scheme
  correct : ∀ s, (scheme s).Correct 0

/-- Subexponentially secure indistinguishability obfuscation. -/
def PerfectObfuscator.Secure (O : PerfectObfuscator) : Prop := Subexponentially fun s => (O.scheme s).Hides

/-- A string as a number, with the most significant bit first. -/
def number {m : ℕ} (x : Str m) : ℕ := ∑ j, (x j).val * 2 ^ (m - 1 - j.val)

/-- The syntax of Shmueli and Zhandry's output-permutable permutations, for swaps of neighbors. For `m ≤ k`, a key of
`k` bits defines a permutation of `m`-bit strings. It can be converted into a *permuted key*, which swaps the outputs
`y` and `y'` if the bit `c` is set. -/
structure PermutableFamily where
  perm : ∀ k m, Str k → Equiv.Perm (Str m)
  length : ℕ → ℕ → ℕ
  permute : ∀ k m, (c : Bool) → Str k × Str m × Str m → Str (length k m)
  (eval evalInverse : ∀ k m, Str (length k m) × Str m → Str m)
  correct : ∀ k, ∀ m ≤ k, ∀ c K (y y' x : Str m), number y' = number y + 1 →
    let image := if c then Equiv.swap y y' (perm k m K x) else perm k m K x
    eval k m (permute k m c (K, y, y'), x) = image ∧ evalInverse k m (permute k m c (K, y, y'), image) = x
  perm_efficient : Efficient fun a : ℕ × ℕ => uncurry fun K => ⇑(perm a.1 a.2 K)
  inverse_efficient : Efficient fun a : ℕ × ℕ => uncurry fun K => ⇑(perm a.1 a.2 K).symm
  permute_efficient : ∀ c, Efficient fun a : ℕ × ℕ => permute a.1 a.2 c
  eval_efficient : Efficient fun a : ℕ × ℕ => eval a.1 a.2
  evalInverse_efficient : Efficient fun a : ℕ × ℕ => evalInverse a.1 a.2

/-- With subexponential security, a permuted key hides whether it swaps. -/
def PermutableFamily.Secure (P : PermutableFamily) : Prop :=
  Subexponentially fun k S ε => ∀ m ≤ k, ∀ y y' : Str m, number y' = number y + 1 →
    (law fun K => P.permute k m false (K, y, y')) ≈[S, ε] law fun K => P.permute k m true (K, y, y')

end LossyFunctions
