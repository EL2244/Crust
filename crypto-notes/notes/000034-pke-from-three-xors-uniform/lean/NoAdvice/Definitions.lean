import Mathlib
import Shared.Complexity.Definitions.Netlist
import Shared.Complexity.Definitions.Oracle
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.LocalFunctions
import Shared.Cryptography.Definitions.NoisyEquations

/-! # Definitions

Turing machines, encryption and its chosen-ciphertext game, Goldreich's function (`localFunction`) and LPN are those of
the shared library. The library's attackers are circuits. Here they are machines without advice: `Efficient A` says that
one machine computes `A n x` for all n, in time polynomial in n and the length of x. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography

/-- `A n x` is the output of one machine that has `T n` fair coins, and time polynomial in `T n`, n and its input. -/
def RunsIn {X Y : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Coded (Y n)] (T : ℕ → ℕ) (A : ∀ n, X n → Law (Y n)) : Prop :=
  ∃ run : ∀ n, Str (T n) × X n → Y n, Efficient run ∧ ∀ n x, A n x = law fun coins => run n (coins, x)

/-! ## The assumptions -/

/-- A claim holds at all large powers of two. We assume nothing at other lengths. -/
def AtPowersOfTwo (claim : ∀ (n : ℕ) [NeZero n], Prop) : Prop := ∀ᶠ u in atTop, claim (2 ^ u)

/-- For some σ > 1 there are at least n^σ outputs. -/
def PolynomialStretch (m : ℕ → ℕ) : Prop := ∃ σ : ℝ, 1 < σ ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ σ ≤ m n

/-- The law of m independent tuples of k positions. If `distinct` is set, no position is repeated within a tuple. -/
def hypergraph (distinct : Bool) (n m k : ℕ) [NeZero n] : Law (Tuples n m k) :=
  if distinct then distinctTuples n m k else unif _

variable {k : ℕ}

/-- **Goldreich's function is one-way for algorithms,** in the weak sense: none finds a preimage of its `m n` outputs
with probability above 1 - 1/n^c. -/
def HardToInvert (P : Str k → F2) (distinct : Bool) (m : ℕ → ℕ) (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ A : ∀ n, Tuples n (m n) k × Str (m n) → Law (Str n), RunsIn T A → AtPowersOfTwo fun n _ =>
    (((hypergraph distinct n (m n) k).prod (unif (Str n))).ex fun (G, x) =>
      (A n (G, localFunction P G x)).pr (localFunction P G · = localFunction P G x)) ≤ 1 - 1 / n ^ c

/-! The value of a *noisy predicate* is a random bit, which is drawn anew for each output. The noise may change with the
length, so an assumption has a noisy predicate `P n` for each n. The attacker is not told what it is. -/

/-- The value of P, flipped with probability η. If P is the XOR, this is the library's `noisyXor η`. -/
def flipped (P : Str k → F2) (η : ℝ) (z : Str k) : Law F2 := (bernoulliBit η).map fun e => P z + e

/-- The guess x' is the key x. If P cannot tell strings from their complements, the complement of x counts as well. -/
def SameKey {n : ℕ} (P : Str k → Law F2) (x' x : Str n) : Prop := x' = x ∨ ((∀ z, P (z + 1) = P z) ∧ x' = x + 1)

/-- **The search form.** No algorithm finds the key with probability above 1 - 1/n^c. -/
def KeyHidden (P : ℕ → Str k → Law F2) (distinct : Bool) (m : ℕ → ℕ) (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ A : ∀ n, Tuples n (m n) k × Str (m n) → Law (Str n), RunsIn T A → AtPowersOfTwo fun n _ =>
    ((plantedLocal (hypergraph distinct n (m n) k) (P n)).ex fun (shown, x) => (A n shown).pr (SameKey (P n) · x))
      ≤ 1 - 1 / n ^ c

/-- **The decision form.** No algorithm tells the outputs, with advantage above 1 - 1/n^c, from independent bits that
are 1 with probability p. -/
def OutputsHidden (P : ℕ → Str k → Law F2) (p : ℝ) (distinct : Bool) (m : ℕ → ℕ) (c : ℕ) (T : ℕ → ℕ) : Prop :=
  ∀ D : ∀ n, Tuples n (m n) k × Str (m n) → Law F2, RunsIn T D → AtPowersOfTwo fun n _ =>
    let tuples := hypergraph distinct n (m n) k
    advantage (D n) ((plantedLocal tuples (P n)).map Prod.fst) (tuples.prod (bernoulliBits _ p)) ≤ 1 - 1 / n ^ c

/-- **Standard LPN** with n^q unknowns, where a noise rate of 1/n is the power -1/q of the dimension. No algorithm tells
(n^q)^C equations at the rate `η n` from random ones with advantage above 1/(T n). -/
def LpnHard (q C : ℕ) (η : ℕ → ℝ) (T : ℕ → ℕ) : Prop :=
  ∀ D : ∀ n, Matrix (Fin ((n ^ q) ^ C)) (Fin (n ^ q)) F2 × Str ((n ^ q) ^ C) → Law F2, RunsIn T D →
    AtPowersOfTwo fun n _ => advantage (D n) (Cryptography.lpn _ _ (η n)).sample (unif _) ≤ 1 / T n

/-! ## Encryption -/

/-- One polynomial-time machine carries out `M t` for all t. -/
structure IsUniform {X Q R Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Coded (Q t)] [∀ t, Coded (R t)] [∀ t, Coded (Y t)]
    (M : ∀ t, OracleAlgorithm (X t) (Q t) (R t) (Y t)) : Prop where
  rounds : Efficient fun t => (M t).rounds
  query : Efficient fun t => Function.uncurry (M t).query
  output : Efficient fun t => Function.uncurry (M t).output

/-- In the adaptive chosen-ciphertext game, every algorithm has advantage at most 1/(T t) for all large t. It has `T t`
coins and keeps `T t` bits between its two stages, so both stages have time polynomial in `T t`. The second stage finds
the public key and its own coins among those bits. -/
def ResistsChosenCiphertexts {p s c : ℕ → ℕ} (E : ∀ t, Encryption (Str (p t)) (Str (s t)) (Str t) (Str (c t)))
    (T : ℕ → ℕ) : Prop :=
  ∀ (choose : ∀ t, OracleAlgorithm (Str (T t) × Str (p t)) (Str (c t)) (Option (Str t)) ((F2 → Str t) × Str (T t)))
    (guess : ∀ t, OracleAlgorithm (Str (T t) × Str (c t)) (Str (c t)) (Option (Str t)) F2),
    IsUniform choose → IsUniform guess → ∀ᶠ t in atTop,
      let accepts (b : F2) : ℝ := (unif (Str (T t))).ex fun coins =>
        ((E t).ccaGame (fun oracle key => (choose t).run oracle (coins, key)) (guess t).run b).pr (· = 1)
      |accepts 0 - accepts 1| ≤ 1 / T t

/-- There is one polynomial-time scheme, which encrypts t bits at the security parameter t, that is correct and secure
for each of the time bounds `T j`. -/
def SecureEncryptionExists (T : ℕ → ℕ → ℕ) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) (Str t) (Str (c t))), Encryption.IsEfficient E ∧
    ∀ j, (∀ᶠ t in atTop, (E t).CorrectForMostKeys (1 / T j t)) ∧ ResistsChosenCiphertexts E (T j)

/-! ## Indistinguishability obfuscation -/

/-- Circuits of the shape a = (l, t) have l inputs, t gates and t outputs. The number t is the security parameter. -/
abbrev CircuitOfShape (a : ℕ × ℕ) : Type := Gates (Fin a.1) (Fin a.2) a.2

/-- For all large t and up to `inputs t` inputs, every algorithm has advantage at most 1/(T t) in this game. It is
handed an arbitrary element of `Given`. From that and its `T t` coins it writes two circuits, which must compute the
same function. It then sees the obfuscation of number b. If `Given` is `Unit`, the attacker has to find the circuits
itself. If it is the set of all pairs of circuits, this is security for every pair. -/
def HidesWhichCircuit {r p : ℕ × ℕ → ℕ} (obf : ∀ a, CircuitOfShape a × Str (r a) → Str (p a))
    (Given : ℕ × ℕ → Type) [∀ a, Coded (Given a)] (inputs T : ℕ → ℕ) : Prop :=
  ∀ (choose : ∀ a, Given a × Str (T a.2) → F2 → CircuitOfShape a)
    (guess : ∀ a, (Given a × Str (T a.2)) × Str (p a) → F2),
    Efficient choose → Efficient guess → ∀ᶠ t in atTop, ∀ l ∈ Set.Icc 1 (inputs t), ∀ given,
      let accepts (b : F2) : ℝ := (unif (Str (T t) × Str (r (l, t)))).pr fun (coins, ρ) =>
        let C := choose (l, t) (given, coins)
        (C 0).run = (C 1).run ∧ guess (l, t) ((given, coins), obf (l, t) (C b, ρ)) = 1
      |accepts 0 - accepts 1| ≤ 1 / T t

/-- There is one polynomial-time obfuscator, without setup, for circuits of all shapes. For large t and l ≤ t, all its
coins ρ but a fraction 2^-t make it correct on every circuit and input. For all i and j, it is secure on circuits with
`inputs i` inputs against the time bound `T j`. -/
def SecureObfuscatorExists (Given : ℕ × ℕ → Type) [∀ a, Coded (Given a)] (inputs T : ℕ → ℕ → ℕ) : Prop :=
  ∃ (r p : ℕ × ℕ → ℕ) (obf : ∀ a, CircuitOfShape a × Str (r a) → Str (p a)) (eval : ∀ a, Str (p a) × Str a.1 → Str a.2),
    PolyTime r ∧ Efficient obf ∧ Efficient eval ∧
    (∀ᶠ t in atTop, ∀ l ∈ Set.Icc 1 t,
      ((unif (Str (r (l, t)))).pr fun ρ => ∃ C x, eval (l, t) (obf (l, t) (C, ρ), x) ≠ C.run x) ≤ 1 / 2 ^ t) ∧
    ∀ i j, HidesWhichCircuit obf Given (inputs i) (T j)

/-! ## The conclusions -/

/-- The assumption `Hard` gives the conclusions of Theorem 6.1, with obfuscators in the plain model.

If it holds against polynomial time, then there are (a) encryption and (b) obfuscation for circuits with O(log t)
inputs, both secure against polynomial time. The time of the obfuscator does not depend on the constant in O(log t), so
it cannot just write the truth table. The two circuits come from the attacker, because a pair that is given to it would
be advice.

If for some δ > 0 it holds against time 2^O(n^δ), then there are (c) encryption and (d) obfuscation for all circuits,
both secure against time 2^O(t). The obfuscator is secure for every pair of equivalent circuits (Remark 15.3). -/
def GivesPublicKeys (Hard : (ℕ → ℕ) → Prop) : Prop :=
  ((∀ j, Hard fun n => n ^ j) →
    SecureEncryptionExists (fun j t => t ^ j) ∧
      SecureObfuscatorExists (fun _ => Unit) (fun i t => i * Nat.log 2 t) fun j t => t ^ j) ∧
  ∀ δ : ℝ, 0 < δ → (Hard fun n => 2 ^ ⌊(n : ℝ) ^ δ⌋₊) →
    SecureEncryptionExists (fun j t => 2 ^ (j * t)) ∧
      SecureObfuscatorExists (fun a => F2 → CircuitOfShape a) (fun _ t => t) fun j t => 2 ^ (j * t)

end NoAdvice.Paper
