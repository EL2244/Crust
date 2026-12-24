import PermutablePRP.QuantumDefinitions

/-! # The theorems of the paper -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Finset

/-! ## The two main theorems -/

/-- **Theorem 1.1.** If one-way functions exist, then there is a strong PRP, for every domain size, that is
input-permutable and output-permutable for all permutations that move polynomially many points. -/
def PermutableFromOneWay : Prop := OneWayFunctionExists Polynomially → PermutablePRPExists Polynomially

/-- **Theorem 1.2.** Indistinguishability obfuscation (perfectly correct, as in Definition 6.2) and one-way functions, both
polynomially secure, give a full-domain trapdoor permutation. It remains one-way when the attacker has an oracle that inverts
every point but the challenge. -/
def TrapdoorFromObfuscation : Prop :=
  PerfectObfuscationExists Polynomially → OneWayFunctionExists Polynomially → TrapdoorPermutationExists Polynomially

/-! ## The trapdoor permutation is the obfuscated cipher -/

/-- One-way functions give a block cipher, that is, a strong PRP on blocks of `n` bits, that can hide any swap. -/
def SwapsFromOneWay : Prop := OneWayFunctionExists Polynomially →
  ∃ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P ∧ (∀ lam N, (P lam N).Correct) ∧
    Polynomially fun n S ε => StrongPRP (P n (2 ^ n)).perm S ε ∧ (P n (2 ^ n)).HidesSwaps S ε

/-- In the code of a circuit, an input or output wire is named by its position in the string. -/
local instance codedWire {n : ℕ} : Coded (Idx (Str n)) := inferInstanceAs (Coded (Σ _ : Fin n, Unit))

/-- Given the key, one algorithm writes a circuit for the cipher on blocks of `n` bits. -/
def WritesCipher (P : ∀ lam N, Cipher lam N) (circuit : ∀ n, Str n → Netlist (Idx (Str n)) (Idx (Str n))) : Prop :=
  Efficient circuit ∧ ∀ n k, Implements (circuit n k) ((P n (2 ^ n)).onStrings k)

/-- **Proposition 9.3.** The obfuscation of any such cipher is an adaptively one-way full-domain trapdoor permutation. Any
way of writing the cipher as a circuit will do, and there is one. Any perfectly correct obfuscator will do, if it pads circuits
to `(n + 2) ^ e` gates or more. The cipher has algorithms for every `N`, side and `Γ`, but only swaps of two outputs need be
hidden. -/
def TrapdoorFromSwaps : Prop := OneWayFunctionExists Polynomially →
  ∀ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P → (∀ lam N, (P lam N).Correct) →
    (Polynomially fun n => (P n (2 ^ n)).HidesSwaps) →
    (∃ circuit, WritesCipher P circuit) ∧ ∀ circuit, WritesCipher P circuit → ∃ e : ℕ,
      ∀ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (Str n) (Str n) (Str (p n))), ProgramObfuscator.IsEfficient O →
        (∀ n, (O n).Correct ((n + 2) ^ e) 0) → (Polynomially fun n => (O n).Hides ((n + 2) ^ e)) →
        let T n := obfuscatedCipher (O n) (P n (2 ^ n)).onStrings (circuit n)
        TrapdoorPermutation.IsEfficient T ∧ (∀ n, (T n).Correct) ∧ Polynomially fun n => (T n).AdaptivelyOneWay

/-! ## Quantum attackers who make classical queries -/

/-- **Theorem 1.1 for quantum attackers.** -/
def PostQuantumPermutableFromOneWay : Prop := ∀ gates advice, Universal gates →
  PostQuantumOneWayFunctionExists gates advice Polynomially → PostQuantumPermutablePRPExists gates advice Polynomially

/-- **Theorem 1.2 for quantum attackers.** -/
def PostQuantumTrapdoorFromObfuscation : Prop := ∀ gates advice, Universal gates →
  PostQuantumPerfectObfuscationExists gates advice Polynomially → PostQuantumOneWayFunctionExists gates advice Polynomially →
    PostQuantumTrapdoorPermutationExists gates advice Polynomially

/-- `SwapsFromOneWay` for quantum attackers. -/
def PostQuantumSwapsFromOneWay : Prop := ∀ gates advice, Universal gates →
  PostQuantumOneWayFunctionExists gates advice Polynomially →
  ∃ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P ∧ (∀ lam N, (P lam N).Correct) ∧
    Polynomially fun n S ε =>
      PostQuantumStrongPRP gates advice (P n (2 ^ n)).perm S ε ∧ PostQuantumHidesSwaps gates advice (P n (2 ^ n)) S ε

/-- **Proposition 9.3 for quantum attackers.** -/
def PostQuantumTrapdoorFromSwaps : Prop := ∀ gates advice, Universal gates →
  PostQuantumOneWayFunctionExists gates advice Polynomially →
  ∀ P : ∀ lam N, Cipher lam N, Cipher.IsEfficient P → (∀ lam N, (P lam N).Correct) →
    (Polynomially fun n => PostQuantumHidesSwaps gates advice (P n (2 ^ n))) →
    (∃ circuit, WritesCipher P circuit) ∧ ∀ circuit, WritesCipher P circuit → ∃ e : ℕ,
      ∀ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (Str n) (Str n) (Str (p n))), ProgramObfuscator.IsEfficient O →
        (∀ n, (O n).Correct ((n + 2) ^ e) 0) →
        (Polynomially fun n => PostQuantumHidesCircuit gates advice (O n) ((n + 2) ^ e)) →
        let T n := obfuscatedCipher (O n) (P n (2 ^ n)).onStrings (circuit n)
        TrapdoorPermutation.IsEfficient T ∧ (∀ n, (T n).Correct) ∧
          Polynomially fun n => PostQuantumAdaptivelyOneWay gates advice (T n)

/-! ## The loss in security -/

/-- The concrete form of permutability, from Propositions 8.4 and 8.5. A generator `G` gives a cipher whose two permuted keys
are as hard to tell apart as the output of `G` and a uniform string, up to a loss `s`. The loss is polynomial in λ, in the
length `n` of a point and in the number of moved points, and it does not depend on the attacker. -/
def PermutableFromGenerator : Prop :=
  ∀ G : ∀ lam, Str lam → Str lam × Str lam, Efficient G →
    ∃ (P : ∀ lam N, Cipher lam N) (e : ℕ), Cipher.IsEfficient P ∧ (∀ lam N, (P lam N).Correct) ∧
      ∀ (lam n N : ℕ) (side : Side) (Γ : Perm (Fin N)) (S : ℕ) (ε : ℝ), N ≤ 2 ^ n →
        let s := (lam + n + #Γ.support + 2) ^ e
        Pseudorandom (law (G lam)) (S + s) ε → (P lam N).Hides side Γ S (s * ε + 2 / 2 ^ lam)

end PermutablePRP
