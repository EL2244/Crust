import EquivalenceEncryption.Definitions.Reductions

/-! # What is proved

Each result is one named proposition, and the main one is `SecurityEqualsHardness`. The condition `G ≠ .monomial` says that the
secret is a permutation or a signed permutation. -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography Filter
open scoped Real

/-! ## The main theorem -/

/-- **Theorems 1.1 and 9.6.** For primes `p = Ω((n / log n)²)`, the construction can be implemented in polynomial time. It is
correct, and it is IND-CPA secure if and only if code equivalence is hard for uniform self-dual codes. This holds for classical and
for quantum attackers and solvers, with or without classical advice. -/
def SecurityEqualsHardness : Prop :=
  ∀ G p, G ≠ .monomial → LargePrimes p →
    ∃ E : Schemes p, IsImplementation G E ∧ Correct E ∧ ∀ 𝓜, Secure 𝓜 E ↔ Hard 𝓜 G p

/-- The same is true of every implementation. -/
def EveryImplementationWorks : Prop :=
  ∀ G p, G ≠ .monomial → LargePrimes p →
    ∀ E : Schemes p, IsImplementation G E → Correct E ∧ ∀ 𝓜, Secure 𝓜 E ↔ Hard 𝓜 G p

/-! ## The scheme (Section 8) -/

/-- **Lemma 8.1.** The noise is a symmetric distribution, whose Fourier transform vanishes outside `(-B, B)` and is close to 1 at
small frequencies. -/
def NoiseIsBandLimited : Prop :=
  ∀ (p : OddPrime) (B : ℕ), 4 ≤ B → 2 * B < p.val →
    let transform (a : ℤ) : ℂ := ∑ y : 𝔽 p, χ B y * ZMod.stdAddChar (a * y : 𝔽 p)
    (∀ y : 𝔽 p, (noise p B).mass y = χ B y ∧ χ B (-y) = χ B y ∧ χ B y ≤ B / p.val) ∧
    (∀ a : ℤ, transform a ≠ 0 → ∃ b : ℤ, |b| < B ∧ (a : 𝔽 p) = b) ∧
    transform 1 = Real.cos (π / (B + 1)) ∧ ∀ a : ℤ, 1 - 5 * a ^ 2 / B ^ 2 ≤ (transform a).re

/-- **Proposition 8.4.** With any solution as the secret key, a bit is decrypted wrongly with probability at most `e⁻ⁿ`. -/
def AnySolutionDecrypts : Prop :=
  ∀ G (p : OddPrime) (n B : ℕ) (I : Instance p n) M, G ≠ .monomial → 4 ≤ B → 2 * B < p.val → SelfDual I.1 → Solves G I M →
    ∀ bit, (((tableFor B I bit).iid (Fin (tableCount n B))).pr fun U => MayDecryptTo B M U (!bit)) ≤ Real.exp (-n)

/-- **Lemma 8.5.** The noise and a uniform self-dual code can be sampled to within `2⁻ʲ`, in time polynomial in `j`, `n`, `B` and
`log p`. -/
def NoiseAndCodesCanBeSampled : Prop :=
  (NearlySamplable fun s : Parameters => noise s.p s.B) ∧ NearlySamplable fun a : OddPrime × ℕ => uniformSelfDual a.1 (4 * a.2)

/-! ## Security (Section 9) -/

/-- **Theorem 9.2. Almost every self-dual code is rigid.** -/
def MostCodesAreRigid : Prop :=
  ∀ (p : OddPrime) (n B : ℕ), 4 ∣ n → 24 ≤ n → 1 ≤ B → (16 * B + 4) ^ 4 ≤ p.val →
    (uniformSelfDual p n).pr (¬Rigid B ·) ≤ 8 * n ^ 7 * (16 * B + 4) ^ 22 * (√3 / 4) ^ n ∧
    (2 ^ 11 ≤ n → B ≤ n → (uniformSelfDual p n).pr (¬Rigid B ·) ≤ 1 / 2 ^ n)

/-- For a rigid code, the only small solutions of the public equations `C X ⊆ D` are the multiples of the secret. -/
def SmallRelationsAreMultiples : Prop :=
  ∀ G (p : OddPrime) (n B : ℕ) (I : Instance p n) M, G ≠ .monomial → Rigid B I.1 → Solves G I M →
    ∀ X : Matrix (Fin n) (Fin n) ℤ, (∀ i j, |X i j| ≤ B) → I.1 ⬝ X.map Int.cast ≤ I.2 → ∃ a : 𝔽 p, X.map Int.cast = a • M

/-- **The recipe of Section 3.1.** For a rigid code, a noisy table is a uniform table whose secret sum is a sum of `n` noise
terms. -/
def OnlyTheSecretSumSurvives : Prop :=
  ∀ G (p : OddPrime) (n B : ℕ) (I : Instance p n) M, G ≠ .monomial → 4 ≤ B → 2 * B < p.val →
    SelfDual I.1 → Rigid B I.1 → Solves G I M →
    noisyTable B I = ((noise p B).iid (Fin n)).bind fun e => (unif (Table p n)).cond fun U => weightedSum M U = ∑ i, e i

/-- **Lemma 9.3.** Overwriting ordinary cells of a noisy table changes nothing. Overwriting a secret cell makes it uniform. -/
def OverwritingCells : Prop :=
  ∀ G (p : OddPrime) (n B : ℕ) (I : Instance p n) M, G ≠ .monomial → 4 ≤ B → 2 * B < p.val →
    SelfDual I.1 → Rigid B I.1 → Solves G I M →
    ∀ Z, (noisyTable B I).bind (overwrite Z) = if ∀ z ∈ Z, M z.1 z.2 = 0 then noisyTable B I else unif (Table p n)

/-- **Lemma 9.4.** A diagonal matrix that preserves a rigid code is scalar, however large its entries. -/
def DiagonalSymmetriesAreScalar : Prop :=
  ∀ (p : OddPrime) (n B : ℕ) (C : Code p n), 1 ≤ B → Rigid B C → ∀ d, C ⬝ diagonal d ≤ C → ∀ i j, d i = d j

/-- **Theorem 9.5. Whoever can decrypt can find the secret.** One polynomial-time machine, given `ε`, the instance and the results
of the tests, solves the instance with probability `ε / 4 - 2⁻ⁿ`, for any attacker whatever with advantage `ε`. -/
def AttackerGivesSolver : Prop :=
  ∃ solve : ∀ p n, Binary ℚ × Instance p n × (Test n → List Bool) → Table p n,
    (Efficient fun a : OddPrime × ℕ => solve a.1 a.2) ∧
    ∀ G (p : OddPrime) (n B t : ℕ), G ≠ .monomial → 4 ∣ n → 2 ^ 11 ≤ n → 4 ≤ B → B ≤ n → (16 * B + 4) ^ 4 ≤ p.val →
      ∀ (A : Instance p n → Strategy (Ciphertext p n t)) (ε : ℚ) (q : ℕ),
        0 < ε → ε ≤ cpaAdvantage (randomInstance G p n) (encrypt B t) A → 32 * Real.log (4 * n ^ 2) / ε ^ 2 ≤ q →
        ε / 4 - 1 / 2 ^ n ≤ success G fun I => (testResults B q I (A I)).map fun results => solve p n (⟨ε⟩, I, results)

/-- The challenges for those tests can be sampled to within `2⁻ʲ`, in time polynomial in `j`, `n`, `B`, `log p`, `t` and the length
of the message. -/
def ChallengesCanBeSampled : Prop :=
  NearlyPPT fun (s : Parameters) ((I, Z, m) : Instance s.p s.n × Finset (Fin s.n × Fin s.n) × List Bool) =>
    encryptOverwritten s.B s.t I Z m

/-- **Section 9.4.** One bit takes at least `128 n` tables of `n²` field elements. It takes no more if `p ≥ 2²³ n²`, and
enormously more if `p ≤ n²`. In general the exponent `h` in `t = 32 n 4ʰ` has the order of `1 + n / √p`. -/
def SizeOfACiphertext : Prop :=
  (∀ n B, 1 ≤ B → 128 * n ≤ tableCount n B) ∧
  (∀ (p : OddPrime) (n : ℕ), 2 ^ 11 ≤ n → 2 ^ 23 * n ^ 2 ≤ p.val → tableCount n (entryBound p n) = 128 * n) ∧
  (∀ (p : OddPrime) (n B : ℕ), 1 ≤ B → (16 * B + 4) ^ 4 ≤ p.val → p.val ≤ n ^ 2 → 2 ^ 5000 * n ≤ tableCount n B) ∧
  ∀ (p : OddPrime) (n : ℕ), 10 ≤ n → 4 ≤ entryBound p n →
    2560 * n / √p.val ≤ biasExponent n (entryBound p n) ∧ biasExponent n (entryBound p n) ≤ 1 + 4410 * n / √p.val

/-- **Proposition 9.7.** No self-dual code is rigid if `p` is a little below `B⁴`. -/
def SmallPrimesHaveNoRigidCodes : Prop :=
  ∀ (p : OddPrime) (n B : ℕ) (C : Code p n), 0 < n → p.val < (B : ℝ) ^ (4 * (1 - 1 / n ^ 2) : ℝ) → SelfDual C → ¬Rigid B C

/-- **Proposition 9.8.** PCE reduces to SPCE, and SPCE and LCE reduce to each other. -/
def ReductionsAmongTheProblems : Prop :=
  ReducesTo .permutation .signed ∧ ReducesTo .monomial .signed ∧ ReducesTo .signed .monomial

/-- So the scheme with signed permutations is secure if any one of the three problems is hard. -/
def AnyHardProblemSuffices : Prop :=
  ∀ p, LargePrimes p → ∀ E : Schemes p, IsImplementation .signed E → ∀ 𝓜 G, Hard 𝓜 G p → Secure 𝓜 E

/-! ## Checks on the definitions -/

/-- The hypothesis on the primes can be met, with `p` about `c n²` for any `c`. -/
def LargePrimesExist : Prop :=
  ∀ c, 0 < c → ∃ p, LargePrimes p ∧ ∀ k, 0 < k → c * (4 * k) ^ 2 < (p k).val ∧ (p k).val ≤ 2 * (c * (4 * k) ^ 2)

/-- `entryBound` is the `B` of Theorem 9.6, and for large primes it is an allowed noise parameter at all large lengths. -/
def ParametersAreAllowed : Prop :=
  (∀ (p : OddPrime) (n : ℕ), 4 ^ 4 ≤ p.val → IsGreatest {B | B ≤ n ∧ (16 * B + 4) ^ 4 ≤ p.val} (entryBound p n)) ∧
  ∀ p, LargePrimes p → ∀ᶠ k in atTop,
    ∃ s : Parameters, s.p = p k ∧ s.n = 4 * k ∧ s.B = entryBound s.p s.n ∧ s.t = tableCount s.n s.B

/-- A random instance does consist of a self-dual code and its image, so a solver with unlimited time always succeeds. -/
def InstancesAreSolvable : Prop :=
  ∀ G (p : OddPrime) (n : ℕ), 4 ∣ n →
    ((randomInstance G p n).pr fun x => SelfDual x.1.1 ∧ Solves G x.1 x.2) = 1 ∧
    ∃ A : Instance p n → Law (Table p n), success G A = 1

/-- The problem is not trivial: a solver that does not look at the second code fails, even with unlimited time. -/
def GuessingFails : Prop :=
  ∀ G (p : OddPrime) (n : ℕ), G ≠ .monomial → 4 ∣ n → 2 ^ 11 ≤ n → 20 ^ 4 ≤ p.val →
    ∀ A : Code p n → Law (Table p n), success G (fun I => A I.1) ≤ 2 / n.factorial + 1 / 2 ^ n

/-- The hypotheses of Section 9.2 can be met together, and then a noisy table is not uniform. -/
def RigidKeysExist : Prop :=
  ∀ G (p : OddPrime) (n B : ℕ), G ≠ .monomial → 4 ∣ n → 2 ^ 11 ≤ n → 4 ≤ B → B ≤ n → (16 * B + 4) ^ 4 ≤ p.val →
    ∃ (I : Instance p n) (M : Table p n), SelfDual I.1 ∧ Rigid B I.1 ∧ Solves G I M ∧ noisyTable B I ≠ unif (Table p n)

/-- Each model has every probabilistic polynomial-time algorithm, and the quantum model with advice has the algorithms of all four.
No model can write out `2ᵏ` in unary, as it could with unbounded advice or time. -/
def ModelsHaveTheirAlgorithms : Prop :=
  ∀ 𝓜 : Model,
    (∀ (X Y : ℕ → Type) [∀ k, Coded (X k)] [∀ k, Coded (Y k)] (A : ∀ k, X k → Law (Y k)),
      (PPT A → 𝓜.HasAlgorithm A) ∧ (𝓜.HasAlgorithm A → Model.HasAlgorithm ⟨.quantum, true⟩ A)) ∧
    ¬𝓜.HasAlgorithm fun (k : ℕ) (_ : Unit) => Law.pure (2 ^ k : ℕ)

/-- Some Boolean function is beyond all four models. At infinitely many lengths, every efficient algorithm is wrong on some input
with probability 1/2 or more. -/
def SomeFunctionIsHard : Prop :=
  ∃ f : ∀ k, Str k → Bool, ∀ (𝓜 : Model) (A : ∀ k, Str k → Law Bool), 𝓜.HasAlgorithm A →
    ∃ᶠ k in atTop, ∃ x, (A k x).pr (· = f k x) ≤ 1 / 2

/-- Every quantum attacker has a strategy, so security covers them all. -/
def EveryQuantumAttackerCounts : Prop := ∀ (α : Type) (C : α → Type) (P : QuantumAttacker α C), ∃ S, P.Plays S

/-- An attacker can use its first phase. The messages, and a string that is kept for the guess, may be the output of any algorithm
of the model on the public key. -/
def AttackersChooseTheirMessages : Prop :=
  ∀ (𝓜 : Model) (PK C : ℕ → Type) [∀ k, Coded (PK k)] [∀ k, Coded (C k)] (choose : ∀ k, PK k → Law (Messages × List Bool))
    (guess : ∀ k, List Bool × C k → Bool), 𝓜.HasAlgorithm choose → Efficient guess →
    𝓜.HasAttacker fun k pk => (choose k pk).map fun (m, state) => (m, fun c => .pure (guess k (state, c)))

open Shared.Quantum in
/-- The wait for the challenge does not disturb the qubits that are kept: if none is measured, the two circuits act as one. -/
def SuperpositionsAreKept : Prop :=
  ∀ (α : Type) (C : α → Type) (P : QuantumAttacker α C) a c E, P.measured a = 0 →
    P.prob a c E = outcomeProb (codeOp numberedGate (P.kept a) (P.first a ++ P.second a ([], c)) *ᵥ zeros) fun z =>
      E (P.messages a [], P.guess a (([], c), .ofFn z))

/-- In each of the four models, a scheme that sends the message in the clear is not secure. -/
def PlaintextIsInsecure : Prop :=
  ∀ 𝓜, ¬Secure 𝓜 fun _ => ({ gen := .pure ((), ()), enc := fun _ m => .pure m, dec := fun _ c => some c } :
    Encryption Unit Unit (List Bool) (List Bool))

/-- A scheme that sends only the length of the message is secure in each of the four models, and is not correct. -/
def ErasingIsSecureButIncorrect : Prop :=
  let E (_ : ℕ) : Encryption Unit Unit (List Bool) ℕ :=
    { gen := .pure ((), ()), enc := fun _ m => .pure m.length, dec := fun _ ℓ => some (.replicate ℓ false) }
  (∀ 𝓜, Secure 𝓜 E) ∧ ¬Correct E

/-- The attackers can do whatever an efficient algorithm can, quantum or classical: if an efficient scheme is secure, then no such
algorithm, given the public key, tells an encryption of 0 from an encryption of 1. -/
def SecureSchemesHideABit : Prop :=
  ∀ p (E : Schemes p) 𝓜, Encryption.IsEfficient E → Secure 𝓜 E →
    ∀ D : ∀ k, Instance (p k) (4 * k) × Ciphertext (p k) (4 * k) _ → Law F2, 𝓜.HasAlgorithm D →
      Negligible fun k => advantage (D k) ((E k).view fun _ => [false]) ((E k).view fun _ => [true])

/-- If one of the problems is hard for classical algorithms with advice, then public-key encryption exists in the library's own
sense, where attackers are Boolean circuits of polynomial size. -/
def HardnessGivesEncryption : Prop :=
  ∀ G p, LargePrimes p → Hard ⟨.classical, true⟩ G p → EncryptionExists Polynomially

end EquivalenceEncryption
