import WhiteBox.Statements

/-! # Tests of the definitions -/

namespace WhiteBox
open Complexity Cryptography Generator

/-! ## The definitions are the usual ones -/

/-- With XOR, a lookup is the map `x ↦ x ⊕ ŝ` of equation (4.1). -/
def LookupsAddTheEntry : Prop :=
  ∀ p : Params, p.UsesXor → ∀ (T : Tables p) ℓ x, lookup T ℓ x = x + withWord 0 (T ℓ (addr x))

/-- A table cipher is a permutation. So the `decrypt` queries of the idealized model do decrypt. -/
def TableCiphersArePermutations : Prop := ∀ (p : Params) (P : Permutations p) k, Function.Bijective (encrypt (P ·) k)

/-- The main theorem for circuits, with the compiler's security and the conclusion both in the shared library's terms. -/
def MainTheoremForCircuits : Prop :=
  ∀ (p : ℕ → Params) (G : ∀ t, Generator (p t)) (d : ℕ), IsEfficient .nonuniform G → IsCorrect G →
    Indistinguishable (fun t => (G t).access) (fun _ => unif _) →
    (WithAdvantage (fun t => 1 - 1 / t ^ d) fun t => Unpredictable (G t).leakage) →
      KeyAgreementIn (fun t => 2 * (p t).L + 1) Polynomially ∧ ((∀ t, (G t).IsCompiler) → EncryptionExists Polynomially)

/-- For circuits, our LWE assumption follows from the shared library's. -/
def UsualLWESuffices : Prop :=
  ∀ χ : ℕ → Law ℤ, (Polynomially fun t => (lweProblem t (χ t)).SearchHard) → SearchLWE .nonuniform χ

/-- With an empty oracle, our oracle machines are the shared library's machines. -/
def OracleMachinesExtendMachines : Prop :=
  ∀ (X Y : ℕ → Type) [∀ t, Coded (X t)] [∀ t, Coded (Y t)],
    (∀ f : ∀ t, X t → Y t, EfficientWith (fun _ => false) f ↔ Efficient f) ∧
    ((∃ c, ∀ t (x : X t), codeLength x ≤ t ^ c + c) → ∀ A : ∀ t, X t → Law (Y t), PPTWith (fun _ => false) A ↔ PPT A)

/-- A reduction `R` that runs an efficient adversary `A` is itself an efficient adversary. The coins of `A` are part of each
query to it. -/
def ReductionsCanRunAdversaries : Prop :=
  ∀ O A B : Oracle, PolyTimeWith (O.join B) A → ∀ (X Y : ℕ → Type) [∀ t, Coded (X t)] [∀ t, Coded (Y t)]
    (R : ∀ t, X t → Law (Y t)), PPTWith (O.join A) R → PPTWith (O.join B) R

/-- An oracle can stand for unlimited time. Take countably many algorithms, such as all the computable ones, whose queries
and outputs have polynomial total length. One oracle `B`, which does not depend on `O`, lets polynomial-time machines run
them all. Coins are part of the input. -/
def UnlimitedTimeIsAnOracle : Prop :=
  ∀ M : ℕ → OracleAlgorithm BitString BitString Bool BitString,
    (∀ i, ∃ c : ℕ, ∀ x answers, answers.length ≤ (M i).rounds x →
      (M i).rounds x + ((M i).query x answers).length + ((M i).output x answers).length ≤ (x.length + 1) ^ c) →
    ∃ B : Oracle, ∀ (O : Oracle) i, PolyTimeWith (O.join B) ((M i).run O)

/-- Reading bit by bit loses nothing: a machine gets the whole answer to any query to `Γ` in polynomial time. -/
def MachinesCanUseTheOracle : Prop := ∀ Γ : ObfuscationOracle, EfficientWith Γ.oracle fun _ => Γ.ask

/-- Every oracle machine that runs in probabilistic polynomial time is a polynomial-query adversary, whether it tries to
invert `f`, chooses two circuits, or guesses which of them was obfuscated. -/
def MachinesAreQueryAdversaries : Prop :=
  ∀ O : Oracle,
    (∀ A : ℕ → BitString → Law BitString, PPTWith O A → ∃ M : QueryAdversary _ _, ∀ t y, M.result O (t, y) = A t y) ∧
    (∀ A : ℕ → Unit → Law (OracleCircuit × OracleCircuit × BitString), PPTWith O A →
      ∃ M : QueryAdversary _ _, ∀ t, M.result O t = A t ()) ∧
    ∀ A : ℕ → BitString × BitString → Law Bool, PPTWith O A → ∃ M : QueryAdversary _ _, ∀ t x, M.result O (t, x) = A t x

/-- The obfuscator is as strong as it should be: if `f` is pseudorandom, the two give encryption and oblivious transfer. -/
def ObfuscationGivesPublicKeys : Prop :=
  ∀ (Γ : ObfuscationOracle) (B : Oracle), Γ.Withstands B → Γ.IsPseudorandom B →
    (Setting.oracles Γ.oracle B).HasEncryption ∧ (Setting.oracles Γ.oracle B).HasTransfer

/-! ## Security is neither impossible nor automatic -/

/-- The hypothesis of the main theorem can be met relative to an oracle, with XOR and with tables of two one-bit entries. -/
def TheHypothesisCanBeMet : Prop :=
  ∃ (O : Oracle) (p : ℕ → Params) (G : ∀ t, Generator (p t)), IsEfficient (.relativeTo O) G ∧ IsSecure (.relativeTo O) G ∧
    ∀ t, (G t).IsCompiler ∧ (p t).UsesXor ∧ (p t).a = 1 ∧ (p t).b = 1

/-- A compiler can meet every requirement but unbreakability. -/
def UnbreakabilityIsNotAutomatic : Prop :=
  ∃ (p : ℕ → Params) (G : ∀ t, Generator (p t)), (∀ t, (G t).IsCompiler ∧ (G t).error = 0) ∧ HasUniformAccess G ∧
    ∀ s : Setting, IsEfficient s G ∧ ¬IsSecure s G

end WhiteBox
