import EarlyWarning.Definitions.Exchange
import EarlyWarning.Definitions.Hardness
import EarlyWarning.Definitions.MergeTrees

/-!
# Checks on the definitions

These are not results of the paper. They show that the classes of attacks have members, that both properties of a monotone attack are
needed, that trivial decoders do not refute the assumption, that programs can compute what they should, and that running time
restricts them.
-/

namespace EarlyWarning

/-! ## The classes of attacks -/

/-- The two properties of Section 2.1 make an attack monotone: removing an error never hurts, and its chance of success varies
with `ρ` by a standard deviation of at most 2.5% of its mean. -/
def TwoPropertiesSuffice : Prop :=
  ∀ (Ω Setup Input Output : Type) [Finite Ω] [Nonempty Ω] (P : Problem Ω Setup Input Output) A (S : Setup → Set (List Ω)) (g c : ℝ),
    let μ ρ := density (S ρ) t
    (∀ ρ, DownwardClosed (S ρ)) → (∀ ρ, ∀ x ∈ S ρ, P.Solves A ρ x) → P.setup.variance μ ≤ (0.025 * P.setup.ex μ) ^ 2 →
    g + 1 ≤ c → 2 ^ (g - c) ≤ P.setup.ex μ → P.MonotoneWorkFactorLE A g c

/-- Prange's iteration is a merge-tree decoder with three list entries. So the main test is quiet on it. -/
def PrangeMergesLists : Prop :=
  ∀ coins, IsMergeTreeDecoder coins prange 1 3 ∧ IsQuietOn ((decoding coins).splittingTest mainPlan) prange

/-- Stern's iteration is a merge-tree decoder of depth 1. With one error in each half its lists are short enough for the main test to
be quiet on it. -/
def SternMergesLists : Prop :=
  ∀ coins, (∀ p, IsMergeTreeDecoder coins (stern p) 1 (2 ^ (32 * p + 2))) ∧
    IsQuietOn ((decoding coins).splittingTest mainPlan) (stern 1)

/-- Prange's iteration is within the baseline, and is not among the decoders that the main test has to detect. -/
def PrangeIsWithinBaseline : Prop :=
  ∀ coins, (decoding coins).WithinBaseline prange 40.5 ∧ ¬(decoding coins).MonotoneWorkFactorLE prange 40.5 178

/-- The first property is needed. Some function solves downward closed sets of mean density `2 ^ (-101)`, far more than the
`2 ^ (-137.5)` of level 178, and the main test is quiet on it. Its luck lies in the coins, which have to be a password of 100 bits. -/
def LuckInTheCoinsHides : Prop :=
  ∃ A, let P := decoding (unif (Fin 100 → Bool))
    P.IsMonotone A 101 101 ∧ IsQuietOn (P.splittingTest mainPlan) A

/-- The second property is needed. Some function solves almost all instances of full size, so that the matrix and the coins make almost
no difference, and the main test is quiet on it. -/
def HarmfulRemovalHides : Prop :=
  ∀ (Coins : Type) (coins : Law Coins), ∃ A, let P := decoding coins
    0.9999 ≤ P.success A t ∧ IsQuietOn (P.splittingTest mainPlan) A

/-- There are functions that the main test has to detect. -/
def StrongMonotoneDecodersExist : Prop :=
  ∀ (Coins : Type) (coins : Law Coins), ∃ A, (decoding coins).MonotoneWorkFactorLE A 40.5 178

/-- There are functions that the test on the exchange has to detect. -/
def StrongMonotoneRecoveryAttacksExist : Prop :=
  ∀ (Coins : Type) (coins : Law Coins), ∃ A, (messageRecovery coins).MonotoneWorkFactorLE A 40.5 167

/-- With all `t` errors, a message-recovery attack sees the messages of a real attempt. -/
def RecoveryAtFullSize : Prop :=
  ∀ (Coins : Type) (coins : Law Coins) (A : RecoveryAttack Coins), (messageRecovery coins).success A t =
    (unif Hashes).ex fun O => (attempt O).ex fun a => coins.pr fun c => A (O, (a.pk, a.ct), c) = a.secret

/-! ## The assumption -/

/-- The warning and the assumption are on the same scale: a program with monotone work factor below `2 ^ 162` refutes the
assumption. -/
def MonotoneWorkFactorIsAWorkFactor : Prop :=
  ∀ ops (Coins : Type) (coins : Law Coins) (A : Decoder Coins) (g c : ℝ),
    RunsIn ops (fun x : ParityCheck × Syndrome => coins.map fun r => (A (x.1, x.2, r)).getD 0) (2 ^ g) →
    (decoding coins).MonotoneWorkFactorLE A g c → c < 162 → ¬DecodingCosts ops (2 ^ 162)

/-- The test on the exchange and the claimed security are on the same scale: under the assumption, a program that recovers the secret
has work factor at least `2 ^ 128`. -/
def RecoveryIsHard : Prop :=
  ∀ ops, DecodingCosts ops (2 ^ 162) → ∀ (Coins : Type) (coins : Law Coins) (A : RecoveryAttack Coins) T, 2 ^ 38 ≤ T →
    RunsWithHashes ops (fun O messages => coins.map fun c => A (O, messages, c)) T → (messageRecovery coins).success A t ≤ T / 2 ^ 128

/-- The assumption is true with `2 ^ 16` in place of `2 ^ 162`, since a program has to write its output. It is false with `2 ^ 401`, since
all the errors may lie in the second half, where the syndrome shows them. -/
def HardnessDependsOnCost : Prop := ∀ ops, DecodingCosts ops (2 ^ 16) ∧ ¬DecodingCosts ops (2 ^ 401)

/-- Guessing the errors without looking at the syndrome does not refute the assumption. -/
def GuessingDoesNotDecode : Prop := ∀ guess : ParityCheck → Law ErrorVector, (decodes fun x => guess x.1) ≤ 1 / 2 ^ 383

/-! ## Programs -/

/-- Loops work, and each turn is paid for: counting a register down from `n < 2 ^ 16` takes exactly `2 n + 1` steps. -/
def LoopsTakeSteps : Prop :=
  let decrement : Instruction ∅ noOracles Empty Unit := .mulAdd ⟨2 ^ 16, by norm_num⟩ (.register ()) (.const 1) (.const 65535) ()
  ∀ O x (s : State Unit) T, s.register () < 2 ^ 16 →
    ((∃ μ, Runs O x [.whileDo (.register ()) [.instruction decrement]] s T μ) ↔ 2 * s.register () + 1 ≤ T)

/-- A program with running time `T` depends on at most `3 T` words of its input. (Its length counts, and an instruction of length 1
names up to three words.) -/
def ProgramsReadFewWords : Prop :=
  ∀ ops (α β : Type) [Words α] [Words β] (A : α → Law β) T, RunsIn ops A T →
    ∃ places : Finset (Words.Place α), places.card ≤ 3 * T ∧ ∀ x y, (∀ p ∈ places, Words.write x p = Words.write y p) → A x = A y

/-- Steps count, and not only the length: no program with running time much below `2 ^ 256` finds a point at which `F` gives a key
that was fixed in advance. -/
def HashIsOneWay : Prop :=
  ∀ ops (A : Hashes → Key → Law (PublicKey × Body × Secret)) T, RunsWithHashes ops A T →
    ∀ key, ((unif Hashes).ex fun O => (A O key).pr fun p => (O.F p).2 = key) ≤ (T + 1) / 2 ^ 256

/-- The three algorithms of the scheme have programs, with no operations beyond the built-in ones. For decapsulation this
includes the Berlekamp–Welch algorithm. Key generation has a dummy input. -/
def HonestPartiesAreEfficient : Prop :=
  RunsWithHashes ∅ (fun O (_ : Bool) => (unif Seed).bind fun seed => ((χ t).iid (Fin J)).map (keyGen O seed)) (2 ^ 38) ∧
  RunsWithHashes ∅ (fun O pk => (unif Secret).bind fun P => ((χ t).iid (Fin J)).map (encapsulate O pk P)) (2 ^ 38) ∧
  RunsWithHashes ∅ (fun O (x : PublicKey × Vectors × Ciphertext) =>
    let key := decapsulate O x.1 x.2.1 x.2.2
    Law.pure (key.isSome, key.getD 0)) (2 ^ 38)

/-- The bound on the eavesdropper's time is needed: a program that tries every secret wins the game. -/
def GameCanBeWon : Prop := ∃ A, RunsWithHashes ∅ A (2 ^ 190) ∧ 0.99 ≤ advantage A

end EarlyWarning
