import ShannonKEM.Definitions.Assumptions
import ShannonKEM.Definitions.ChosenCiphertext
import ShannonKEM.Definitions.Decoder
/-!
# Correctness, and security against classical attackers

The hash function is a random oracle throughout.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical Sum
open scoped Matrix

namespace Params
variable (P : Params)

/-! ## The scheme -/

/-- The lengths of a public key and a ciphertext, in bytes. -/
def HasSizes (publicKey ciphertext : ℕ) : Prop :=
  Fintype.card P.KeyPosition = 8 * publicKey ∧ Fintype.card P.CiphertextPosition = 8 * ciphertext

/-- The specified decoder always returns a message. If one is decodable, it returns that one. So it
qualifies for an `Implementation`, and the definition of `Decodable` need not be trusted. -/
def DecoderIsAdmissible : Prop :=
  ∀ W T y, (∃ μ : Bits (Fin P.m), P.code.DecodesTo W T y μ) ∧
    ∀ μ μ' : Bits (Fin P.m), P.code.Decodable W T y μ → P.code.DecodesTo W T y μ' → μ' = μ

/-- There is an implementation with the specified decoder. -/
def HasImplementation : Prop :=
  ∃ X : P.Implementation, ∀ W T y, P.code.DecodesTo W T y (X.decode W T y)

/-! ## Decryption failures -/

/-- The vector has exactly `t` ones. -/
def HasWeight (e : P.SecretVector) : Prop := hammingNorm e = P.t

/-- The recipient decodes the sender's message, and both obtain the same shared key. -/
def Implementation.Agrees {P : Params} (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey)
    (x : P.Point) : Prop :=
  X.decrypt H sk (encrypt H (publicKey H sk) x) = x ∘ inr ∧
    X.decaps H sk (X.encaps H (publicKey H sk) x).1 = (X.encaps H (publicKey H sk) x).2

/-- **The failure bound for every key.** Fix any vectors that pass the overlap test, any matrix, any
slot strings and any message. Over the rest of the hash function, the exchange fails with
probability at most `δ`. -/
def EveryKeyRarelyFails (δ : ℝ) : Prop :=
  ∀ (X : P.Implementation) (sk : P.SecretKey) (H₀ : P.Hash) (x : P.Point),
    (∀ i, P.HasWeight (sk.vectors i)) → Slots.PassesOverlapTest P.overlap sk.vectors →
    ((unif P.Hash).cond fun H => row H sk.seed = row H₀ sk.seed).pr (fun H => ¬ X.Agrees H sk x) ≤ δ

/-- **The failure bound on average**, where an error of KeyGen counts as a failure too. -/
def RarelyFails (δ : ℝ) : Prop :=
  ∀ (X : P.Implementation) (s₀ : MasterSeed) (x : P.Point),
    (unif P.Hash).pr (fun H => ¬ ∃ sk, keyGen H s₀ = some sk ∧ X.Agrees H sk x) ≤ δ

/-! ## Transcripts of the basic scheme -/

/-- The positions of a transcript: the matrix `Â`, and the sender's syndromes as further columns. -/
abbrev Transcript : Type := (Fin P.k ⊕ Fin P.ℓA) × (Fin P.k ⊕ Fin P.ℓB)

/-- A real transcript has a uniform matrix, and the syndromes of uniform vectors of weight `t`. -/
def realTranscript : Law (Bits P.Transcript) :=
  let vector := (unif P.SecretVector).cond P.HasWeight
  (unif (Matrix (Fin P.k) (Fin P.k) Bit)).bind fun A =>
  (vector.iid (Fin P.ℓA)).bind fun e => (vector.iid (Fin P.ℓB)).map fun f =>
    let extended := Matrix.fromRows Aᵀ (.of fun i => e i ∘ inl + A *ᵥ (e i ∘ inr))
    fun (r, c) => (extended r ⧺ fun j => syndrome extended (f j) r) c

end Params

/-! ## Security -/

/-- A parameter set, with the numbers of the classical theorems. -/
structure ClassicalLevel where
  params : Params
  /-- The decoding problem on which it rests. -/
  problem : SD
  /-- Key search on AES costs 2^lam gates. -/
  lam : ℕ
  /-- A decapsulation query counts as about one encryption. -/
  d : ℕ
  /-- The solver's overhead, about one Gaussian elimination. -/
  G : ℕ

-- Each problem is SD(2 k, k + ℓ_A + c, t), with c = 216, 277 and 341 additional checks.

def classicalLevel1 : ClassicalLevel :=
  { params := shannonKEM1, problem := ⟨127488, 64044, 248⟩, lam := 143, d := 2 ^ 35, G := 2 ^ 50 }

def classicalLevel3 : ClassicalLevel :=
  { params := shannonKEM3, problem := ⟨216576, 108677, 332⟩, lam := 207, d := 2 ^ 37, G := 2 ^ 53 }

def classicalLevel5 : ClassicalLevel :=
  { params := shannonKEM5, problem := ⟨364544, 182739, 428⟩, lam := 272, d := 2 ^ 38, G := 2 ^ 55 }

namespace ClassicalLevel
variable (L : ClassicalLevel)

/-- **The square-root bound**, with the loss `Φ`. If decoding is hard at a cost `W ≤ most`, then the
square root of the probability that a test accepts is not much larger for real transcripts than for
uniform ones. This is the bound at the dimensions of the scheme and with the faster solver of Part
III. The solver of Part I works for all dimensions. It loses five more bits, and its overhead is counted
more crudely. -/
def SquareRootBound (Φ most : ℕ) : Prop :=
  ∀ (W : ℕ) (test : ClassicalProgram noQueries L.params.Transcript Unit),
    0 < W → W ≤ most → L.problem.IsHard W →
    √(L.params.realTranscript.pr (test.eval · () = 1)) ≤
      √((unif (Bits L.params.Transcript)).pr (test.eval · () = 1)) +
        √(Φ * (test.cost + 2 * L.G) / W)

/-- **The main theorem.** If decoding is hard at the cost `W`, then a chosen-ciphertext attack on up
to `most` ciphertexts does no better than key search. A hash query costs the attacker 2^14. -/
def MatchesKeySearch (most : ℕ) (W : ℝ) : Prop :=
  L.problem.IsHard W → ∀ (X : L.params.Implementation) (S : ℕ), S ≤ most →
    ∀ E : ClassicalProgram (L.params.attackerQueries (2 ^ 14) L.d) (L.params.Challenge S) Unit,
      X.advantage E.accepts ≤ (E.cost + L.G + 2 ^ 37 * (1 + S)) / 2 ^ L.lam

/-- The cost `W` lies `bits` bits below the iterations of Prange's algorithm. -/
def HasMargin (W : ℝ) (bits : ℕ) : Prop := 2 ^ bits * W ≤ L.problem.baseline

end ClassicalLevel

/-! ## The theorems -/

/-- The sizes of the three parameter sets. -/
def Sizes : Prop :=
  shannonKEM1.HasSizes 669352 622587 ∧ shannonKEM3.HasSizes 1516072 1382364 ∧
  shannonKEM5.HasSizes 2870824 2736234

/-- The theorems apply to the specified decoder. -/
def SpecifiedDecoder : Prop :=
  ∀ P ∈ [shannonKEM1, shannonKEM3, shannonKEM5], P.DecoderIsAdmissible ∧ P.HasImplementation

/-- Decryption almost never fails. -/
def DecryptionRarelyFails : Prop :=
  shannonKEM1.EveryKeyRarelyFails (1 / 2 ^ 128) ∧ shannonKEM1.RarelyFails (1 / 2 ^ 134) ∧
  shannonKEM3.EveryKeyRarelyFails (1 / 2 ^ 192) ∧ shannonKEM3.RarelyFails (1 / 2 ^ 198) ∧
  shannonKEM5.EveryKeyRarelyFails (1 / 2 ^ 256) ∧ shannonKEM5.RarelyFails (1 / 2 ^ 264)

/-- The reduction loses 24, 25 and 26 bits. -/
def SquareRootBounds : Prop :=
  classicalLevel1.SquareRootBound (2 ^ 24) (2 ^ 240) ∧
  classicalLevel3.SquareRootBound (2 ^ 25) (2 ^ 304) ∧
  classicalLevel5.SquareRootBound (2 ^ 26) (2 ^ 370)

/-- Theorem 5.1: one ciphertext. -/
def ClassicalAttackers : Prop :=
  classicalLevel1.MatchesKeySearch 1 (2 ^ 167) ∧ classicalLevel3.MatchesKeySearch 1 (2 ^ 232) ∧
  classicalLevel5.MatchesKeySearch 1 (2 ^ 298)

/-- A million ciphertexts for one key. -/
def ClassicalAttackersOnManyCiphertexts : Prop :=
  classicalLevel1.MatchesKeySearch (2 ^ 20) (2 ^ (185.1 : ℝ)) ∧
  classicalLevel3.MatchesKeySearch (2 ^ 20) (2 ^ (250.1 : ℝ)) ∧
  classicalLevel5.MatchesKeySearch (2 ^ 20) (2 ^ (316.2 : ℝ))

/-- The margins of these two theorems. -/
def ClassicalMargins : Prop :=
  classicalLevel1.HasMargin (2 ^ 167) 79 ∧ classicalLevel1.HasMargin (2 ^ (185.1 : ℝ)) 61 ∧
  classicalLevel3.HasMargin (2 ^ 232) 98 ∧ classicalLevel3.HasMargin (2 ^ (250.1 : ℝ)) 80 ∧
  classicalLevel5.HasMargin (2 ^ 298) 128 ∧ classicalLevel5.HasMargin (2 ^ (316.2 : ℝ)) 110

end ShannonKEM.KEM
