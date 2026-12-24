import EitherKEM.LWE.WithoutSecretKey
import OneInstance.Definitions.Challenges
/-!
# The experiment (Step 4 of Theorem 11.5)

The experiment receives the matrix `Â`, which contains the public key, and the vectors `v` that mask the messages of the
challenges. It makes all the other choices itself, runs the attacker, and stops her as soon as one of her queries is
about the salt and the message of a challenge. It never needs a secret vector or the stream of a challenge.

The paper recognizes these queries with a random function `M`. Here the experiment looks them up in a table.
-/
noncomputable section
namespace EitherKEM.LWE
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
variable {L : Level} (X : L.Implementation) {J : ℕ} (B : L.LWEAttacker J)

/-- The queries of an attacker on the LWE component. -/
abbrev Queries (L : Level) : QuantumInterface := EitherKEM.queries L.code L.CiphertextPosition₂ Unit hashGates L.d

/-- The choices that a test has built in. It takes the pads Γ and the hash function `H` from its random function. -/
structure Choices (L : Level) (J : ℕ) where
  (seed ζ : Seed)
  /-- The salts and the messages of the challenges. -/
  point : Fin J → L.Point
  tag : Fin J → Tag
  /-- The blocks into which the matrix is written. -/
  blocks : Blocks L
  /-- The attacker's keys are derived from these strings. -/
  preKey : Fin J → Seed

/-- Apart from the matrix seed and ζ, which may be anything, they are uniform. -/
def choices (seed ζ : Seed) : Law (Choices L J) :=
  (unif _).bind fun point => (unif _).bind fun tag => (unif _).bind fun blocks =>
    (unif _).map fun preKey => { seed, ζ, point, tag, blocks, preKey }

/-- What a message adds to the vectors that mask it. -/
def encode (μ : L.Message) : L.lwe.Challenge := fun j => 0 ⧺ fun i => if μ (j, i) = 1 then 4096 else 0

/-- The matrix `A`, whose transpose is at the top of `Â`. -/
def squareOf (Â : L.lwe.TestMatrix) : L.SquareMatrix := Â.toRows₁.transpose

/-- The public key and the challenges. -/
def Choices.shown (ω : Choices L J) (Â : L.lwe.TestMatrix) (v : Fin J → L.lwe.Challenge) : Shown L J where
  pk := ω.seed ⧺ pack fun p => Â (inr p.1) p.2
  ζ := ω.ζ
  core c := ω.point c ∘ inl ⧺ ω.tag c ⧺ pack (uncurry (v c + encode (ω.point c ∘ inr)))

variable [L.Listed]

/-- The hash function, with the matrix programmed into it and the message in every tag. -/
def Choices.hash (ω : Choices L J) (Â : L.lwe.TestMatrix) (Γ : Pads L) (H : L.Hash) : L.Hash :=
  retagged ω.seed Γ (programmed ω.seed ω.blocks (squareOf Â) H)

/-- In an input of domain 49, each bit of the salt and the message stands at a fixed position. -/
theorem exists_pointPlace (i : L.PointPosition) :
    ∃ position : L.code.HashInput, ∀ a k, L.coinsRegion.query a k position = a.2 i := by
  have string := exists_string_position (P := L.code) (k := 320 + 320 + OneInstance.ℓB * L.ℓA)
    (by have := L.sizes; simp only [OneInstance.ℓB]; omega)
  rcases i with i | i
  · exact (string (.castAdd _ (.natAdd 320 i))).imp fun _ h _ _ =>
      (h ..).trans ((Fin.append_left ..).trans (Fin.append_right ..))
  · exact (string (.natAdd _ (finProdFinEquiv i))).imp fun _ h _ _ => (h ..).trans (by simp)

def pointPlace (i : L.PointPosition) : L.code.HashInput := (exists_pointPlace i).choose

/-- The salt and the message that a query is about. Its answer depends on no other stream of domain 49. -/
def about (pk : Bits L.KeyPosition₂) (Γ : Pads L) : ∀ k, Bits ((Queries L).Query k) → L.Point
  | .hash, q => q ∘ pointPlace
  | .decaps, ct => fromTag Γ (X.relabel pk ct)

section
variable (v : Shown L J) (Γ : Pads L) (H : L.Hash) (key : Fin J → Key L.code) (x : Fin J → L.Point)

/-- The run is punctured at the queries about the points `x`. -/
def punctures : QuerySet (Queries L) := fun k q => ∃ c, x c = about X v.pk Γ k q

/-- The stop `q` counts for the challenge `c`. If `measured` is set, only stops at measurements count. -/
def Counts (measured : Bool) (c : Fin J) (q : Stop (Queries L)) : Prop :=
  x c = about X v.pk Γ q.kind q.input ∧ (measured → q.superposed)

/-- One punctured run of the attacker. The outcome is the set of challenges for which it stops. -/
def oneRun (measured : Bool) : Law (Set (Fin J)) :=
  (puncturedRun B (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x) (input X v key)).map
    fun stop => {c | ∃ q ∈ stop, Counts X v Γ x measured c q}

theorem pr_oneRun (measured : Bool) (S : Fin J → Prop) :
    (oneRun X B v Γ H key x measured).pr (fun stopped => ∃ c, S c ∧ c ∈ stopped) =
      stopsAt B (twoOracles H (answer X (fromTag Γ) v H)) (punctures X v Γ x) (input X v key)
        fun q => ∃ c, S c ∧ Counts X v Γ x measured c q :=
  (Law.pr_map ..).trans <| Law.pr_congr _ fun _ =>
    ⟨fun ⟨c, hc, q, hq, h⟩ => ⟨q, hq, c, hc, h⟩, fun ⟨q, hq, c, hc, h⟩ => ⟨c, hc, q, hq, h⟩⟩

end

/-- The experiment for given choices. -/
def Choices.run (ω : Choices L J) (measured : Bool) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (unif (Pads L)).bind fun Γ => (unif L.Hash).bind fun H =>
    oneRun X B (ω.shown Â v) Γ (ω.hash Â Γ H) (keys X (ω.shown Â v) H ω.preKey) ω.point measured

/-- **The experiment.** -/
def experiment (seed ζ : Seed) (measured : Bool) : L.lwe.Experiment J (Set (Fin J)) := fun Â v =>
  (choices seed ζ).bind fun ω => ω.run X B measured Â v

/-- The probability that it stops when the key and the challenges are honest. This is the paper's `p`, or `p_q` if
`measured` is set. -/
def stopChance (seed ζ : Seed) (measured : Bool) : ℝ :=
  (L.lwe.real (experiment X B seed ζ measured)).pr fun stopped => ∃ c, c ∈ stopped

end EitherKEM.LWE
