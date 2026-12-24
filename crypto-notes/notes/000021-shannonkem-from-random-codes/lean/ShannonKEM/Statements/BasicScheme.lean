import ShannonKEM.Definitions.Assumptions
import ShannonKEM.Definitions.ChosenCiphertext
/-!
# Alekhnovich's exchange, and the reduction that counts a rare event

Sections 2 and 3 of the paper, for all dimensions. They have the idea of the proof without the details
of ShannonKEM.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Sum
open scoped Matrix

structure Dimensions where
  /-- The matrix `A` has `k` rows and `k` columns. -/
  k : ℕ
  /-- A secret vector has length `2 k` and weight `t`. -/
  t : ℕ
  /-- The recipient and the sender have so many secret vectors. -/
  (ℓA ℓB : ℕ)
  /-- The solver's instance has so many additional checks. -/
  c : ℕ

namespace Dimensions
variable (D : Dimensions)

/-! ## The basic KEM -/

abbrev Secret : Type := Bits (Fin D.k ⊕ Fin D.k)

/-- A secret vector is uniform of weight `t`. -/
def secretVector : Law D.Secret := (unif _).cond fun e => hammingNorm e = D.t

/-- The rows of `Â`, and the positions of a component of the ciphertext. -/
abbrev Row : Type := Fin D.k ⊕ Fin D.ℓA

/-- The matrix `Â`: the transpose of `A`, with the public key `y_i = u_i + A v_i` as further rows. -/
def withPublicKey (A : Matrix (Fin D.k) (Fin D.k) Bit) (e : Fin D.ℓA → D.Secret) :
    Matrix D.Row (Fin D.k) Bit :=
  .fromRows Aᵀ (.of fun i => e i ∘ inl + A *ᵥ (e i ∘ inr))

/-- The ciphertext: the sender's syndromes under `C = Â`, plus the encoded message. -/
def ciphertext (C : Matrix D.Row (Fin D.k) Bit) (f : Fin D.ℓB → D.Secret)
    (encoded : Fin D.ℓB → Bits D.Row) (j : Fin D.ℓB) : Bits D.Row :=
  syndrome C (f j) + encoded j

/-- What the recipient computes from a component. -/
def strip (e : Fin D.ℓA → D.Secret) (z : Bits D.Row) : Bits (Fin D.ℓA) :=
  fun i => z (inr i) + (z ∘ inl) ⬝ᵥ (e i ∘ inr)

/-- The noise bit `⟨u, w⟩ + ⟨v, x⟩` of the vectors `(u, v)` and `(x, w)`. -/
def noise (e f : D.Secret) : Bit := (e ∘ inl) ⬝ᵥ (f ∘ inr) + (e ∘ inr) ⬝ᵥ (f ∘ inl)

/-- The probability that a noise bit is 1. -/
def noiseRate : ℝ := D.secretVector.ex fun f => D.secretVector.pr (D.noise · f = 1)

/-- The positions of `Â`, and of ℓ_B further columns. -/
abbrev Transcript : Type := D.Row × (Fin D.k ⊕ Fin D.ℓB)

def transcript (C : Matrix D.Row (Fin D.k) Bit) (s : Fin D.ℓB → Bits D.Row) : Bits D.Transcript :=
  fun (r, c) => (C r ⧺ fun j => s j r) c

/-- In a real transcript, the public key and the further columns are syndromes. -/
def realTranscript : Law (Bits D.Transcript) :=
  (unif _).bind fun A => (D.secretVector.iid _).bind fun e => (D.secretVector.iid _).map fun f =>
    D.transcript (D.withPublicKey A e) fun j => syndrome (D.withPublicKey A e) (f j)

/-! ## The eavesdropper -/

/-- A hash function from messages of `m` bits to keys of `ℓK` bits, at the cost `h` for a query. -/
abbrev hashing (m ℓK h : ℕ) : Interface := ⟨Unit, fun _ => Fin m, fun _ => Fin ℓK, fun _ => h⟩

/-- The probability that `E` accepts, given `A`, a public key, a ciphertext, and either the shared key
or a uniform string. The hash function is a random oracle. -/
def passiveGame {m ℓK h : ℕ} (enc : Bits (Fin m) → Fin D.ℓB → Bits D.Row)
    (E : ClassicalProgram (hashing m ℓK h) (D.Transcript ⊕ Fin ℓK) Unit) (real : Bool) : ℝ :=
  (unif _).ex fun A => (D.secretVector.iid _).ex fun e => (D.secretVector.iid _).ex fun f =>
  (unif _).ex fun μ => (unif _).ex fun random => (unif (Bits (Fin m) → Bits (Fin ℓK))).ex fun H =>
    let C := D.withPublicKey A e
    E.accepts (fun _ => H) (D.transcript C (D.ciphertext C f (enc μ)) ⧺ if real then H μ else random)

/-! ## The assumption and the loss -/

abbrev n : ℕ := 2 * D.k
abbrev r : ℕ := D.k + D.ℓA + D.c

/-- The paper's conditions on the dimensions. -/
structure Admissible : Prop where
  positive : 0 < D.t ∧ 0 < D.ℓA ∧ 0 < D.ℓB
  rows : D.k + D.t + 3 ≤ D.r ∧ D.r ≤ D.n
  few : D.ℓB ≤ D.n

/-- Decoding is hard at the cost `W`, which the additional checks are enough for. The solver's overhead
`G` is at least `100 n³`. -/
structure Assumption (W : ℝ) (G : ℕ) : Prop where
  hard : SD.IsHard ⟨D.n, D.r, D.t⟩ W
  range : 0 < W ∧ W ≤ 2 ^ D.c / 2 ^ 8 * G
  overhead : 100 * D.n ^ 3 ≤ G

def Φ₀ : ℝ := 8 * D.t * (D.ℓA + D.ℓB) ^ 2 * Real.log (8 * D.t)

end Dimensions

/-- The number of queries that a program makes. -/
def queryCount {I : Interface} {In Out : Type} (E : ClassicalProgram I In Out) : ℕ :=
  E.steps.countP (· matches .ask ..)

/-! ## The theorems -/

/-- **The matrix cancels.** The recipient sees the codeword of the message plus the noise bits. -/
def NoisyChannel : Prop :=
  ∀ (D : Dimensions) A e f encoded j,
    D.strip e (D.ciphertext (D.withPublicKey A e) f encoded j) =
      D.strip e (encoded j) + fun i => D.noise (e i) (f j)

/-- The dimensions of ShannonKEM-1 (see `SameDimensions`). -/
def dimensions1 : Dimensions := { k := 63744, t := 248, ℓA := 84, ℓB := 78, c := 216 }

/-- At these dimensions, 31% of the shared bits are wrong. -/
def NoiseRate : Prop := |dimensions1.noiseRate - 31 / 100| ≤ 1 / 200

/-- **The square-root bound.** A test is a randomized program of cost `T`. The square root of the
probability that it accepts is not much larger for a real transcript than for a uniform one. -/
def SquareRootBound : Prop :=
  ∀ (D : Dimensions) W G, D.Admissible → D.Assumption W G →
    ∀ (test : Law (ClassicalProgram noQueries D.Transcript Unit)) (T : ℕ),
      (∀ B ∈ test.support, B.cost ≤ T) →
      let accepts x := test.pr fun B => B.eval x () = 1
      √(D.realTranscript.ex accepts) ≤ √((unif _).ex accepts) + √(D.Φ₀ * (T + G) / W)

/-- **Security against an eavesdropper**, for any encoding of the messages. No square root is lost, since
both sides have one. A hash query costs her at least a look-up in a table and a comparison. -/
def PassiveSecurity : Prop :=
  ∀ (D : Dimensions) W G, D.Admissible → D.Assumption W G →
    ∀ m ℓK h, 4 * m + 3 * ℓK + 5 ≤ h →
    ∀ enc (E : ClassicalProgram (Dimensions.hashing m ℓK h) (D.Transcript ⊕ Fin ℓK) Unit),
      √|D.passiveGame enc E true - D.passiveGame enc E false| ≤
        √(queryCount E / 2 ^ m) + √(D.Φ₀ * (E.cost + 2 * G) / W)

/-- Both bounds apply at the dimensions of ShannonKEM-1, where they lose at most 29 bits. So they match key
search on AES-128 if decoding costs 2^172. -/
def LossAtLevel1 : Prop :=
  dimensions1.Admissible ∧ dimensions1.Φ₀ ≤ 2 ^ 29 ∧
    (SD.IsHard ⟨dimensions1.n, dimensions1.r, dimensions1.t⟩ (2 ^ 172) →
      dimensions1.Assumption (2 ^ 172) (2 ^ 58))

end ShannonKEM.KEM.Basic
