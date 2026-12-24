import TriangleKeys.Definitions.Layouts
import TriangleKeys.Definitions.Bilinear

/-!
# What is proved

Numbers refer to the paper. Each statement holds in every model `m`, and uses that one model for the hypothesis, for the
eavesdropper and, unless a second model `m'` is named, for the parties. Hardness at infinitely many `sizes` gives security at
infinitely many, and hardness at all large `sizes` gives security at all large ones.
-/

noncomputable section
namespace TriangleKeys
open Complexity Filter
set_option synthInstance.maxSize 512 -- The type of a transcript is too long for the default limit of instance search.

/-! ## Three square matrices -/

/-- **The introduction.** Either `ω = 2`, or triangles can be detected polynomially faster than matrices can be multiplied, or
Construction 2.1 costs polynomially more to break than to run, at infinitely many sizes. This holds for the model's exponent of
matrix multiplication, and also for the usual one of algebraic complexity. -/
def Trichotomy : Prop :=
  ∀ m, ∀ w ∈ [ω m, Shared.matMulExponent F2],
    w = 2 ∨ (∃ τ < w, Solvable m τ (HasClique 3)) ∨ ∃ E > 1, HasSecurityExponent m .infinitelyMany triangleProtocol E

/-- **Theorem 2.2,** with the sentences that follow it. If `ω > 2` and triangles are as hard as products, then breaking the
protocol is as hard as a square product. It has every security exponent below `ω / ω'`, and this ratio exceeds 1. -/
def MainTheorem : Prop :=
  ∀ m sizes, 2 < ω m → (∀ τ < ω m, Needs m sizes τ (HasClique 3)) →
    (∀ β < ω m, Withstands m sizes triangleProtocol β) ∧
    (∀ E < ω m / ω' m, HasSecurityExponent m sizes triangleProtocol E) ∧ 1 < ω m / ω' m

/-- **Section 9.2.** The parties of Construction 2.1 agree, and cost no more than a flat product. -/
def CostOfTheParties : Prop := ∀ m, ∀ w > ω' m, Works m triangleProtocol w

/-- **Section 9.2.** The parties may belong to another model `m'` than the eavesdropper, so they may be programs or explicit
circuits while she is any circuit. The exponent of their flat product is then the one of `m'`. A gap remains if `ω` is the usual
exponent of algebraic complexity. -/
def ExplicitParties : Prop :=
  ∀ m m' sizes, 2 < ω m → (∀ τ < ω m, Needs m sizes τ (HasClique 3)) →
    (∀ E < ω m / ω' m', ∃ ν > 0, Works m' triangleProtocol ν ∧ Withstands m sizes triangleProtocol (ν * E)) ∧
    (ω m = Shared.matMulExponent F2 → 1 < ω m / ω' m')

/-- **Section 9.2.** For the usual exponent of algebraic complexity, the three alternatives hold with parties in any model `m'`. -/
def ExplicitTrichotomy : Prop :=
  ∀ m m', let w := Shared.matMulExponent F2
    w = 2 ∨ (∃ τ < w, Solvable m τ (HasClique 3)) ∨
      ∃ E > 1, ∃ ν > 0, Works m' triangleProtocol ν ∧ Withstands m .infinitelyMany triangleProtocol (ν * E)

/-- **Section 2.** Under the hypotheses of Theorem 2.2, Alice's message is a public key for many bits. -/
def PublicKey : Prop :=
  ∀ m sizes, 2 < ω m → (∀ τ < ω m, Needs m sizes τ (HasClique 3)) → ∀ β < ω m, EncryptsManyBits m sizes triangleProtocol β

/-- **Section 6.** The map `(X, Y, Z, u, i) ↦ (X, Y, Z, u, F(i))` costs `Õ(s ^ 2)`. Under the hypotheses of Theorem 2.2, inverting
it costs nearly `s ^ ω`. -/
def OneWayFunction : Prop :=
  (∀ m, HasExponent m 2 fun s (p : _ × _) => .pure (p.1, value (triangleSum s) p.1 p.2)) ∧
  ∀ m sizes, 2 < ω m → (∀ τ < ω m, Needs m sizes τ (HasClique 3)) → ∀ β < ω m, OneWay m sizes triangleSum β

/-- The exponent `β_τ` of (9.1). -/
def eveExponent (m : Model) (τ : ℝ) : ℝ := 3 - (3 - τ) * (ω m - 2) / (τ - 2)

/-- **Theorem 9.3,** and Corollary 8.11 for this protocol. If triangles need `n ^ τ`, and `β_τ` is above the parties' exponent,
then an attack needs nearly `s ^ β_τ`. -/
def FixedHardness : Prop :=
  ∀ m sizes τ β, 2 < τ → Needs m sizes τ (HasClique 3) → ω' m < β → β < eveExponent m τ →
    Withstands m sizes triangleProtocol β ∧ OneWay m sizes triangleSum β ∧ EncryptsManyBits m sizes triangleProtocol β

/-- **Section 4.** Triangles may be slightly easier than products: one exponent above `4 - 4 / ω` gives a gap. (The paper's
number 2.314 comes from the published bound `ω < 2.372`, and 2.317 from the bound that is proved here.) -/
def Threshold : Prop :=
  ∀ m, 4 - 4 / ω m < 2.317 ∧
    ∀ sizes, ∀ τ > 4 - 4 / ω m, Needs m sizes τ (HasClique 3) → ∃ E > 1, HasSecurityExponent m sizes triangleProtocol E

/-- **Section 9.2,** after the proof of Theorem 2.2. Above a threshold that is at most `4 - 4 / ω`, the exponent `β_τ` exceeds
`ω'`, and the protocol has every security exponent below their ratio. -/
def ExponentFromHardness : Prop :=
  ∀ m, let threshold := (3 * ω m - 2 * ω' m) / (1 + ω m - ω' m)
    threshold ≤ 4 - 4 / ω m ∧ ∀ sizes, ∀ τ > threshold, Needs m sizes τ (HasClique 3) →
      1 < eveExponent m τ / ω' m ∧ ∀ E < eveExponent m τ / ω' m, HasSecurityExponent m sizes triangleProtocol E

/-! ## The limits of the gap -/

/-- **Inequality (2.2),** and the comparison with the usual exponents of algebraic complexity. -/
def ExponentsOfProducts : Prop :=
  ∀ m, 2 ≤ ω' m ∧ ω' m ≤ 1 + ω m / 2 ∧ ω' m ≤ bilinearExponent 1 1 0.5 ∧
    ω m ≤ Shared.matMulExponent F2 ∧ Shared.matMulExponent F2 < 2.376

/-- **Lemma 9.2.** Triangles are no harder than products. -/
def TrianglesFromProducts : Prop := ∀ m, ∀ w > ω m, Solvable m w (HasClique 3)

/-- **Section 5.** At the cost of a square product, Eve learns the key. At the cost of a party, she still gains `1 / √s`, so the
advantage cannot be made negligible. -/
def Attacks : Prop :=
  let Eavesdropper := ∀ s, Transcript (Matrices (Nat.clog 2 s)) (Nat.clog 2 s) → Law F2
  ∀ m, (∀ β > ω m, ∃ eve : Eavesdropper, HasCost m (· ^ β) eve ∧
      Negligible fun s => 1 / 2 - (triangleProtocol s).advantage (eve s)) ∧
    ∀ β > ω' m, ∃ eve : Eavesdropper, HasCost m (· ^ β) eve ∧
      ∀ᶠ s : ℕ in atTop, 1 / √s ≤ (triangleProtocol s).advantage (eve s)

/-- **The introduction and Section 2.** However its parties are implemented, a security exponent of Construction 2.1 is at most
`ω / 2`. So it is below 1.19, and there is no gap if `ω = 2`. -/
def GapIsSmall : Prop := ∀ m sizes E, HasSecurityExponent m sizes triangleProtocol E → E ≤ ω m / 2 ∧ E < 1.19

/-! ## Any pattern -/

/-- **Theorem 8.9,** for `ε = 1 / D n` and an eavesdropper of cost `Õ(n ^ σ)`. One algorithm, whose cost is (8.4), solves
the problem of the layout at every large size at which her advantage is at least `ε`. -/
def Reduction : Prop :=
  ∀ m P (Λ : ℕ → Layout P) q ν γ, HasExponents m Λ q ν γ →
  ∀ (D : ℕ → ℕ) ξ, (∀ n, 0 < D n) → (PolyTime fun n : Binary ℕ => Binary.mk (D n.val)) → SoftO ξ (D ·) →
  ∀ (eve : ∀ n, Transcript (∀ f, (Λ n).Table f) (Λ n).indexBits → Law F2) σ, HasExponent m σ eve →
    ∃ A : ∀ n, (Λ n).Input F2 → Law Prop, HasExponent m (max (q + max σ ν) γ + 2 * ξ) A ∧ ∀ᶠ n in atTop,
      let ε : ℝ := 1 / D n
      4 * listLength (Λ n).indexBits / 2 ^ (Λ n).indexBits ≤ ε → ε ≤ |(Λ n).protocol.advantage (eve n)| →
        Solves (A n) (Λ n).HasSolution

/-- **Lemma 8.5 and Corollaries 8.10 and 8.11.** The protocol of a layout works at the evaluation cost. It has a gap if the
problem of the layout is harder than masking, and harder than running a party on every tuple of blocks. -/
def AnyPattern : Prop :=
  ∀ m P (Λ : ℕ → Layout P) q ν γ, HasExponents m Λ q ν γ →
    let protocol n := (Λ n).protocol
    Works m protocol ν ∧ ∀ sizes, ∀ τ > max γ (q + ν), Needs m sizes τ (fun n => (Λ n).HasSolution) →
      ∀ E < (τ - q) / ν, Withstands m sizes protocol (ν * E) ∧ EncryptsManyBits m sizes protocol (ν * E)

/-! ## Unequal blocks, and cliques of four vertices

Each family is explicit, since the same protocols work in every model, among them programs and explicit circuits. -/

/-- **Theorem 9.5.** With another layout, a gap follows as soon as triangles need more than `n ^ 2.2323`. -/
def UnequalBlocks : Prop :=
  ∃ (P : Pattern) (Λ : ℕ → Layout P), ∀ m,
    let protocol n := (Λ n).protocol
    Works m protocol 1.8322 ∧ ∀ sizes, ∀ τ > 2.2323, Needs m sizes τ (HasClique 3) →
      ∀ E < (τ - 0.4) / 1.8322, Withstands m sizes protocol (1.8322 * E)

/-- **Theorem 10.1.** A gap follows if 4-cliques need polynomially more than `n ^ 3`. -/
def FourCliques : Prop :=
  ∃ (P : Pattern) (Λ : ℕ → Layout P), ∀ m,
    let protocol n := (Λ n).protocol
    Works m protocol (195 / 106) ∧ ∀ sizes, ∀ τ > 3, Needs m sizes τ (HasClique 4) →
      ∀ E < 1 + (τ - 3) / 1.84, Withstands m sizes protocol (195 / 106 * E)

/-- **Section 5.** A 4-clique is found with the product of an `n ^ 2 × n` matrix and an `n × n` matrix. So the hypothesis of
Theorem 10.1 is false if `ω = 2`. -/
def FourCliquesFromProducts : Prop := ∀ m, ∀ w > min (1 + ω m) (bilinearExponent 2 1 1), Solvable m w (HasClique 4)

/-! ## The appendix -/

/-- **Table 1.** -/
def RectangularProducts : Prop :=
  bilinearExponent 1 1 1 < 2.37598 ∧ bilinearExponent 1 1 0.5 < 2.04730 ∧
  bilinearExponent 1 1 0.81 < 2.23209 ∧ bilinearExponent 1.19 0.81 0.79 < 2.23223 ∧
  bilinearExponent 1 0.81 0.395 < 1.83192 ∧ bilinearExponent 1.65 1.06 1 < 2.97927 ∧
  bilinearExponent 1.41 1.3 0.65 < 2.76300 ∧ bilinearExponent 1 0.35 0.1 < 1.35050 ∧
  bilinearExponent 1.27 1.06 0.35 < 2.33132 ∧ bilinearExponent 1.06 0.69 0.65 < 1.92638

end TriangleKeys
