import ThreeXors.Compression
import ThreeXors.GeneralTheorem.Parameters.ConstantsAtOneScale

/-! # Making the factors independent

Parts VI and VII of the paper. The scheme rests on two claims about products of *independent uniform* thin tables, but
the factors of a pad are correlated. A factor becomes uniform if a mask is added to it, and the cross terms then behave
like a garbled AND gate (Section 2.3):

    (R + a P) (R' + b Q) = R R' + a · P R' + b · R Q + ab · P Q.

So a reduction can garble the circuit of the hint problem inside the products. It starts from the unknown term
τ · (uniform table), where τ is the hidden bit, and moves it down to the inputs, where the labels that the circuit
computes cancel it. A distinguisher would reveal τ. The circuit is prepared in `IndependentFactors/ShallowCircuit`
(Sections 16.2 to 16.4).

`X.Holds s ε` says that the tool X is secure: it can be realized with advantage ε against size s. `¬Solved φ v₀ s ε`
says that the hint problem for the labels φ and the hidden bit v₀ is hard. -/
open scoped Classical

set_option synthInstance.maxSize 4096
namespace IndependentFactors
open Pke Pke.Keys Pke.IndependentFactors

/-! ## Three tools

The tools are those of Section 19.1. *Open* turns a pad into a single product, and *Copy* replaces a known product by
one whose factors depend only on fresh keys. Both follow from pads alone (`IndependentFactors/CopyAndOpen`, Sections
21.1 to 21.4). The third tool needs more (`IndependentFactors/Share`, Section 20). -/

/-- **Share,** Theorem 20.26(a). Each of the products P is a sum of two sides, up to a remainder and multiples of the
aggregates, and the aggregates together with either one side hide its factors. This needs pads, and at each of the b
stages a secure row scheme, which a separate and simpler reduction derives from the hint problem
(`IndependentFactors/Rows`, Theorem 20.11). -/
theorem share {Node X Class : Type} {C : Codes} [Fintype Node] [Fintype X] [DecidableEq X] [Fintype Class]
    {σ : System Node C X} (F : Fall σ) {P : Pairs X} {b l idx idx' size s : ℕ} {ε η : ℝ}
    (names : P.Names C.Chunk l) (classOf : P.O → Class) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (pads : F.full.Holds idx' size s ε)
    (pseudorandom : ∀ b' < b, ∀ D Sg S, Disjoint D Sg → (rows (F.cut b') F.V F.Jx D Sg S).Holds idx s η)
    (few : ∀ b' < b, Fintype.card (F.Row b') + Fintype.card (F.Col b') + 1 ≤ 2 ^ idx) :
    (F.fall b names classOf).Holds (fun _ _ => True) s (3 * b * (Fintype.card C.Chunk ^ F.width b l) ^ 2 * (η + ε)) :=
  F.holds_fall names classOf hε hη pads pseudorandom few

/-! ## The reduction

Section 19.2 explains it informally. `IndependentFactors/QuadraticGenerator` has the reduction, and then chooses large
windows to which it applies (Theorem 21.32). Together these prove Claim 1. -/

/-- **The quadratic generator,** Theorem 21.22. Let the windows of the setting T satisfy the required inclusions
(`Good`). Assume the tools: Open for the masks (`opening`), Copy for the unknown terms (`norm`), Share for the inputs,
and Copy for the two sides. Assume that tables can be encrypted under the labels φ so that a circuit decrypts the
selected ones (`CarriesAll`, from the weak pseudorandom function), and that the hint problem is hard. Then Y₀ + Σ Yᵢ Yᵢ'
is pseudorandom, for independent uniform tables from the spaces `T.words`. The loss is polynomial in Z. -/
theorem quadratic_generator : ∃ k, ∀ {X V Cm Jx R P : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm]
    [Nonempty Cm] [Fintype Jx] [Bits R] [Bits P] [Finite P] [Nonempty P]
    (T : Quad.Setting X V Cm Jx) (φ : R × (V → F2) → V → P) (v₀ : V) {Z s s' : ℕ} {ε : ℝ},
    T.Good → T.opening.Holds s ε → T.norm.Holds s ε → T.copy.Holds s ε → T.share.Holds (fun _ _ => True) s ε →
    CarriesAll φ X (Quad.Item V Cm) (·.1) (Fintype.card Jx) Z s ε → ¬Solved φ v₀ s ε →
    2 ^ Fintype.card X + T.count + 2 ≤ Z → s' + Z ^ k ≤ s →
    Pseudorandom s' (Z ^ k * ε) fun Y : ∀ o, T.words o =>
      (Y none : Table X) + ∑ i, (Y (some (i, 0)) : Table X) * Y (some (i, 1)) :=
  good_setting_is_secure

/-! ## Invariance under shifts

Claim 2, on the noise, comes from one property, invariance under shifts (Definition 13.12; see `Compression`). Its proof
follows the same plan (Section 22), but the noise has to stay biased. So the aggregates are published, and the statement
is made only at their common zeros. The circuit must be shallow. And thin remainders cannot be absorbed, so they are
canceled again, a constant number of times. Listing all the terms that can arise is the longest part of the proof
(`IndependentFactors/Shifts`). -/

/-- **Invariance under shifts,** a form of Theorem 26.51. S lists the spaces A and B of the noise, the circuits, and the
names of all terms. Assume the tools (`Laws`: pads, rows, and Claim 1 at every cut), a weak pseudorandom function, and
a hard hint problem. Then the noise is invariant under shifts. The loss is a power of Z = 2^n whose exponent depends
only on the number of passes and the height of the sharings, which are constants where the theorem is used. The first
three hypotheses are bounds on sizes. `exists_shift_invariance` adds that the aggregates are few (Theorem 27.20(b)). -/
theorem invariance_under_shifts (S : Shift.Whole) {k u a b c e m idx s s' : ℕ} {ε : ℝ}
    (small : S.Small k u a b c) (room : S.Room S.τ u a b c e m) (short : S.ν.Short e) (hε : 0 ≤ ε)
    (tools : S.toSetting.Laws S.τ idx s ε)
    (function : WeakPrfs.Helped (Fin (2 ^ (2 * S.n))) S.prf s ε)
    (hint : ¬Solved S.labels S.v₀ s ε) (size : (s' + 1) * 2 ^ (40 * S.n) ≤ s) :
    BiasedNoise.Chart.Shifts S.seedSpace S.A.chart S.B.chart none s' (2 ^ ((S.depth + S.ht + 52) * S.n) * ε) :=
  WeakPrfs.whole_shifts small room short hε tools function hint size

/-! ## Both claims, for the spaces of the scheme -/

/-- A form of Proposition 29.10. For tables of length Z = 2^n, almost every public random string gives two objects in
time polynomial in Z: a noisy encoding of cell programs that compresses (`HasNoisyEncoding`), and a generator
(`HasGenerator`). Both are secure if there are pads, a weak pseudorandom function of small depth and a hard hint
problem. The proof, in `GeneralTheorem/Parameters/ConstantsAtOneScale`, draws the windows and rests on the lemmas that
the theorems above and `Compression.encoding_hides_input` restate. -/
theorem compression_and_generator : Pke.Schemes.AtOneScale :=
  Pke.Schemes.scaleU

end IndependentFactors
