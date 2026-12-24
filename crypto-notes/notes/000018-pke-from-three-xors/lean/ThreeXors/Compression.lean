import ThreeXors.ThinTables
import ThreeXors.Compression.Encoding.BiasOfEncoding
import ThreeXors.Compression.Encoding.EncodingHidesInput
import ThreeXors.Compression.Decoding.RandomSpanningList
import ThreeXors.Compression.Noise.AbsorptionAndTranslation

/-! # Noise gives compression

Sections 5.2, 5.3 and 13. The output of a straight-line program on thin tables need not be thin. So we *guess* the value
of every wire and check the guesses. The resulting table is thin, and agrees with the output at each point with
probability above 1/2. Noise, which is itself thin and biased, makes it hide the input. The output is then published as
the majority of many such tables, each given by few of its entries.

| Folder | What it has |
|-|-|
| `Encoding` | noise systems, the encoding, its bias, and why it hides its input (Sections 13.2 to 13.4) |
| `Decoding` | cell programs and the compression scheme (Sections 13.1 and 13.5) |
| `Noise` | the noise polynomial, and what invariance under shifts gives (Sections 13.6 and 13.7) |
| `NoiseSpaces` | the spaces from which the noise is drawn (Section 24) |
| `NoiseSystem` | the constants, the codes and the coins, put together as a noise system (Sections 13.9, 27.5 and 28) |
| `RunningTime` | all of this is computable in polynomial time (Theorem 13.8(c) and part of Proposition 29.9) |

| Paper | Lean |
|-|-|
| straight-line program; t is the solution of the input v | `P : Shape ι`; `P.Runs v t` |
| T(v; μ, φ); the encoding, with its noise | `P.body v μ φ`; `N.text P v` |
| noise system; its spaces Σ, Γ, V, U, Π_j | `N : NoiseSystem X`; `N.mark`, `N.guess`, `N.word`, `N.thin`, `N.cof` |
| (Closure), (Cofactors) and (Range); (Bias) | `N.Spaces`; `N.Biased β` |
| (Absorption) and (Translation) | `N.Secure publicSet S ε` |
| indistinguishable on the public set, given its seed | `publicSet.Indist S ε` |

`law f` is the distribution of f at a uniform argument. `N.Biased β` asks for bias β where the argument of the noise is
0, and for none where it is 1, so the paper's 2^-p is β/2. -/
open scoped Classical

namespace Compression
open Pke Pke.Keys

/-! ## The encoding -/
section Encoding
open Pke.Keys.W (NoiseSystem agree)
variable {X ι : Type} [Fintype X] [DecidableEq X] [Fintype ι]
  {N : NoiseSystem X} {P : W.Shape ι} {v v' t t' : ι → Table X}

/-- Lemma 13.4, first part. The encoding of thin inputs is thin, because it never multiplies two inputs. -/
theorem encoding_is_thin (products : N.Spaces) (thin : ∀ w, v w ∈ N.word) (coins : N.TextCoins ι) :
    N.text P v coins ∈ N.thin :=
  NoiseSystem.text_mem products thin coins

/-- Lemma 13.4, second part. At every point the encoding is biased toward the output. If all guesses are right there,
the checks vanish. Otherwise the multiplier of the first wrong guess makes the value uniform. -/
theorem encoding_is_biased (products : N.Spaces) {β : ℝ} (bias : N.Biased β) (hβ : 0 ≤ β) (solution : P.Runs v t)
    (x : X → F2) :
    1 / 2 + β ^ 2 / 2 ^ (Fintype.card ι + 3) ≤ (unif (N.TextCoins ι)).pr fun coins => N.text P v coins x = t P.out x :=
  NoiseSystem.pr_text_eq products bias hβ solution x

/-! ## The encoding hides the input

The proof changes v to v' one point y at a time. By (Translation) the arguments of the noise may be taken to be
σ₁ + χ₁ and σ₂ + χ₂, where χ₁ and χ₂ are the indicators of the row and the column of y. By (Absorption) we may then
compute modulo their multiples, which form the space `N.ideal y σ₁ σ₂`. -/

/-- Modulo these multiples, the thin table σ₁σ₂ acts as the indicator of the point y. -/
theorem thin_table_acts_as_indicator (products : N.Spaces) (y : X → F2) {σ₁ σ₂ G : Table X}
    (h₁ : σ₁ ∈ N.mark) (h₂ : σ₂ ∈ N.mark) (hG : G ∈ N.guess * (N.word ⊔ N.guess)) :
    σ₁ * σ₂ * G + G y • (σ₁ * σ₂) ∈ N.ideal y σ₁ σ₂ :=
  products.acts_as_indicator h₁ h₂ hG

/-- **Changing one point** (Lemma 13.6). A hybrid uses v' where g = 1 and v elsewhere. Adding the point y to
g = g₁ + σ₁g₂ can be undone, modulo the multiples, by a permutation of the guesses and multipliers. Here `agree N.Cᶜ y`
is χ₂. -/
theorem changing_one_point (products : N.Spaces) (y : X → F2) {σ₁ σ₂ g₁ g₂ : Table X}
    (h₁ : σ₁ ∈ N.mark) (h₂ : σ₂ ∈ N.mark) (thin : ∀ w, v w ∈ N.word) (thin' : ∀ w, v' w ∈ N.word)
    (solution : P.Runs v t) (solution' : P.Runs v' t') (same_output : t P.out = t' P.out)
    (of_row : g₁ ∈ Bl N.Cᶜ) (of_column : g₂ ∈ Bl N.C)
    (off_row : ∀ x, (∀ c ∈ N.C, x c = y c) → g₁ x = 0) (off_column : ∀ x, (∀ c ∈ N.Cᶜ, x c = y c) → g₂ x = 0) :
    let T (g : Table X) (p : (ι → N.guess) × (ι → N.guess)) :=
      P.body (fun w => v w + g * (v w + v' w)) (fun w => p.1 w) (fun w => p.2 w)
    ∃ Φ : Equiv.Perm ((ι → N.guess) × (ι → N.guess)), ∀ p,
      T (g₁ + σ₁ * (g₂ + agree N.Cᶜ y)) (Φ p) + T (g₁ + σ₁ * g₂) p ∈ N.ideal y σ₁ σ₂ :=
  products.exists_equiv h₁ h₂ thin thin' solution solution' same_output of_row of_column off_row off_column

/-- **The encoding hides the input** (Theorem 13.5). If the noise system is (S, ε)-secure, then on the public set
circuits of size S − Z distinguish the encodings of two inputs with the same output with advantage at most 7Zε, where
Z = 2^|X|. -/
theorem encoding_hides_input {Seed : Type} [Bits Seed] {publicSet : Atom X Seed} {S S' : ℕ} {ε : ℝ}
    (products : N.Spaces) (secure : N.Secure publicSet S ε) (size : S' + 2 ^ Fintype.card X ≤ S)
    (thin : ∀ w, v w ∈ N.word) (thin' : ∀ w, v' w ∈ N.word)
    (solution : P.Runs v t) (solution' : P.Runs v' t') (same_output : t P.out = t' P.out) :
    publicSet.Indist S' (7 * 2 ^ Fintype.card X * ε) (law (N.text P v)) (law (N.text P v')) :=
  NoiseSystem.text_indist products secure size thin thin' solution solution' same_output

end Encoding

/-! ## Compression

The proof of Theorem 13.8. `E : SeededTables` is the encoding of cell programs, with its public set and a list of d
tables that span the thin space. `E.Correct D η` says that the public set has mean density at least 2/D, and that on
this set the encoding lies in the span of the d tables and is right with probability at least 1/2 + η. In the
compression scheme `E.texts J solve q`, a compressed encoding lists the entries of q independent encodings at those
points of J that lie in the public set. The decoder completes each of them by linear algebra and takes a majority. -/
section Decoding
open Pke.IndependentFactors
variable {Row Column Ω K K' A R : Type} [Finite Row] [Nonempty Row] [Finite Column] [Nonempty Column]
  [Finite K] [Nonempty K] {d M D : ℕ} (E : SeededTables Row Column Ω K K' A R d)

/-- Lemma 13.7. Take about 4Dd random points. Except with probability 2^-z, their entries determine those on the rest of
the public set, apart from a fraction 1/D of all points on average. -/
theorem few_entries_suffice {z : ℕ} (hD : 0 < D) (enough : 4 * D * (d + z + D) ≤ M) :
    ((unif (Fin M → Row × Column)).pr fun J => ¬E.Spans J (1 / D)) ≤ 1 / 2 ^ z :=
  E.pr_not_spans hD enough

/-- On a set of mean density at least 1/D, the majority of q encodings errs with probability at most (1 − η²)^q. -/
theorem majority_decodes [Finite K'] [Nonempty K'] [Finite R] [Nonempty R] [Zero Ω] {η : ℝ} {q : ℕ}
    {J : Fin M → Row × Column} {solve : (Fin M → V d) → V d → V M}
    (biased : E.Correct D η) (hη : 0 ≤ η) (solves : Solves solve) (spans : E.Spans J (1 / D)) :
    (E.texts J solve q).Correct D ((1 - η ^ 2) ^ q) :=
  biased.texts hη solves spans

variable [Bits Ω] [Bits K] [Bits K'] [Bits A] [Bits R] {q Z σ c : ℕ} {J : Fin M → Row × Column}
  {solve : (Fin M → V d) → V d → V M}

/-- **A compressed encoding is cheap to make.** Let the work on the seeds cost Z and one entry of an encoding σ, and let
c bound d plus the lengths of a program and of the randomness of one encoding. Then making a compressed encoding costs
only Z₁, about q(Mσ + c). This is far less than the length of a table, since M is about D times the dimension of a thin
space. The precomputation (Z₀) and the decoder (Z₂) may read whole tables. -/
theorem compression_is_cheap [Bits Row] [Faithful Row] [Bits Column] [Faithful Column] {s m Z₀ Z₁ Z₂ : ℕ}
    (costs : E.Sized Z σ c) (solver : HasCirc (fun p : _ × _ => solve p.1 p.2) s)
    (vote : HasCirc (majority (ι := Fin q)) m) (precompute : 2 * Z + M ≤ Z₀) (make : q * (M * (σ + 2) + c) + c ≤ Z₁)
    (decode : 2 * Z + Nat.card (Row × Column) * (len Row + len Column + 3 * d + 2) + s + 2 * (M * d + d + 1) + m +
      2 * (q * M) ≤ Z₂) :
    (E.texts J solve q).Sized Z₀ Z₁ Z₂ :=
  costs.texts solver vote precompute make decode

/-- **A compressed encoding hides the program.** It is a function of q encodings on the public set. So if the encodings
of two programs with the same table are indistinguishable there, then so are their compressed encodings. -/
theorem compression_hides [Finite Ω] [Zero Ω] [Finite K'] [Nonempty K'] [Finite R] [Nonempty R] {S S' : ℕ} {ε : ℝ}
    (hides : E.Secure S ε) (costs : E.Sized Z σ c) (size : S' + (2 * Z + q * (M * (σ + 1))) ≤ S) :
    (E.texts J solve q).Secure S' ((q + 1) * ε) :=
  hides.texts costs size

end Decoding

/-! ## Claim 2: the noise

The noise `block A B g₀ m`, the paper's E(m), is a polynomial in m and in independent uniform tables. The noise
specifications A and B (Definition 13.10) list the thin spaces of these tables, and g₀ is the frame g_* of the argument.
In a noise system, `B.S` is Σ, `A.P` is Π_j and `B.P` contains D_j. The noise factor l has its main cofactor in `A.L l`
and absorbs shifts from `A.C l`. The public set `seedAtom spaces` consists of the common zeros of the aggregates, which
are uniform members of `spaces`.

**Invariance under shifts** (Definition 13.12) is `Shifts spaces A B g₀`. It gives one of the two properties in Claim 2,
and the invariance of the exchanged pair gives the other. -/
section Noise
open Pke.BiasedNoise Pke.BiasedNoise.Chart
variable {X G ι : Type} [Fintype X] [Fintype G] [Fintype ι] {spaces : ι → Keys.Sub X} {A B : Chart X G} {g₀ : G}
  {s s' : ℕ} {ε : ℝ}

/-- **(Absorption)**, Proposition 13.13(a). Adding mf to the first component of the noise vector is a shift. -/
theorem absorption (invariant : Shifts spaces A B g₀ s ε)
    (size : s' + 2 ^ Fintype.card X * (2 * Fintype.card ι + 6 * Fintype.card B.Plane + 3) ≤ s)
    (m : Table X) {f : Table X} (hf : f ∈ A.P) :
    (seedAtom spaces).Indist s' (2 * ε) (law (block A B g₀ m)) (law fun coins => block A B g₀ m coins + m * f) :=
  invariant.absorption size m hf

/-- **(Translation)**, Proposition 13.13(b). Adding α to the argument of the noise is a shift for the exchanged pair. -/
theorem translation (invariant : Shifts spaces B A g₀ s ε) (pointed : A.Pointed g₀)
    (size : s' + 2 ^ Fintype.card X * (2 * Fintype.card ι + 6 * Fintype.card A.Plane + 3) ≤ s)
    {α : Table X} (hα : α ∈ B.P) (is_shift : ∀ l, A.frame l = g₀ → ∀ p ∈ A.L l, α * p ∈ A.C l) :
    (seedAtom spaces).Indist s' (2 * ε)
      (law fun p : B.S × Chart.Coins A B × Chart.Coins B A => block A B g₀ (p.1 + α) p.2)
      (law fun p : B.S × Chart.Coins A B × Chart.Coins B A => block A B g₀ p.1 p.2) :=
  invariant.translation pointed size hα is_shift

end Noise
end Compression
