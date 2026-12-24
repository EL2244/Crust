import ThreeXors.Paper.General.Hypothesis

/-! # Ways to make pads

Pads exist whenever something with a hidden product structure looks uniform. The results of this file go from the
most general such structure to the one that a local generator has. Here L is a number of bits of security. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Function Complexity Cryptography
variable {n T : ℕ}

/-- Some pseudorandom map from a finite set of keys takes all its values in A. Nothing is asked of its cost. -/
def PseudorandomWithin {X : Type} [Bits X] [Finite X] [Nonempty X] (A : Set X) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ (Key : Type) (_ : Finite Key) (_ : Nonempty Key) (G : Key → X), (∀ k, G k ∈ A) ∧ Pseudorandom (law G) S ε

/-- The tree fits, and is wide enough for sums of 2^Λ products of T factors, beside a part whose exponent grows with the
slope τ. The paper has 34 in place of 256. -/
def PadTree.HasRoom (t : PadTree) (T τ Λ : ℕ) : Prop :=
  t.Fits ∧ 0 < T ∧ 2 ^ (256 * (Nat.log 2 T + 2) ^ 3) * (τ + 1) ≤ t.ω ∧ Λ + 256 * (T + 1) ^ 3 ≤ t.u

/-! ## Two-part forms -/

/-- **Definition 18.16.** A rule on (R, G) gives each point T disjoint subsets of G, which depend only on its
coordinates in R. -/
structure Rule (R G : Set (Fin n)) (T : ℕ) where
  sets : Str n → Fin T → Set (Fin n)
  dependsOn : DependsOn sets R
  subset : ∀ x i, sets x i ⊆ G
  disjoint : ∀ x, Pairwise (Disjoint on sets x)

/-- The table f is a sum of 2^Λ products, in each of which factor number i is blind to the rule's set number i. -/
def Rule.IsForm {R G : Set (Fin n)} (D : Rule R G T) (Λ : ℕ) (f : Table n) : Prop :=
  ∃ φ : Fin (2 ^ Λ) → Fin T → Table n,
    (∀ ι i x x', Set.EqOn x x' (D.sets x i)ᶜ → φ ι i x = φ ι i x') ∧ f = ∑ ι, ∏ i, φ ι i

/-- **Proposition 18.25.** Suppose that for any two rules D and Z on four disjoint sets, some pseudorandom array
consists of two-part forms (Definition 18.24): sums of a very short form for D and a longer one, with two factors, for
Z. Then the tree has pads. -/
def FormsGivePads : Prop := ∀ (t : PadTree) T τ Λ S ε, t.HasRoom T τ Λ →
  (∀ R G R' G' : Set (Fin t.n), [R, G, R', G'].Pairwise Disjoint → ∀ (D : Rule R G T) (Z : Rule R' G' 2),
    PseudorandomWithin {F : Str (4 * t.ℓ) → Str (4 * t.ℓ) → Table t.n |
      ∀ α β, ∃ f g, D.IsForm Λ f ∧ Z.IsForm (τ * (G.ncard + t.u)) g ∧ F α β = f + g} S ε) →
  t.HasPads S (2 ^ t.u * ε)

/-! ## Matrices with a two-part identity -/

/-- Every member of the family F, a function of an argument x and of T blocks y, is the sum of two parts. The first has
2^A terms e · W, where e is the same for the whole family and W ignores x. The second has 2^B products of T factors h,
where factor number i ignores block number i. -/
def HasTwoParts {I X Y : Type} (A B : ℕ) (F : I → X → (Fin T → Y) → F2) : Prop :=
  ∃ e : Fin (2 ^ A) → X → (Fin T → Y) → F2, ∀ o,
    ∃ (W : Fin (2 ^ A) → (Fin T → Y) → F2) (h : Fin (2 ^ B) → Fin T → X → (Fin T → Y) → F2),
      (∀ ι i x, DependsOn (h ι i x) {i}ᶜ) ∧ ∀ x y, F o x y = ∑ c, e c x y * W c y + ∑ ι, ∏ i, h ι i x y

/-- A placement of T blocks of f bits gives some of the n coordinates a block and a position in it. No position is used
twice, even in different blocks. -/
structure Placement (n T f : ℕ) where
  coordinates : Finset (Fin n)
  block : coordinates → Fin T
  position : coordinates ↪ Fin f

/-- The string o⟨y⟩ takes these coordinates from the blocks y, and the others from o. -/
def Placement.put {f : ℕ} (p : Placement n T f) (o : Str n) (y : Fin T → Str f) : Str n :=
  updateFinset o p.coordinates fun ξ => y (p.block ξ) (p.position ξ)

/-- A matrix with 2^(2n) rows and 2^n columns. -/
abbrev TallMatrix (n : ℕ) : Type := Str n × Str n → Str n → F2

/-- **Proposition 18.26.** Suppose that for each block length f, some pseudorandom matrix has two parts as a function of
its column and of any T blocks that are placed in the second half of its row. Then the tree has pads. -/
def IdentityGivesPads : Prop := ∀ (t : PadTree) T τ Λ S ε, t.HasRoom T (τ + 1) Λ → ∀ b ≤ t.u,
  (∀ f ∈ Set.Icc b (2 * t.n), PseudorandomWithin {θ : TallMatrix t.n |
    ∀ (p : Placement t.n T f) a, HasTwoParts (τ * f + t.u) Λ fun o x y => θ (a, p.put o y) x} S ε) →
  t.HasPads S (2 ^ t.u * ε)

/-! ## Lookup matrices -/

/-- **Definition 17.1.** There is a pseudorandom lookup matrix with L bits of security. Its entries are sums of at most
2^b' terms. Each term applies Φ to b bits that depend on the column and to K lookups. The table of a lookup depends on
the row, and its pointer of b bits on the column. -/
def LookupMatrixExists (n K b b' L : ℕ) : Prop := ∃ ν ≤ 2 ^ b', ∃ Φ : Str b → Str K → F2,
  PseudorandomWithin {θ : TallMatrix n |
    ∃ (index : Fin ν → Str n → Str b) (pointer : Fin ν → Str n → Fin K → Str b)
      (table : Fin ν → Str n × Str n → Table b), ∀ r x, θ r x = ∑ i, Φ (index i x) (table i r ∘ pointer i x)}
    (2 ^ L) (1 / 2 ^ L)

/-- **Definition 17.3.** The pair (K, f) has a two-part decomposition with the parameters (T, A, B). The family consists
of all functions Φ of K lookups in a table S, which depends on T blocks y. The pointers p and the blocks have f bits. -/
def HasDecomposition (K f T A B : ℕ) : Prop :=
  HasTwoParts A B fun ((Φ, S) : (Str K → F2) × ((Fin T → Str f) → Table f)) (p : Fin K → Str f) y => Φ (S y ∘ p)

/-- **Theorem 18.27.** A pseudorandom lookup matrix gives pads, if its lookups have two-part decompositions. -/
def DecompositionGivesPads : Prop := ∀ (t : PadTree) T τ B K b b' L L',
  t.HasRoom T (τ + 1) (B + b') → b + b' ≤ t.u → L + t.u ≤ L' → LookupMatrixExists t.n K b b' L' →
    (∀ f ∈ Set.Icc b (2 * t.n), HasDecomposition K f T (τ * f) B) → t.HasPads (2 ^ L) (1 / 2 ^ L)

/-- **Theorem 17.4.** Such decompositions exist without any assumption. The exponent of the second part is only a small
fraction of f, and T and τ are below every fixed power of the number of lookups. The paper has 1/5 in place of 3/10; the
next lemma needs only a number below 1/3. -/
def DecompositionsExist : Prop := ∀ i c : ℕ, ∀ᶠ s : ℕ in atTop, ∃ T τ B : ℕ,
  0 < T ∧ T ≤ (2 : ℝ) ^ (s : ℝ) ^ (3 / 10 : ℝ) ∧ τ ≤ 2 ^ s ∧
    ∀ᶠ f in atTop, ∀ K ≤ 2 ^ (i * s), HasDecomposition K f T (τ * f) (B + f / 2 ^ (c * s))

/-- **Lemma 29.13, a lookup matrix gives pads,** even if its number of lookups is a fixed power x of 8U, once j and then
z are large. The depth W = x (log 8U + 1), which a local generator will need, is small enough to make a setting. The
paper takes only multiples j of 4. -/
def MatrixGivesPads : Prop := ∀ κ > 0, ∀ c₀, ∀ x > 0, ∀ᶠ j in atTop,
  ∃ s : Setting κ c₀, s.j = j ∧ s.W = x * (exponent κ * j + 4) ∧ ∀ᶠ z in atTop, ∀ K ≤ (8 * s.U) ^ x, ∀ L,
    LookupMatrixExists (s.U * z) K z z (L + (s.tree z).u) → (s.tree z).HasPads (2 ^ L) (1 / 2 ^ L)

/-! ## Local generators -/

/-- The paper's (Local PRG), which is `LocalGeneratorsExist` at one length. A k-local generator with 2^v seed bits and
the stretch 1 + 1/d, whose index map has size 2^(c v), is pseudorandom for the size S and the advantage ε. -/
def LocalGeneratorAt (k d c v S : ℕ) (ε : ℝ) : Prop := ∃ (p : ℕ) (F : Str p → LocalMap k (2 ^ v) (outputs d (2 ^ v))),
  HasCirc F ((2 ^ v) ^ c) ∧ circuits.Pseudorandom (fun w => (F w).run) S ε

/-- **Theorem 17.2.** Local generators with seeds from 2^z to 2^(4n + 3) bits give a lookup matrix and a shallow
function. The number of lookups is polynomial in 2^e, which bounds the ratio of these two exponents. The function has
the width 2^(3z), and so also the larger width that a setting allows. -/
def GeneratorsGiveMatrix : Prop := ∀ k, ∀ d > 0, ∃ x > (0 : ℕ), ∀ e c : ℕ, ∃ F, ∀ᶠ z in atTop, ∀ n ≥ z, ∀ L,
  4 * n + 3 ≤ 2 ^ e * z → 16 * (L + F * n) ≤ 2 ^ z →
  (∀ v ∈ Set.Icc z (4 * n + 3), LocalGeneratorAt k d c v (2 ^ (F * (L + n))) (1 / (x * (e + 1)))) →
    (∃ K ≤ 2 ^ (x * e), LookupMatrixExists n K z z L) ∧
    ShallowWeakPRFExists n (3 * z) (x * (e + 1)) (2 ^ L) (1 / 2 ^ L) ∧
    ShallowWeakPRFExists n (x * (e + 1) * z) (x * (e + 1)) (2 ^ L) (1 / 2 ^ L)

/-- **Proposition 29.14.** So in the settings of Lemma 29.13, for an x that depends only on the locality and the
stretch, local generators give the first two parts of the hypothesis. -/
def GeneratorsGivePads : Prop := ∀ k, ∀ d > 0, ∃ x, ∀ κ > 0, ∀ c₀, ∀ᶠ j in atTop,
  ∃ s : Setting κ c₀, s.j = j ∧ s.W = x * (exponent κ * j + 4) ∧ ∀ c, ∃ F > 0, ∀ᶠ z in atTop, ∀ L,
    let n := s.U * z
    F * (L + n) ≤ 2 ^ z → (∀ v ∈ Set.Icc z (5 * n), LocalGeneratorAt k d c v (2 ^ (F * (L + n))) (1 / s.W)) →
      (s.tree z).HasPads (2 ^ L) (1 / 2 ^ L) ∧ ShallowWeakPRFExists n (s.W * z) s.W (2 ^ L) (1 / 2 ^ L)

end ThreeXors.Paper
