import RankBarrier.Definitions

/-!
# What is proved

The results of "A Barrier for Rank Methods against Arithmetic Circuits". Nothing is assumed. A constant `C` stands in front
of every other quantifier, the field included, so it is absolute. The field is infinite unless a comment says otherwise.
-/

namespace RankBarrier.Statements

open MvPolynomial

/-- The paper's standing assumptions on the number `n` of variables, the degree `d` of the polynomials, the degree `a` of
the matrix and the gap `δ`. -/
structure Standing (n d a : ℕ) (δ : ℝ) : Prop where
  n_pos : 1 ≤ n
  two_le_d : 2 ≤ d
  a_pos : 1 ≤ a
  δ_pos : 0 < δ
  δ_lt_one : δ < 1

/-! ## The front page -/

/-- **Over an infinite field, under any linear matrix, some polynomial with a small circuit reaches 99% of the rank of any
target.** The target need not be homogeneous. -/
def NinetyNinePercent : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [Infinite F] (n d rows cols : ℕ), 1 ≤ n → 2 ≤ d →
    ∀ (Ψ : MvPolynomial (Fin n) F →ₗ[F] Matrix (Fin rows) (Fin cols) F) (target : MvPolynomial (Fin n) F),
      totalDegree target ≤ d →
      ∃ f, totalDegree f ≤ d ∧ HasCircuit (C * n ^ 3 * d ^ 5) f ∧ 99 * (Ψ target).rank ≤ 100 * (Ψ f).rank

/-- The same for any gap `δ` and any degree `a` of the matrix. -/
def AllPolynomials : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    Barrier a δ {f : MvPolynomial (Fin n) F | totalDegree f ≤ d} (HasCircuit (C * kappa F a δ * n ^ 3 * d ^ 5))

/-- **The easy polynomial can be taken to be a small determinant as well,** with entries of degree at most one. -/
def AllPolynomialsDeterminant : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    let w := 192 * kappa F a δ * n * d ^ 6
    Barrier a δ {f : MvPolynomial (Fin n) F | totalDegree f ≤ d} fun f => HasCircuit (12 * n * d * w ^ 2) f ∧
      ∀ k : ℕ, d * w ≤ k → ∃ L : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F), (∀ i j, totalDegree (L i j) ≤ 1) ∧ L.det = f

/-- **Modulo 2, a small circuit reaches 49% of the rank of any target.** -/
def FortyNinePercentModuloTwo : Prop :=
  ∃ C : ℕ, ∀ n d rows cols : ℕ, 1 ≤ n → 2 ≤ d →
    ∀ (Ψ : MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin rows) (Fin cols) (ZMod 2))
      (target : MvPolynomial (Fin n) (ZMod 2)), totalDegree target ≤ d →
      ∃ f, totalDegree f ≤ d ∧ HasCircuit (C * n ^ 3 * d ^ 6) f ∧ 49 * (Ψ target).rank ≤ 100 * (Ψ f).rank

/-- **More than 50% is impossible.** Under some linear matrix, every polynomial with a circuit of size `s` has at most half of
the rank of some target, as long as `(n + s)²` is small against the number of monomials of degree `d`. -/
def HalfModuloTwo : Prop :=
  ∀ n d s : ℕ, 2 * (n + s + 2) ^ 2 < (n + d - 1).choose d →
    ∃ (rows cols : ℕ) (Ψ : MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin rows) (Fin cols) (ZMod 2)),
      ∃ target ∈ forms n d (ZMod 2), 0 < (Ψ target).rank ∧ ∀ f, HasCircuit s f → 2 * (Ψ f).rank ≤ (Ψ target).rank

/-- **Nisan's matrix has no commutative analogue.** If a linear matrix represents every product `g h` as a column made from
`g` times a row made from `h`, then every form has rank at most one. -/
def ColumnTimesRow : Prop :=
  ∀ (F : Type) [Field F] (n l rows cols : ℕ) (Ψ : MvPolynomial (Fin n) F →ₗ[F] Matrix (Fin rows) (Fin cols) F)
    (column : MvPolynomial (Fin n) F → Fin rows → F) (row : MvPolynomial (Fin n) F → Fin cols → F),
    (∀ g ∈ forms n l F, ∀ h ∈ forms n l F, Ψ (g * h) = Matrix.vecMulVec (column g) (row h)) →
    ∀ f ∈ forms n (l + l) F, (Ψ f).rank ≤ 1

/-- **Under any linear matrix, a single product of two forms of half the degree comes within a factor `2n + 6` of the rank
of any target** (Proposition 6.2 with `m = 0`). -/
def OneProduct : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d rows cols : ℕ), 2 ≤ d →
    ∀ (Ψ : MvPolynomial (Fin n) F →ₗ[F] Matrix (Fin rows) (Fin cols) F), ∀ target ∈ forms n d F,
      ∃ g ∈ forms n (d / 2) F, ∃ h ∈ forms n (d - d / 2) F, (Ψ target).rank ≤ (2 * n + 6) * (Ψ (g * h)).rank

/-- The same for a target that need not be homogeneous, with the factor `2n + 8`. -/
def OneProductAnyTarget : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d rows cols : ℕ), 2 ≤ d →
    ∀ (Ψ : MvPolynomial (Fin n) F →ₗ[F] Matrix (Fin rows) (Fin cols) F) (target : MvPolynomial (Fin n) F),
      totalDegree target ≤ d →
      ∃ g h, totalDegree g ≤ d / 2 ∧ totalDegree h ≤ d - d / 2 ∧ (Ψ target).rank ≤ (2 * n + 8) * (Ψ (g * h)).rank

/-! ## The introduction -/

/-- **Theorem 1.1.** The barrier for branching programs of width `96 κ n d⁶`. -/
def Programs : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    Barrier a δ (forms n d F) (HasProgram d (96 * kappa F a δ * n * d ^ 6))

/-- **The easy form of Theorem 1.1 has a small circuit, and is also a small determinant** with entries of degree at most
one. This is true of every branching program, over any field. -/
def CircuitAndDeterminant : Prop :=
  ∀ (F : Type) [Field F] (n d : ℕ) (w : ℝ) (f : MvPolynomial (Fin n) F), 1 ≤ n → 1 ≤ d → HasProgram d w f →
    HasCircuit (6 * n * d * w ^ 2) f ∧
    ∀ k : ℕ, d * w ≤ k → ∃ L : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) F), (∀ i j, totalDegree (L i j) ≤ 1) ∧ L.det = f

/-- **Adding the ranks of simple pieces is a method with gap 1/2,** over any field. If the target has `s` times the rank
that a piece can have, then sums of fewer than `s/2` pieces have less than half its rank, and so are excluded. -/
def AddingRanks : Prop :=
  ∀ (F : Type) [Field F] (n d rows cols r : ℕ) (s k : ℝ) (Ψ : MvPolynomial (Fin n) F →ₗ[F] Matrix (Fin rows) (Fin cols) F)
    (pieces : Set (MvPolynomial (Fin n) F)), 0 < r → (∀ g ∈ pieces, (Ψ g).rank ≤ r) →
    ∀ target ∈ forms n d F, s * r ≤ (Ψ target).rank → 0 ≤ k → k < s / 2 →
      (∀ f ∈ sums k pieces, 2 * (Ψ f).rank < (Ψ target).rank) ∧ Excludes 1 (1 / 2) (forms n d F) (· ∈ sums k pieces)

/-- **Corollary 1.2.** A determinant of order `k ≥ 96 κ m⁹` has nearly the rank of the padded permanent of order `m`. The
variables `x i j` and `ℓ` are any variables of `σ`; in the paper they are distinct. -/
def Permanent : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (m k a : ℕ) (δ : ℝ), 2 ≤ m → 1 ≤ a → 0 < δ → δ < 1 →
    96 * kappa F a δ * m ^ 9 ≤ k →
    ∀ (σ : Type) (x : Matrix (Fin m) (Fin m) σ) (ℓ : σ) (N : PolyMatrix F (σ →₀ ℕ) a),
      ∃ L : Matrix (Fin k) (Fin k) (MvPolynomial σ F), IsLinear L ∧
        (1 - δ) * N.rank (X ℓ ^ (k - m) * (x.map X).permanent : MvPolynomial σ F).coeff ≤ N.rank L.det.coeff

/-- **Over an infinite field, a rank method proves no superpolynomial lower bound if `d` and `a/δ` are bounded by a fixed
polynomial in `n`:** none for branching programs, for circuits, or for non-commutative, set-multilinear or multilinear
circuits. -/
def NoSuperpolynomialBound : Prop :=
  ∀ c : ℕ, ∃ c' : ℕ, ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ s : ℝ), Standing n d a δ →
    d ≤ n ^ c → a / δ ≤ n ^ c → n ^ c' ≤ s →
    ¬ Excludes a δ (forms n d F) (HasProgram d s) ∧
    ¬ Excludes a δ (forms n d F) (HasCircuit s) ∧
    ¬ Excludes a δ (ncForms n d F) (HasNCCircuit s) ∧
    ¬ Excludes a δ (setMultilinearForms n d F) (HasSetMultilinearCircuit s) ∧
    ¬ Excludes a δ (multilinearPolynomials n F) (HasMultilinearCircuit s)

/-- **Nor does it prove that the permanent needs superpolynomial determinants,** if `a/δ` is bounded by a fixed polynomial
in `m`. -/
def NoSuperpolynomialDeterminant : Prop :=
  ∀ c : ℕ, ∃ c' : ℕ, ∀ (F : Type) [Field F] [Infinite F] (m k a : ℕ) (δ : ℝ), 2 ≤ m → 1 ≤ a → 0 < δ → δ < 1 →
    a / δ ≤ m ^ c → m ^ c' ≤ k →
    ∀ (σ : Type) (x : Matrix (Fin m) (Fin m) σ) (ℓ : σ) (N : PolyMatrix F (σ →₀ ℕ) a),
      ∃ L : Matrix (Fin k) (Fin k) (MvPolynomial σ F), IsLinear L ∧
        (1 - δ) * N.rank (X ℓ ^ (k - m) * (x.map X).permanent : MvPolynomial σ F).coeff ≤ N.rank L.det.coeff

/-- **Nor does it prove the bound `n^ω(d/b)` at depth four,** which would lift to general circuits. -/
def NoBoundThatLifts : Prop :=
  ∀ c : ℕ, ∃ c' : ℕ, ∀ d b : ℕ, 1 ≤ b → b ≤ d → ∃ k : ℕ, k * b < 2 * d ∧
    ∀ (F : Type) [Field F] [Infinite F] (n a : ℕ) (δ : ℝ), Standing n d a δ → a / δ ≤ n ^ c →
      ¬ Excludes a δ (forms n d F) (HasDepthFour k b (n ^ (c' * (d / b))))

/-! ## The two halves of the proof -/

/-- **Theorem 4.1.** Under every linear matrix, branching programs of width `32 n d⁶` attain a third of the maximal rank. -/
def OneThird : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d : ℕ), 1 ≤ n → 2 ≤ d →
    RankRatioLE F {f | HasProgram d (32 * n * d ^ 6) f} (forms n d F) 3

/-- **Theorem 5.1 (amplification).** If a cone has rank ratio at most `v`, then under every matrix of degree at most `a`, a
sum of `κ v` of its elements misses at most the fraction `δ` of the maximal rank. -/
def Amplification : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (h a : ℕ) (δ v : ℝ), 1 ≤ a → 0 < δ → δ < 1 → 1 ≤ v →
    ∀ cone : Set (Fin h → F), (∀ c : F, ∀ x ∈ cone, c • x ∈ cone) → RankRatioLE F cone .univ v →
      ∀ N : PolyMatrix F (Fin h) a, ∃ f ∈ sums (kappa F a δ * v) cone, ∀ g : Fin h → F, (1 - δ) * N.rank g ≤ N.rank f

/-! ## Other models -/

/-- **Theorem 6.1(a).** Homogeneous circuits of size `O(κ n³ d⁵)`. -/
def Circuits : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    Barrier a δ (forms n d F) (HasHomogeneousCircuit (C * kappa F a δ * n ^ 3 * d ^ 5))

/-- **Theorem 6.1(b).** Homogeneous formulas with `3 κ n (20n + 60)^⌈log d⌉` leaves. -/
def Formulas : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    Barrier a δ (forms n d F) (HasFormula d (3 * kappa F a δ * n * (20 * n + 60) ^ Nat.clog 2 d))

/-- **Theorem 6.1(c).** Sums of `κ (2n + 6)^(k - 1)` products of `k < 2d/b` forms of degree at most `b`. -/
def DepthFour : Prop :=
  ∀ d b : ℕ, 1 ≤ b → b ≤ d → ∃ k : ℕ, k * b < 2 * d ∧
    ∀ (F : Type) [Field F] [Infinite F] (n a : ℕ) (δ : ℝ), Standing n d a δ →
      Barrier a δ (forms n d F) (HasDepthFour k b (kappa F a δ * (2 * n + 6) ^ (k - 1)))

/-- **Theorem 7.1.** Non-commutative, set-multilinear and syntactically multilinear circuits of size `κ (nd)^O(1)`. -/
def RestrictedCircuits : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    let κ := kappa F a δ
    Barrier a δ (ncForms n d F) (HasNCCircuit (κ * (n * d) ^ C)) ∧
    Barrier a δ (setMultilinearForms n d F) (HasSetMultilinearCircuit (κ * (n * d) ^ C)) ∧
    Barrier a δ (multilinearPolynomials d F) (HasMultilinearCircuit (κ * (2 * d) ^ C))

/-! ## What gets past the barrier -/

/-- **Proposition 8.1.** A set with few parameters is separated from the whole space (a) by a `1 × 1` matrix of degree `D`,
and (b) by a linear matrix with gap `1/D`. -/
def HighDegreeOrTinyGap : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (k h e D : ℕ) (Φ : (Fin k → F) → Fin h → F), (∀ i, HasDegreeLE (Φ · i) e) →
    D < h → (D : F) ≠ 0 → (e * D + 1) ^ k < 2 ^ D →
    (∃ Γ ∈ forms h D F, Γ ≠ 0 ∧ ∀ ξ, eval (Φ ξ) Γ = 0) ∧
    ∃ (r : ℕ) (Z : (Fin h → F) →ₗ[F] Matrix (Fin r) (Fin r) F),
      0 < r ∧ (∃ g, (Z g).rank = r) ∧ ∀ ξ, (Z (Φ ξ)).rank ≤ (1 - 1 / D : ℝ) * r

/-- The consequence drawn after Proposition 8.1: **the barrier for width `w` is false** once `a` or `1/δ` exceeds a bound
`D` of order `n d w² log (n d w)`, provided that `D` is less than the dimension of `S_d`. -/
def WidthMustGrow : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d w a : ℕ) (δ : ℝ), Standing n d a δ → 1 ≤ w →
    let D := 16 * n * d * w ^ 2 * Nat.log 2 (n * d * w)
    D < (n + d - 1).choose d → D < a ∨ D < 1 / δ → Excludes a δ (forms n d F) (HasProgram d w)

/-- The same for circuits: **the barrier for size `s` is false** once `a` or `1/δ` exceeds a bound `D` of order `(n + s)³`,
provided that `D` is less than the dimension of `S_d`. -/
def SizeMustGrow : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d s a : ℕ) (δ : ℝ), Standing n d a δ →
    let D := 16 * (n + s + 2) ^ 3
    D < (n + d - 1).choose d → D < a ∨ D < 1 / δ → Excludes a δ (forms n d F) (HasCircuit s)

/-- Theorems 1.1, 6.1 and 7.1 all hold with another notion of barrier, `B d`, which may depend on the degree `d`. -/
def InEveryModel (B : ∀ {F ι : Type} [Field F] (_d _a : ℕ) (_δ : ℝ),
    Set (AddMonoidAlgebra F ι) → (AddMonoidAlgebra F ι → Prop) → Prop) : Prop :=
  ∃ (C : ℕ) (k : ℕ → ℕ → ℕ), ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ →
    let κ := kappa F a δ
    B d a δ (forms n d F) (HasProgram d (96 * κ * n * d ^ 6)) ∧
    B d a δ (forms n d F) (HasHomogeneousCircuit (C * κ * n ^ 3 * d ^ 5)) ∧
    B d a δ (forms n d F) (HasFormula d (3 * κ * n * (20 * n + 60) ^ Nat.clog 2 d)) ∧
    (∀ b, 1 ≤ b → b ≤ d → k d b * b < 2 * d ∧
      B d a δ (forms n d F) (HasDepthFour (k d b) b (κ * (2 * n + 6) ^ (k d b - 1)))) ∧
    B d a δ (ncForms n d F) (HasNCCircuit (κ * (n * d) ^ C)) ∧
    B d a δ (setMultilinearForms n d F) (HasSetMultilinearCircuit (κ * (n * d) ^ C)) ∧
    B d a δ (multilinearPolynomials d F) (HasMultilinearCircuit (κ * (2 * d) ^ C))

/-- **Corollary 8.2.** A list of matrices fails on one and the same easy polynomial, with no increase in its size. -/
def Lists : Prop := InEveryModel fun _ => ListBarrier

/-- **Theorem 1.1 for the forms that vanish at a given point** (Section 8.3), which is where the Hessian method looks. The
width increases by one. -/
def VanishingAtPoint : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d a : ℕ) (δ : ℝ), Standing n d a δ → ∀ u : Fin n → F, u ≠ 0 →
    Barrier a δ {f ∈ forms n d F | eval u f = 0} (HasProgram d (96 * kappa F a δ * n * d ^ 6 + 1))

/-- **Corollary 8.4 for branching programs. A random program of the width of Theorem 1.1 has nearly the maximal rank,**
under every matrix. -/
def RandomProgram : Prop :=
  ∀ (F : Type) [Field F] [Infinite F] (n d a w : ℕ) [NeZero w] (δ : ℝ), Standing n d a δ →
    ⌊96 * kappa F a δ * n * d ^ 6⌋₊ ≤ w →
    ∀ (N : PolyMatrix F (Fin n →₀ ℕ) a) (A : Finset F), A.Nonempty → ∀ target ∈ forms n d F,
      (1 - δ) * (1 - a * d / A.card) * N.rank target.coeff ≤ N.expectedRank (programOutput (d := d) (w := w)) A

/-- **Corollary 8.4 in every model.** The easy polynomial can be drawn at random, without looking at the matrix. Unlike
`RandomProgram`, this does not say how many parameters there are or how they enter the circuit. -/
def RandomParameters : Prop := InEveryModel fun d => RandomBarrier (d + 1)

/-- **Theorem 8.5.** Over a field with `q > a` elements, Theorems 1.1, 6.1(a) and 7.1 hold for the fraction
`(1 - δ)² (1 - a/q)` of the rank, at the price of a factor `O(log (ad/δ))` in the width and of its square in the sizes. -/
def FiniteFields : Prop :=
  ∃ C : ℕ, ∀ (F : Type) [Field F] [Fintype F] (n d a : ℕ) (δ : ℝ), Standing n d a δ → a < Fintype.card F →
    let κ := kappa F a δ
    let L := C * Real.logb 2 (a * d / δ)
    FiniteBarrier F a δ (forms n d) (HasProgram d (L * κ * n * d ^ 6)) ∧
    FiniteBarrier F a δ (forms n d) (HasHomogeneousCircuit (L ^ 2 * κ * n ^ 3 * d ^ 5)) ∧
    FiniteBarrier F a δ (ncForms n d) (HasNCCircuit (L ^ 2 * κ * (n * d) ^ C)) ∧
    FiniteBarrier F a δ (setMultilinearForms n d) (HasSetMultilinearCircuit (L ^ 2 * κ * (n * d) ^ C)) ∧
    FiniteBarrier F a δ (multilinearPolynomials d) (HasMultilinearCircuit (L ^ 2 * κ * (2 * d) ^ C))

/-- **The factor `1 - a/q` is best possible,** as long as some target has no easy nonzero multiple. For any nonzero target
over a field with `q > a` elements, some matrix has full rank at the target, and only the fraction `1 - a/q` of it at every
point that is not a multiple of the target. It vanishes at zero, so it is linear if `a = 1`. -/
def FiniteFieldsSharp : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (h a : ℕ) (target : Fin h → F), 1 ≤ a → a < Fintype.card F → target ≠ 0 →
    ∃ N : PolyMatrix F (Fin h) a, 0 < N.rows ∧ N.rank target = N.rows ∧ N.rank (0 : Fin h → F) = 0 ∧
      ∀ f : Fin h → F, (∀ c : F, f ≠ c • target) → N.rank f ≤ (1 - a / Fintype.card F : ℝ) * N.rows

/-- **For circuits such a target exists,** by counting. Over a field with `q > a` elements, a matrix of degree `a` with any gap
below `a/q` excludes circuits of size `s`, as long as `(n + s)²` is small against the dimension of `S_d`. -/
def FiniteFieldsSharpForCircuits : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n d s a : ℕ) (δ : ℝ), 1 ≤ a → a < Fintype.card F → δ < a / Fintype.card F →
    2 * (n + s + 2) ^ 2 < (n + d - 1).choose d → Excludes a δ (forms n d F) (HasCircuit s)

end RankBarrier.Statements
