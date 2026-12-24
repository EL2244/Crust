import ThreeXors.Pads.Splitting.SpaceOfRemainders
import ThreeXors.Pads.Tree.SizesOfSegments
import ThreeXors.Pads.TwoPartDecomposition.GeometricDescent
import ThreeXors.Statements.LocalGenerators
import ThreeXors.ThreeObjects.MatrixAndFunction.FunctionAndHintHypotheses
import ThreeXors.ThreeObjects.MatrixAndFunction.LocalAndComposedGenerators

/-! # Exposing maps, digests and lookup matrices

The definitions of Section 17: exposing maps for long strings (`FMask`), the sharing of a function between a referee and
players (`IsFRef`), digests (`FMerge`) and pseudorandom lookup matrices (`HasLookupMatrix`). The file also says what it
means that trees have pads (`HasPads`), and states Theorem 17.2 (`LocalityGivesMatrix`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LookupMatrices
open Filter Finset Notions Pke.Keys Pke.NormalForm Pke.BiasedNoise.Node Pke.IndependentFactors Pke.Split
  Pke.LocalGenerators Pke.WeakPrfs.Lin Pke.BiasedNoise

/-- Lemma 12.15(b): a set of at most `2 ^ l * θ` elements has at most `2 ^ (θ (l + 2))` subsets of size at most `θ`. -/
def FewSmallSubsets : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (l θ : ℕ), Fintype.card I ≤ 2 ^ l * θ →
  #(univ.filter fun E : Finset I => #E ≤ θ) ≤ 2 ^ (θ * (l + 2))

/-- The Gilbert–Varshamov bound (Lemma 12.16): some parity-check map with few outputs vanishes on no nonzero string of
weight at most `θ`. -/
def ParityChecksExist : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (l θ : ℕ), Fintype.card I ≤ 2 ^ l * θ →
  ∃ H : (I → F2) →ₗ[F2] (Fin (θ * (l + 2) + 1) → F2), ∀ x, H x = 0 → #(univ.filter fun i => x i ≠ 0) ≤ θ → x = 0

/-- `B` is (g, ρ)-exposing (Definition 17.6(b)), for monomials in `u` of degree at least `M / 2 ^ l`. Take a nonconstant
monomial in `t` times one in `u` of at least `g` times its degree. The product is a polynomial of degree `ρ` in `t` with
visible coefficients, up to terms that have lost a fraction `1 / g` of the degree in `u`. -/
def FMask {I J L : Type} [Fintype I] [Finite J] (g l M ρ : ℕ) (B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)) : Prop :=
  ∀ (T : Finset I) (S : Finset J), 0 < #T → g * #T ≤ #S → M ≤ 2 ^ l * #S →
    ∃ V : Finset I → (J → F2) → (L → F2) → F2, (∀ E, ρ < #E → V E = 0) ∧
      ∀ t w, DegLE (fun u => (∑ E, monom E t * V E u (w + B t u)) + monom T t * monom S u) (shrink g #S)

/-- The inclusion (17.5): every function of a pointer `t` and its team `u`, which has a block for each `k : K`, is
shared out among the parties. The referee knows `u` and the masked outputs of `B` and `B'`, and its functions are
multiplied by monomials in `t`. Player `k` knows everything but the block `k`, and its functions are multiplied by
monomials in that block. All these monomials have degree at most `ρ`. -/
def IsFRef {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] (ρ : ℕ)
    (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)) (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)) : Prop :=
  ∀ Φ : (I → F2) → (K × J → F2) → F2,
    ∃ (Φ₀ : Finset I → (K × J → F2) → (L → F2) → (K → L' → F2) → F2)
        (Φ₁ : K → Finset J → (I → F2) → (L → F2) → (K → L' → F2) → (K × J → F2) → F2),
      (∀ E, ρ < #E → Φ₀ E = 0) ∧ (∀ k E, ρ < #E → Φ₁ k E = 0) ∧
      ∀ t u w (w' : K → L' → F2), Φ t u =
        (∑ E, monom E t * Φ₀ E u (w + B t u) (fun k => w' k + B' (fun j => u (k, j)) (Sum.elim t w))) +
        ∑ k, ∑ E, monom E (fun j => u (k, j)) * Φ₁ k E t w w' fun p => if p.1 = k then 0 else u p

/-- A form of Lemma 17.11: with two exposing maps and enough players, every function is shared out between the referee
and the players. -/
def ExposingMapsGiveReferee : Prop :=
  ∃ c, ∀ (I J K L L' : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] [Fintype L] (g l M M' ρ : ℕ)
      (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)) (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)),
    2 ≤ g → 1 ≤ l → FMask g l M ρ B → FMask g l M' ρ B' →
    Fintype.card K * Fintype.card J ≤ M → M ≤ M' → Fintype.card I + Fintype.card L ≤ M' →
    c * g ^ 3 + c * (g * l) ^ 2 ≤ Fintype.card K → c * g ^ 3 * (M' / 2 ^ l + 1) ≤ ρ →
    IsFRef ρ B B'

/-- There is a digest `ζ` of length `m` with dimension bounds `(Rc, Rb)`, for `K` pointers and `T` blocks of `f` bits
(Definition 17.13). Every function of one pointer and the blocks is a combination of functions that the referee knows,
with the fixed coefficients `c`, and of functions that ignore one block, with the fixed coefficients `d`, which read
only that block. -/
def FMerge (K f T m Rc Rb : ℕ) : Prop :=
  ∃ (ζ : (Fin K → V f) → (Fin T → V f) → V m) (c : Fin Rc → (Fin K → V f) → (Fin T → V f) → F2)
      (d : Fin T → Fin Rb → V f → F2),
    ∀ (a : Fin K) (Φ : V f → (Fin T → V f) → F2),
      ∃ (Φ₀ : Fin Rc → V m → (Fin T → V f) → F2) (Φ₁ : Fin T → Fin Rb → (Fin K → V f) → (Fin T → V f) → F2),
        (∀ i r p y y', (∀ j, j ≠ i → y j = y' j) → Φ₁ i r p y = Φ₁ i r p y') ∧
        ∀ p y, Φ (p a) y = (∑ r, c r p y * Φ₀ r (ζ p y) y) + ∑ i, ∑ r, d i r (y i) * Φ₁ i r p y

/-- There is a pseudorandom lookup matrix at the level `L` (Definition 17.1), with rows of `2 n` bits and addresses of
`n` bits. An entry is a sum of at most `2 ^ e` values of `Φ`, each at a function index `lab` of `La` bits and `K`
lookups. The pointers `ptr` have `b` bits. They and the function indices do not depend on the row, and the lookup tables
`S` do not depend on the address. -/
def HasLookupMatrix (n K b La e L : ℕ) : Prop :=
  ∃ (lam ν : ℕ) (ptr : V lam → Fin ν → V n → Fin K → V b) (lab : V lam → Fin ν → V n → V La)
      (Φ : V La → V K → F2) (S : V lam → Fin ν → V n × V n → V b → F2),
    ν ≤ 2 ^ e ∧ Pseudorandom (2 ^ L) (lv L)
      fun (key : V lam) (q : (V n × V n) × V n) => ∑ i, Φ (lab key i q.2) fun a => S key i q.1 (ptr key i q.2 a)

/-- The conclusion of Theorem 18.27. Every tree that fits `n` coordinates and leaves out six segments of each tier has
pads of width `4 ℓ` at the level `L`, where `ℓ = k u`. This holds for all labels and columns, and wherever the tree is
truncated. -/
def HasPads (n g u L : ℕ) : Prop :=
  ∀ (τ : Shape) (floor : Fin n → τ.Floor) (ka k m : ℕ), τ.Fits floor ka k m 0 g u → τ.h = 6 → 0 < k →
    ∃ lam, ∀ {C : Codes} (label : Fin n → C.Label) (col : Fin n → τ.Node → ∀ φ, Fin (τ.cols φ)),
      ∀ d ≤ (Shape.system floor label col).last, ∃ size,
        ((Shape.system floor label col).padTree (Keys.Node.Index g τ.h) d lam).Holds (4 * (k * u)) size (2 ^ L) (lv L)

/-- A form of Theorem 17.2. Composing `k`-local generators, from seeds of `2 ^ z` bits through `e` doublings of the
exponent, gives a lookup matrix with at most `2 ^ (x e)` lookups and a shallow weak pseudorandom function. -/
def LocalityGivesMatrix : Prop :=
  ∀ k d, 0 < d → ∃ x, 0 < x ∧ ∀ e c, ∃ F z₀, ∀ z ≥ z₀, ∀ n L,
    z ≤ n → 4 * n + 3 ≤ 2 ^ e * z → 16 * (L + F * n) ≤ 2 ^ z →
    (∀ u, z ≤ u → u ≤ 4 * n + 3 →
      ∃ p, HasLocalGenerator k u (u + u / d) p (2 ^ (F * (L + n))) (2 ^ (c * u)) (1 / (x * (e + 1) : ℕ))) →
    (∃ K ≤ 2 ^ (x * e), HasLookupMatrix n K z z z L) ∧ ∃ D ≤ x * (e + 1), HasWeakPrf n (x * (e + 1) * z) D L

end Pke.LookupMatrices
