import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.Pads.Splitting.SumsOfBlindProducts
import ThreeXors.Pads.TwoPartDecomposition.BilinearMasks
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.Pads.TwoPartDecomposition.ServedMaps
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # The steps from lookups to pads

This file defines the two-part decomposition (`TwoPartDecomposition`) and states the steps of Sections 17 and 18, which
other files prove and `Pads.lean` puts together.

Exposing maps are built for short strings (`ShortExposingMaps`) and then for long ones (`LongExposingMaps`). They share
a function out between a referee and players (`RefereeMapsExist`), and one digest does this for many pointers
(`OneLookup`). Halving the degree extends it to any function of many lookups (`ManyLookups`).

Read as a table, such a function is a two-part form (`LookupsHaveTwoPartForm`). Its products are given fewer factors
(`FewerFactors`) and are moved to any cuts (`SplitsAtAnyCut`), which gives pads (`DecompositionGivesPads`,
`LookupsGivePads`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Halving
open Filter Finset Notions Pke.Keys Pke.NormalForm Pke.BiasedNoise.Node Pke.IndependentFactors Pke.Split
  Pke.LocalGenerators Pke.WeakPrfs.Lin Pke.BiasedNoise Pke.LookupMatrices

/-- An abstract form of Step 2 in the proof of Lemma 17.7. The factors `A P` and `Γ P` are indexed by the subsets of a
set `O` of `32 o` variables. Suppose that `A P * Γ P'` is good whenever `P` has `o` elements outside `P'`, and that
`e * Γ P` is always good. Suppose also that `A P * Γ P` is the sum of the terms `M d` with support in `P`, and that
terms with a support of at least `o` variables are good. Then some `A P * Γ P` is good in a higher degree. -/
def IsolatesOneProduct : Prop :=
  ∀ (J T W R σ D : Type) [Finite J] [CommRing R] [Algebra F2 R] [Add W] [DecidableEq σ]
      (B : T → (J → F2) → W) (n o G : ℕ) (O : Finset σ),
    n + 1 ≤ o → #O = 32 * o →
    ∀ (e : (J → F2) → R), DegLE e 1 →
    ∀ (ρ : J → R →ₗ[F2] R), (∀ p μ u, ρ p (μ ^ 2 ^ n * e u) = μ * algebraMap F2 R (u p)) →
    ∀ (A : Finset σ → (J → F2) → R), (∀ P, DegLE (A P) 1) →
    ∀ (Γ : Finset σ → T → R) (s : Finset D) (supp : D → Finset σ) (M : D → T → (J → F2) → R),
    (∀ P ⊆ O, ∀ P' ⊆ O, o ≤ #(P \ P') → Served B G fun t u => A P u * Γ P' t) →
    (∀ P ⊆ O, ∀ t u, A P u * Γ P t = ∑ d ∈ s with supp d ⊆ P, M d t u) →
    (∀ d ∈ s, o ≤ #(supp d) → Served B G (M d)) →
    (∀ P ⊆ O, Served B G fun t u => e u * Γ P t) →
    ∃ P ⊆ O, Served B (2 * 2 ^ n * G + 1) fun t u => A P u * Γ P t

/-- There is a short exposing map for two strings that are read as polynomials in `k` variables, with degrees below `ν`
and below `2 ^ n` in each variable. This is Lemma 17.7 before its parameters are chosen. -/
def ExposingMapsOnCubes : Prop :=
  ∀ n ν k w : ℕ, n * k ≤ 2 ^ w →
    ∃ (L : Type) (_ : Fintype L) (B : ((Fin k → Fin ν) → F2) →ₗ[F2] ((Fin k → Fin (2 ^ n)) → F2) →ₗ[F2] (L → F2)),
      IsMask (2 ^ (133 * (n + 1) ^ 2 * (w + 1))) B ∧
      Fintype.card L ≤ (k * 2 ^ n + 1) ^ (33 * (n + 1)) * (2 ^ n + ν) ^ k

/-- A form of Lemma 17.7, for `l = 4 * 2 ^ (23 w)` and `γ = 2 ^ 2 ^ (3 w)`. There are γ-exposing maps in both directions
between strings on `P`, of `4 ^ l` bits, and somewhat longer strings on `P'`. They have at most γ outputs for each bit
of the longer string. -/
def ShortExposingMaps : Prop :=
  ∀ᶠ w in atTop, ∃ (P P' L L' : Type) (_ : Fintype P) (_ : Fintype P') (_ : Fintype L) (_ : Fintype L')
      (B : (P' → F2) →ₗ[F2] (P → F2) →ₗ[F2] (L → F2)) (B' : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L' → F2)),
    Fintype.card P = 4 ^ (4 * 2 ^ (23 * w)) ∧ Fintype.card P' = 2 ^ (22 * w * 2 ^ (22 * w)) * Fintype.card P ∧
    IsMask (2 ^ 2 ^ (3 * w)) B ∧ IsMask (2 ^ 2 ^ (3 * w)) B' ∧
    Fintype.card L ≤ 2 ^ 2 ^ (3 * w) * Fintype.card P' ∧ Fintype.card L' ≤ 2 ^ 2 ^ (3 * w) * Fintype.card P'

/-- A form of Lemma 17.9. There are `128 l W` sample sets in `P × Fin W`, the graphs of the maps `ω i`, such that every
set of density at least `1 / 2 ^ (l + 1)` has a fraction `1 / (32 W)` of its points in each of them, with at most an
eighth of them excepted. -/
def SampleSetsExist : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (l W : ℕ), 128 ≤ l → 4 ^ l ≤ Fintype.card P → 8 ≤ W →
    ∃ ω : Fin (128 * l * W) → P → Fin W, ∀ Z : Finset (P × Fin W), Fintype.card P * W ≤ 2 ^ (l + 1) * #Z →
      8 * #(univ.filter fun i => #(univ.filter fun p => (p, ω i p) ∈ Z) * (32 * W) < #Z) ≤ 128 * l * W

/-- A form of Lemma 17.10. A γ-exposing map `B₀` gives an exposing map in the sense of `FMask` for strings that are `W`
times as long, with `c l W` times as many outputs. Here `M` bounds the lengths of both strings. -/
def LongExposingMaps : Prop :=
  ∃ c, 0 < c ∧ ∀ (l γ W M : ℕ) (P P' L₀ : Type) [Fintype P] [Fintype P'] [Fintype L₀]
      (B₀ : (P → F2) →ₗ[F2] (P' → F2) →ₗ[F2] (L₀ → F2)),
    IsMask γ B₀ → 1 ≤ γ → c ≤ l → c * l * γ ≤ 2 ^ l →
    4 ^ l ≤ Fintype.card P → 4 ^ l ≤ Fintype.card P' → c ≤ W → Fintype.card P * W ≤ M → Fintype.card P' * W ≤ M →
    ∀ (I J L : Type) [Fintype I] [Fintype J] [Fintype L],
      Fintype.card I ≤ Fintype.card P * W → Fintype.card J ≤ Fintype.card P' * W →
      c * l * W * Fintype.card L₀ ≤ Fintype.card L →
      ∃ B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2), FMask (c * γ) l M (c * l * (M / 2 ^ l + 1)) B

/-- The conclusion of Corollary 17.12, for a list of `lam` bits and a team of `k` blocks of `f` bits. There are maps for
the referee and the players, with at most `lam * U` outputs each, such that every party needs at most `R` monomials as
coefficients. -/
def Ref (k lam f U R : ℕ) : Prop :=
  ∃ l ≤ lam * U, ∃ (B : (Fin lam → F2) →ₗ[F2] (Fin k × Fin f → F2) →ₗ[F2] (Fin l → F2))
      (B' : (Fin f → F2) →ₗ[F2] (Fin lam ⊕ Fin l → F2) →ₗ[F2] (Fin (lam * U) → F2)) (ρ : ℕ),
    IsFRef ρ B B' ∧
    #(univ.filter fun E : Finset (Fin lam) => #E ≤ ρ) ≤ R ∧ #(univ.filter fun E : Finset (Fin f) => #E ≤ ρ) ≤ R

/-- A form of Corollary 17.12. For every list that is long enough compared with its team, there are maps for the referee
and the players. The size `k` of the team and the stretch `U` are tiny compared with the factor `2 ^ (2 * 2 ^ (23 w))`
that is saved in the exponent of the number of coefficients. -/
def RefereeMapsExist : Prop :=
  ∀ᶠ w in atTop, ∃ k U lo, 1 ≤ k ∧ 1 ≤ U ∧ k * U ≤ 2 ^ 2 ^ (4 * w) ∧
    ∀ f lam, lo ≤ lam → 2 ^ (22 * w * 2 ^ (22 * w)) * (k * f) ≤ lam →
      Ref k lam f U (2 ^ (lam / 2 ^ (2 * 2 ^ (23 * w))))

/-- A form of Proposition 17.16, for `l = 2 ^ (23 w)`. One digest of `f τ` bits serves `2 ^ l` pointers of `f` bits,
with `T` blocks and dimension bounds `2 ^ (f / 2 ^ l)`. The logarithms of `τ` and `T` are small compared with `l`. -/
def OneLookup : Prop :=
  ∀ᶠ w in atTop, ∃ T τ f₀, 0 < T ∧ T ≤ 2 ^ 2 ^ (6 * w + 1) ∧ τ ≤ 2 ^ (23 * w * 2 ^ (22 * w)) ∧
    ∀ K ≤ 2 ^ 2 ^ (23 * w), ∀ f ≥ f₀, FMerge K f T (f * τ) (2 ^ (f / 2 ^ 2 ^ (23 * w))) (2 ^ (f / 2 ^ 2 ^ (23 * w)))

/-- Classes of tables that obey the rules of polynomials of degree at most `e`. They hold the coefficients in both
halving arguments, those of Lemmas 17.18 and 18.22. -/
structure Graded {X : Type} (F : ℕ → Table X → Prop) : Prop where
  const : ∀ e (a : F2), F e fun _ => a
  add : ∀ {e σ σ'}, F e σ → F e σ' → F e (σ + σ')
  mul : ∀ {e e' σ σ'}, F e σ → F e' σ' → F (e + e') (σ * σ')
  mono : ∀ {e e' σ}, F e σ → e ≤ e' → F e' σ

/-- The invariant of the halving arguments. The table is a polynomial of degree at most `d` in the tables `η`, with
coefficients in the class `F`, plus at most `N` cylinder intersections for the windows `H`. -/
def Low {X J L : Type} [Fintype J] [Fintype L] (H : J → Finset X) (η : L → Table X) (F : Table X → Prop) (d N : ℕ)
    (T : Table X) : Prop :=
  ∃ (co : Finset L → Table X) (B : Table X), (∀ M, F (co M)) ∧ (∀ M, d < #M → co M = 0) ∧ ProdSum H N B ∧
    T = ∑ M, co M * ∏ l ∈ M, η l + B

/-- Where halving starts: any Boolean function of the tables `v l + η l` is a polynomial in `η`. Its degree, and the
grade of its coefficients, are at most the number of these tables. -/
def ExpansionBeforeHalving : Prop :=
  ∀ (X J L : Type) [Fintype J] [Fintype L] (H : J → Finset X) (η v : L → Table X) (F : ℕ → Table X → Prop),
    Graded F → (∀ l, F 1 (v l)) →
    ∀ Φ : (L → F2) → F2, Low H η (F (Fintype.card L)) (Fintype.card L) 0 fun x => Φ fun l => v l x + η l x

/-- Lemma 17.17, applied at every point. Suppose that each `η l` is a short sum of cylinder intersections, and that
`σ * η l` differs from `z l` by such a sum. Then `σ` times a monomial in `η` is a polynomial of half the degree, with
coefficients made from `σ` and `z`, plus cylinder intersections. -/
def OneHalving : Prop :=
  ∀ (X J L : Type) [Fintype J] [Fintype L] (H : J → Finset X) (η z : L → Table X) (F : ℕ → Table X → Prop),
    Graded F →
    ∀ (σ : Table X) (e e' n d : ℕ) (M : Finset L),
      F e σ → (∀ l, F e' (z l)) → 1 ≤ n →
      (∀ l, ProdSum H n (η l)) → (∀ l, ProdSum H n (z l + σ * η l)) → #M ≤ 2 * d + 1 →
      Low H η (F (e + Fintype.card L * e')) d ((4 * n) ^ Fintype.card L) (σ * ∏ l ∈ M, η l)

/-- If each of `Q` rounds halves the degree in fewer than `2 ^ Q` tables `η`, and moves the coefficients from `F q` to
`F (q + 1)`, then only a member of `F Q` and cylinder intersections remain. -/
def RepeatedHalving : Prop :=
  ∀ (X J L : Type) [Fintype J] [Fintype L] (H : J → Finset X) (η : L → Table X) (F : ℕ → Table X → Prop) (Q N : ℕ),
    (∀ q, F q 0) → (∀ q σ σ', F q σ → F q σ' → F q (σ + σ')) →
    (∀ q < Q, ∀ σ, F q σ → ∀ (d : ℕ) (M : Finset L), #M ≤ 2 * d + 1 → Low H η (F (q + 1)) d N (σ * ∏ l ∈ M, η l)) →
    Fintype.card L < 2 ^ Q →
    ∀ T, Low H η (F 0) (Fintype.card L) 0 T →
      ∃ B, ProdSum H (Q * (2 ^ Fintype.card L * N)) B ∧ F Q (T + B)

/-- Definition 17.3, for `K` pointers of `f` bits and blocks indexed by `L`. Every function `Φ` of `K` lookups is the
sum of two parts. The referee's part has `2 ^ A` terms `E * W`, where `E` depends on neither `Φ` nor the lookup table
`S`, and `W` ignores the pointers. The players' part has `2 ^ B` products, whose factor `i` ignores the block `i`. -/
def TwoPartDecomposition (K f : ℕ) (L : Type) [Fintype L] (A B : ℕ) : Prop :=
  ∃ E : Fin (2 ^ A) → (Fin K → V f) → (L → V f) → F2,
  ∀ (Φ : (Fin K → F2) → F2) (S : V f → (L → V f) → F2),
    ∃ (W : Fin (2 ^ A) → (L → V f) → F2) (h : Fin (2 ^ B) → L → (Fin K → V f) → (L → V f) → F2),
      (∀ ι i p y y', (∀ j, j ≠ i → y j = y' j) → h ι i p y = h ι i p y') ∧
      ∀ p y, Φ (fun a => S (p a) y) = (∑ r, E r p y * W r y) + ∑ ι, ∏ i, h ι i p y

/-- A form of Lemma 17.18(b). A digest for `K < 2 ^ Q` pointers and `T` blocks gives a two-part decomposition on `Q + 1`
teams of `T` blocks and one extra block. -/
def ManyLookups : Prop :=
  ∀ K f T m a b Q A B, 0 < T → K < 2 ^ Q → FMerge K f T m (2 ^ a) (2 ^ b) →
    (Q + 1) * m + (Q + 1) * K * (a + Q + 1) ≤ A →
    Q + (Q + 1) * K * (a + Q + 1) + K * (b + T + 3) ≤ B →
    TwoPartDecomposition K f (Option (Fin (Q + 1) × Fin T)) A B

/-- A lookup matrix, read as a table, is a two-part form for any rules `D` and `Z` on suitably disjoint sets (proofs of
Proposition 18.26 and Theorem 18.27). At the point `x`, the coordinates in `Z 1 x` give the address and the others give
the row. -/
def LookupsHaveTwoPartForm : Prop :=
  ∀ (n K b La ν e A B : ℕ) (L : Type) [Fintype L] [Nonempty L]
      (R P R' P' : Finset (Fin n)) (D : L → V n → Finset (Fin n)) (Z : Fin 2 → V n → Finset (Fin n))
      (ptr : Fin ν → V n → Fin K → V b) (lab : Fin ν → V n → V La) (Φ : V La → V K → F2) (S : Fin ν → V n → V b → F2),
    IsRule R P D → IsRule R' P' Z → Disjoint R P → Disjoint R P' → Disjoint P R' → Disjoint P P' → Disjoint R' P' →
    ν ≤ 2 ^ e → TwoPartDecomposition K (#P + b + 1) L A B →
    TwoForm D Z (B + e) (A + La + e) fun x =>
      ∑ i, Φ (lab i (zeroOn (Z 1 x)ᶜ x)) fun a => S i (zeroOn (Z 1 x) x) (ptr i (zeroOn (Z 1 x)ᶜ x) a)

/-- The conclusion of Proposition 18.20, for fixed windows `H`. There is a rule with windows indexed by `L`, such that a
product of tables blind to them is a leftover plus `2 ^ terms` products of tables blind to the windows `H`, which are
indexed by `Pl`. The partitioned set `P` that holds the rule needs a factor `cost` in its number of columns. -/
def Players (L Pl : Type) [Fintype L] [Fintype Pl] (cost terms : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G P : Finset X) (c t : ℕ) (col : X → Fin c) (H : Pl → Finset X),
    (∀ j, H j ⊆ G) → (∀ j j', j ≠ j' → Disjoint (H j) (H j')) → Disjoint G P →
    cost * (#G + Fintype.card L + t + 1) ≤ c →
    ∃ D : L → (X → F2) → Finset X, IsRule G P D ∧ ∀ h : L → Table X, (∀ l, Free (D l) (h l)) →
      ∃ g : Fin (2 ^ terms) → Pl → Table X, (∀ ι j, g ι j ∈ Bl (H j)) ∧
        ∏ l, h l + ∑ ι, ∏ j, g ι j ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t

/-- A form of Proposition 18.20: fewer than `2 ^ Q` factors can be replaced by `32 (Q + 1) ^ 3`, at a quasi-polynomial
cost in columns. -/
def FewerFactors : Prop :=
  ∀ (L : Type) [Fintype L] (Q : ℕ), Fintype.card L < 2 ^ Q →
    ∃ (Pl : Type) (_ : Fintype Pl) (_ : Nonempty Pl) (terms : ℕ),
      Fintype.card Pl ≤ 32 * (Q + 1) ^ 3 ∧ Players L Pl (2 ^ (256 * (Q + 1) ^ 3)) terms

/-- The identities behind Proposition 18.25. Six segments `G i` with enough columns `K i` carry rules `D` and `Z` such
that every array of two-part forms for them splits over `Y` at the cuts `S`, modulo leftovers. The segment 3 holds the
windows `D` of the players' part, which is split on the segments 0, 1 and 2. The segments 4 and 5 serve the referee's
part. -/
def SplitsAtAnyCut : Prop :=
  ∀ (X Key A B L Pl : Type) [Fintype X] [DecidableEq X] [Bits Key] [Fintype Key] [Fintype A] [Fintype B]
      [Fintype L] [Fintype Pl] [Nonempty Pl] (g La₁ La₂ a t cost terms : ℕ)
      (Y : Finset X) (G : Fin 6 → Finset X) (K : Fin 6 → ℕ) (col : ∀ i, X → Fin (K i)) (D₀ : Finset X)
      (S : Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1 → Finset X),
    Players L Pl cost terms → 2 ≤ g → Fintype.card Pl ≤ g ^ 2 →
    (∀ i, Disjoint Y (G i)) → (Pairwise fun i i' => Disjoint (G i) (G i')) → Fintype.card A * Fintype.card B ≤ 2 ^ a →
    (∀ i, i ≤ 2 → 4 * g ^ ((g + 1) * 2 + 2) * (La₁ + terms + a + #Y + g * ∑ i' ∈ Iio i, #(G i') + g + t + 1) ≤ K i) →
    cost * (#(G 2) + Fintype.card L + t + 1) ≤ K 3 →
    (∀ i, 4 ≤ i → 4 * g ^ ((g + 1) * 1 + 2) * (La₂ + a + #Y + g * ∑ i' ∈ Iio i, #(G i') + g + t + 1) ≤ K i) →
    ∃ (D : L → (X → F2) → Finset X) (Z : Fin 2 → (X → F2) → Finset X),
      IsRule (G 0 ∪ G 1 ∪ G 2) (G 3) D ∧ IsRule (G 4) (G 5) Z ∧
      ∀ T : A → B → Key → Table X, (∀ al be k, TwoForm D Z La₁ La₂ (T al be k)) →
        ∃ (P : Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1 → A → Key → Table X)
            (Q : Keys.Node.Index g 2 ⊕ Keys.Node.Index g 1 → B → Key → Table X),
          (∀ j al y, P j al y ∈ Bl (D₀ ∪ (Y \ S j))) ∧ (∀ j be y, Q j be y ∈ Bl (D₀ ∪ (Y ∩ S j))) ∧
          ∀ al be y, (fun x => T al be y (zeroOn D₀ x)) + ∑ j, P j al y * Q j be y ∈ Keys.Node.thin D₀ G col t

/-- A form of Theorem 18.27. A lookup matrix with a two-part decomposition gives pads, if the overheads `cost` and
`τ + 1` are at most `g ^ g` and the other parameters are at most `u`. The level drops by `n`. -/
def DecompositionGivesPads : Prop :=
  ∀ (L Pl : Type) [Fintype L] [Nonempty L] [Fintype Pl] [Nonempty Pl] (n g u cost terms τ K b La e B Lv Lv' : ℕ),
    Players L Pl cost terms → 2 ≤ g → Fintype.card Pl ≤ g ^ 2 → cost ≤ g ^ g → τ + 1 ≤ g ^ g →
    B + e + terms ≤ u → Fintype.card L ≤ u → b + 1 ≤ u → La + e ≤ u →
    (∀ f, b + 1 ≤ f → f ≤ 2 * n → TwoPartDecomposition K f L (f * τ) B) →
    HasLookupMatrix n K b La e Lv' → n + Lv ≤ Lv' →
    HasPads n g u Lv

/-- A form of Lemma 29.13. There are arbitrarily large widths `2 ^ j` such that, for large `z`, a lookup matrix on
`2 ^ (E j) * z` coordinates gives pads. It may have `2 ^ (x (E j + 3))` lookups, which is what composing a local
generator up to that length takes. -/
def LookupsGivePads : Prop :=
  ∀ E x j₀ : ℕ, ∃ j ≥ j₀, ∃ g, 2 ≤ g ∧ g ^ g ≤ 2 ^ j ∧
    ∃ z₀, ∀ z ≥ z₀, ∀ K ≤ 2 ^ (x * (E * j + 3)), ∀ Lv Lv',
      HasLookupMatrix (2 ^ (E * j) * z) K z z z Lv' → 2 ^ (E * j) * z + Lv ≤ Lv' →
      HasPads (2 ^ (E * j) * z) g (2 ^ j * z) Lv

end Pke.Halving
