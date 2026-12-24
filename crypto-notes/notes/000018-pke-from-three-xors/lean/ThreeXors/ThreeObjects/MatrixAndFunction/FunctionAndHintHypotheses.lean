import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import ThreeXors.Compression.NoiseSystem.SystemWithCoins
import ThreeXors.IndependentFactors.Rows.PadsAndRows
import ThreeXors.IndependentFactors.RunningTime.RootClassesAndColors
import ThreeXors.IndependentFactors.RunningTime.SignatureForAllCodes
import ThreeXors.IndependentFactors.Shifts.Reduction.ColorsOfNodes
import ThreeXors.PublicKeys.PathHiding.EncodingsOfAllPrograms
import ThreeXors.ThreeObjects.MatrixAndFunction.GeneralizedWeakPseudorandomFunction

/-! # The hypotheses (Shallow) and (Hint)

Two of the three hypotheses of Definition 29.5, each at a single length (`HasWeakPrf`, `HintHardAt`). The file also
states what they are used for. Together they give a hard circuit pair (`HardCircuitPairsExist`). With pads and quadratic
generators, such a pair gives a noise system and a pseudorandom generator (`NoiseSystemAndGeneratorExist`). Both
statements are proved in `PublicKeys/CircuitFamilies`. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs.Lin
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

/-- The advantage 2^-L. Security at level L means this advantage against circuits of size 2^L. -/
abbrev lv (L : ℕ) : ℝ := 1 / ((2 ^ L : ℕ) : ℝ)

/-- **(Shallow).** There is an (n, w, D; L)-shallow generalized weak PRF (Definition 12.31). It has 2^(4n + 3) addresses
and multiplicative depth D, and is secure at level L. The lengths of its key and its evaluation points, its width and
the size of its branching program are at most 2^w. -/
def HasWeakPrf (n w D L : ℕ) : Prop :=
  ∃ (κ π : ℕ) (f : V κ → V π → F2), κ ≤ 2 ^ w ∧ π ≤ 2 ^ w ∧
    HasTower (fun p : V κ × V π => f p.1 p.2) D (2 ^ w) ∧ HasProg (fun p : V κ × V π => f p.1 p.2) (2 ^ w) ∧
    Helped (V (4 * n + 3)) f (2 ^ L) (lv L)

/-- **(Hint).** The hint problem is (y, L)-hard (Definition 12.42): with 2^y hidden bits and labels computed in size
2^(3y), it is not solved in size 2^L. -/
def HintHardAt (y L : ℕ) : Prop := ¬HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L)

/-- A form of **Proposition 16.14.** (Shallow) and (Hint) at level 2L give a circuit pair that is hard at level L, with
4^n addresses and R keys in each label. The two circuits have total size at most M and total depth at most 2(D + 11),
and these numbers are small enough for a noise system with the parameter u. -/
def HardCircuitPairsExist : Prop :=
  ∀ R c : ℕ, ∃ k₁ y₀ : ℕ, ∀ {n w D y g L u : ℕ},
    y₀ ≤ y → w + R ≤ y → k₁ * y ≤ g → k₁ * y ≤ n → k₁ * y ≤ L →
    4 * (D + 11) + 10 ≤ 2 ^ g → 2 * g * (c * (2 * (D + 11) + 1)) ≤ u →
    HasWeakPrf n w D (2 * L) → HintHardAt y (2 * L) →
    ∃ (M : ℕ) (Γ : Pass.Circuits R), (M + 2 * (D + 11) + 2) ^ (c * (2 * (D + 11) + 1)) ≤ 2 ^ u ∧
      Γ.Fits M (2 * (D + 11)) ∧ HardCircuit Γ (4 ^ n) (2 ^ L) (lv L)

open Sig in
/-- A form of **Theorem 28.1.** Take a set system σ on N coordinates with large intersections and a space of small
dimension. Suppose that it has pads and rows and a quadratic generator at every cut, and that a small circuit pair is
hard, all against size S³ with advantage 1/S³. Then there are a noise system, and a generator with one bit of stretch
that branching programs compute, both secure against size S with advantage 1/S. -/
def NoiseSystemAndGeneratorExist : Prop := ∃ (k c : ℕ) (_ : NeZero k), ka * 5 < k ∧
    ∀ u l D M, c * (D + 1) ≤ u → (M + D + 2) ^ (c * (D + 1)) ≤ 2 ^ u → k * u ≤ l → (codes ht k (u / 2)).Small k 1 u ∧
    ∀ {Nd J : Type} [Fintype Nd] [Fintype J] [Nonempty J] {N lam : ℕ} (σ : System Nd (codes ht k (u / 2)) (Fin N))
      (Λ : Levels σ) (top : Λ.B = ht + 1), Fintype.card Nd ≤ 2 ^ u → Fintype.card J ≤ 2 ^ u →
      0 < σ.mid → σ.Meets ka (10 * l) → Module.finrank F2 (σ.space ka) * 2 ^ (9 * l) ≤ 2 ^ N →
      ∀ Γ : Pass.Circuits (R + 2), Γ.Fits M D → ∀ S, 2 ^ (c * N) ≤ S →
        PadsAndRows σ J (Fin (2 ^ u)) (Fin (2 ^ (8 * u))) lam (4 * (k * u)) (S ^ 3) (1 / S ^ 3) →
        (∀ (Φ : Quad.Frame Nd J (Fin (2 ^ u)) (Fin (2 ^ (8 * u))) (codes ht k (u / 2)) ht)
          (Sr : Sources (codes ht k (u / 2)) ht (Ow ht)), Φ.len ≤ k →
          (Sr.cutLaw Φ lam Λ top).Holds (S ^ 3) (1 / S ^ 3)) →
        HardCircuit Γ (4 ^ N) (S ^ 3) (1 / S ^ 3) →
        HasBlockSystem (c * u * (D + 1)) (2 * N) l S (1 / S) ∧
        ∃ (n c' : ℕ) (G : V n → V n × F2), n + c' ≤ 2 ^ (5 * (N + 2)) ∧ Obf.ShallowStep n c' S (1 / S) G

end Pke.WeakPrfs.Lin
