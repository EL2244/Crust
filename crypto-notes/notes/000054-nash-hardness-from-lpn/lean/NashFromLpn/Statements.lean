import NashFromLpn.Definitions
import PathHiding.Definitions.FunctionalEncryption
import PathHiding.Definitions.Obfuscators
import Shared.Complexity.Definitions.Classes

/-!
# Finding a Nash equilibrium is hard if LPN is

Compressing obfuscators and secret-key functional encryption are as in the companion paper on path hiding (note 000033). The main theorem
mentions neither.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography
open PathHiding (CompressingObfuscatorExists FunctionalEncryptionExists)

/-- **Theorem 1.1.** If LPN is hard for circuits of polynomial size at any one inverse-polynomial noise rate, then so is finding
an approximate Nash equilibrium of a two-player game. -/
def MainTheorem : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → LpnIsHard Polynomially δ → HardGamesExist Polynomially

/-! ## Other assumptions, other problems, and subexponential hardness -/

/-- One of three problems is hard: low-noise LPN, inverting Goldreich's function, or sparse LPN. -/
inductive SomeProblemIsHard (L : Level) : Prop
  | lpn (δ : ℝ) : 0 < δ → δ < 1 → LpnIsHard L δ → SomeProblemIsHard L
  | goldreich (k : ℕ) (P : Str k → F2) (σ : ℝ) : 1 < σ → GoldreichIsHard L P σ → SomeProblemIsHard L
  | sparseLpn (k : ℕ) (σ μ : ℝ) : 1 ≤ k → 1 < σ → 0 < μ → μ < 1 / 2 → SparseLpnIsHard L k σ μ → SomeProblemIsHard L

/-- A claim holds for polynomial hardness, and also for subexponential hardness. -/
def AtBothLevels (claim : Level → Prop) : Prop := claim Polynomially ∧ claim Subexponentially

/-- **Theorems 10.2 and 10.3.** Each of the three assumptions gives hard lines and hard games. -/
def FromEachAssumption : Prop := AtBothLevels fun L => SomeProblemIsHard L → HardLinesExist L ∧ HardGamesExist L

/-- **Theorem 10.7.** So does secret-key functional encryption. -/
def FromFunctionalEncryption : Prop :=
  FunctionalEncryptionExists Polynomially → HardLinesExist Polynomially ∧ HardGamesExist Polynomially

/-- End-of-Metered-Line lies in PPAD ∩ PLS, so hard lines make that class hard. -/
def MeteredLineInPPADAndPLS : Prop := InPPAD MeteredLine.IsSolution ∧ InPLS MeteredLine.IsSolution

/-! ## The three steps of the proof -/

/-- **Proposition 10.6.** Each assumption gives a one-way function and a compressing obfuscator. -/
def AssumptionsGivePrimitives : Prop :=
  AtBothLevels fun L => SomeProblemIsHard L → OneWayFunctionExists L ∧ CompressingObfuscatorExists L

/-- **Theorem 5.6.** These two give hard lines. The line in the proof is the walk through a tree of locked boxes. -/
def GeneralTheorem : Prop := AtBothLevels fun L => OneWayFunctionExists L → CompressingObfuscatorExists L → HardLinesExist L

/-- **The reduction of Chen, Deng and Teng,** which the paper cites and which is proved here. End-of-Line reduces to finding a
`1 / (k + 1)`-approximate equilibrium, where `k` is written in unary. -/
def EquilibriaRevealEnds : Prop :=
  ReducesTo Line.IsEnd fun (p : Game × ℕ) => Game.IsEquilibrium (1 / (p.2 + 1)) p.1

/-! ## Tests of the definitions -/

/-- The hypothesis of the main theorem fails only if LPN is really broken, since it holds if no circuit finds the secret. -/
def SearchLpnSuffices : Prop := AtBothLevels fun L => ∀ δ : ℝ, SearchLPN L (fun n => n ^ (-δ)) → LpnIsHard L δ

/-- The only solution of a single line is its last vertex. -/
def SinkIsOnlySolution : Prop := ∀ (I : MeteredLine) x t, I.IsLineThrough x t → ∀ y, I.IsSolution y ↔ y = x t

/-- Every game has approximate equilibria that a solver has room to write down. -/
def ShortEquilibriaExist : Prop := ∃ c : ℕ, ∀ (G : Game) (k : ℕ),
  ∃ σ, G.IsEquilibrium (1 / (k + 1)) σ ∧ codeLength σ ≤ (G.m + G.n + k) ^ c

/-- The circuits of `HardToSolve` can do whatever a probabilistic polynomial-time algorithm can. -/
def HardForAlgorithms : Prop :=
  ∀ (X : Type) [Coded X] (Y : X → Type) [∀ x, Coded (Y x)] (Solves : ℕ → ∀ x, Y x → Prop) (μ : ℕ → Law X),
    Samplable μ → (Polynomially fun n => HardToSolve (Solves n) (μ n)) →
      ∀ A : ∀ p : ℕ × X, Law (Y p.2), Samplable A → Negligible fun n => (μ n).ex fun x => (A (n, x)).pr (Solves n x)

/-- They can read a game and write an answer. If the error may be 1/2, then circuits of polynomial size beat every probability
below 1, by the algorithm of Daskalakis, Mehta and Papadimitriou. -/
def RoughEquilibriaAreEasy : Prop := ∀ games : ℕ → Law Game, Samplable games →
  ∃ c : ℕ, ∀ᶠ n in Filter.atTop, ∀ ε < 1, ¬HardToSolve (Game.IsEquilibrium (1 / 2)) (games n) (n ^ c) ε

/-- The conclusion of the main theorem is not true for free: it separates P from NP. -/
def HardGamesSeparatePFromNP : Prop := HardGamesExist Polynomially → P ≠ NP

end NashFromLpn
