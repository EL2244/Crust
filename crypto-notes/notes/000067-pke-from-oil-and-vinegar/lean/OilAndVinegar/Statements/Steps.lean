import OilAndVinegar.Definitions.Construction
import Shared.Complexity.Bits.Basic

/-!
# The steps of the proof of Theorem 1.1

The search assumption gives a decision assumption, that gives operators, operators give a noisy mosaic that looks
random, and operators and a mosaic give the scheme. Oil and vinegar has disappeared after the second step.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

/-- **Lemma 6.2.** A distinguisher of size `S` with advantage `1 / Q` between 𝒟(n + v, t, k) and uniform gives a circuit
of size `b (S + 1)` that fails on 𝒵(o; n, K) with probability at most `b q ^ (n - v)`, where `b = poly(n, K, v, Q)`. -/
def SolverFromDistinguisher : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (type : FormType), type.AllowedOver F →
    ∃ C : ℕ, ∀ n o K v t k Q S : ℕ, 2 * t ≤ o → o ≤ n → 2 * k ≤ K → 1 ≤ v → 1 ≤ Q →
      ∀ D : _ → F2, HasCirc D S →
        1 / (Q : ℝ) ≤ |(decisionProblem (type.sign : F) (n + v) t k).pr (D · = 1) - (unif _).pr (D · = 1)| →
        let b := (n + K + v + Q) ^ C
        ∃ solver : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F,
          HasCirc solver (b * (S + 1)) ∧ failureRate F type solver ≤ b * (Fintype.card F : ℝ) ^ ((n : ℝ) - v)

/-- **Step 1: from search to decision.** Under the hypothesis of Theorem 1.1, the distribution 𝒟(s, t, k) is
pseudorandom for `t ≤ s ^ (1 - 3 c)` and `k ≤ s ^ (g / 2)`. -/
def DecisionFromSearch : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] (type : FormType) (g c : ℝ) (r : ℕ → ℝ) (K : ℕ → ℕ),
    0 < g → 0 < c → c ≤ 1 / 10 → type.AllowedOver F → InRange g c r K → SearchSometimesFails F type c r K →
      DecisionIsHard (type.sign : F) (1 - 3 * c) (g / 2)

/-- **Step 2: removing the transposes.** The decision assumption gives operators, sums of six products, that look random
on `s ^ (g / 4)` inputs and whose outputs have at least `6 s ^ (1 - 7 c)` rows. -/
def OperatorsFromDecision : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (type : FormType) (g c : ℝ),
    0 < g → 0 < c → c ≤ 1 / 10 → DecisionIsHard (type.sign : F) (1 - 3 * c) (g / 2) →
      ∃ ops : Operators F, ops.Suitable (g / 4) (7 * c)

/-- **Lemma 6.1, the mosaic lemma.** If there are operators that look random on a few inputs and shrink them little
enough, then there are a pattern and a noise of low rank such that a random mosaic plus noise looks random. The paper
has only sides that are powers of two, in both the hypothesis and the conclusion. Here both are about all sides. -/
def MosaicLemma : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (ops : Operators F),
      ops.Suitable γ c₀ → ∃ M : Mosaics F, M.Suitable γ c₀

/-- An operator multiplies the rank by at most six, also when it is applied inside tiles or across them. -/
def OperatorsKeepRankLow : Prop :=
  ∀ (F S T G : Type) [Field F] [Fintype S] [Fintype T] [Fintype G] (f : Operator F S T),
    (∀ X, (f.apply X).rank ≤ 6 * X.rank) ∧ (∀ U : Tiled F S G, (insideTiles f U).rank ≤ 6 * U.rank) ∧
      ∀ U : Tiled F G S, (acrossTiles f U).rank ≤ 6 * U.rank

/-- Alice works inside the tiles and Bob across them, so the order does not matter (Figure 1). -/
def OperatorsCommute : Prop :=
  ∀ (F S T S' T' : Type) [Field F] [Fintype S] [Fintype T] [Fintype S'] [Fintype T'] (fA : Operator F S T)
    (fB : Operator F S' T') (U : Tiled F S S'), insideTiles fA (acrossTiles fB U) = acrossTiles fB (insideTiles fA U)

/-- **Step 3: the scheme.** It works with any suitable operators and mosaics. -/
def SchemeFromMosaics : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (ops : Operators F) (M : Mosaics F) (γ c₀ : ℝ),
    0 < γ → γ ≤ 1 → ops.Suitable γ c₀ → M.Suitable γ c₀ → SchemeWorks ops M

/-! ## All the steps together -/

/-- **Theorem 1.1, for the scheme that the paper describes.** -/
def SchemeFromSearch : Prop :=
  ∀ g : ℝ, 0 < g → g ≤ 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (type : FormType) (r : ℕ → ℝ) (K : ℕ → ℕ),
      type.AllowedOver F → InRange g c r K → SearchSometimesFails F type c r K → ConstructionWorks F (g / 4)

/-- **The headline, for the scheme that the paper describes.** For signature keys the operators look random on almost
`s ^ (1 / 4)` inputs. -/
def SchemeFromHiddenOilSpace : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Coded F] [Bits F] [Faithful F] (r p γ : ℝ), 2 < r → p < 1 → 0 < γ → γ < 1 / 4 →
    OilSpaceIsHidden F r p → ConstructionWorks F γ

end OilAndVinegar
