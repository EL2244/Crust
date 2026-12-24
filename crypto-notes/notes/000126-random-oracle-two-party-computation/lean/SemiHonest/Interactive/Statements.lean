import SemiHonest.Definitions

/-!
# A test of the model: simulators that answer queries one by one

The simulators of Definition 6.1 choose the whole oracle before the distinguisher asks anything. In many proofs in the random oracle
model the simulator sees each query as it comes, and only then makes up the answer. This file writes down such simulators, and
states that the oracle can be removed under this weaker hypothesis too. No other statement uses it.
-/

noncomputable section
namespace SemiHonest
open Cryptography Shared

namespace Interactive
variable {Z V σ α : Type}

/-- The output of an algorithm whose queries go to `G`, which has a state and tosses fresh coins for each answer. -/
def play (G : σ → Z → Law (V × σ)) : QueryAlg Z V α → σ → Law α
  | .ret a, _ => .pure a
  | .ask z k, s => (G s z).bind fun p => play G (k p.1) p.2

/-- `μ` draws an oracle and a sample, and `ν` draws a first state for `G` and a sample. No algorithm that gets the sample and asks at
most `T` queries tells them apart with advantage above `δ`. -/
def LookAlike (T : ℕ) (δ : ℝ) (μ : Law ((Z → V) × α)) (G : σ → Z → Law (V × σ)) (ν : Law (σ × α)) : Prop :=
  ∀ D : α → QueryAlg Z V Bool, (∀ a, (D a).AtMost T) →
    |(μ.pr fun w => (D w.2).run w.1 = true) - ν.ex fun w => (play G (D w.2) w.1).pr (· = true)| ≤ δ

/-- As in Definition 6.1, except that the simulators make up a view and a state, from which they go on to answer queries. -/
def Secure {X Y OA OB : Type} (P : Protocol X Y OA OB) (F : Task X Y OA OB) (T : ℕ) (δ : ℝ) : Prop :=
  ∃ (σ : Type) (G : σ → P.Point → Law (Word P.width × σ)) (simA : X → OA → Law (σ × P.alice.View))
    (simB : Y → OB → Law (σ × P.bob.View)), ∀ x y,
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewA, e.outputs)) G
      ((F x y).bind fun o => (simA x o.1).map fun w => (w.1, w.2, o)) ∧
    LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewB, e.outputs)) G
      ((F x y).bind fun o => (simB y o.2).map fun w => (w.1, w.2, o))

/-- The task can be performed in the random oracle model, with simulators of this kind. -/
def PossibleWithOracle {X Y OA OB : ℕ → Type} (F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ)) : Prop :=
  ∃ P, PolynomialCost P ∧ ∀ T, PolyBounded T → ∃ δ, Negligible δ ∧ ∀ κ, Secure (P κ) (F κ) (T κ) (δ κ)

end Interactive

/-- The simulators of Definition 6.1 are a special case. The oracle still never helps with a deterministic task, or with a task on
short inputs. -/
def InteractionDoesNotHelp : Prop :=
  (∀ (X Y OA OB : Type) (P : Protocol X Y OA OB) F T δ, P.Secure F T δ → Interactive.Secure P F T δ) ∧
  ∀ X Y OA OB : ℕ → Type,
    (∀ (fA : ∀ κ, X κ → Y κ → OA κ) (fB : ∀ κ, X κ → Y κ → OB κ), Long X → Long Y →
      Interactive.PossibleWithOracle (fun κ => evaluation (fA κ) (fB κ)) → PossibleWithoutOracle fun κ => evaluation (fA κ) (fB κ)) ∧
    ∀ F : ∀ κ, Task (X κ) (Y κ) (OA κ) (OB κ), Short X → Short Y → Interactive.PossibleWithOracle F → PossibleWithoutOracle F

end SemiHonest
