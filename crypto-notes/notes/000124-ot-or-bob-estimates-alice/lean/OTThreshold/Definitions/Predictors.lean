import OTThreshold.Definitions.OT

/-! # What an efficient party can estimate, up to a constant error -/

noncomputable section
namespace OTThreshold
open Complexity Filter
open Cryptography (PPT advantage)

/-- The limit superior of `x` along `I` is at most `a`. It is taken in the extended reals, where it always exists. -/
def LimsupLE (I : Set ℕ) (x : ℕ → ℝ) (a : ℝ) : Prop := limsup (fun κ => (x κ : EReal)) (along I) ≤ a

/-- Every infinite set of security parameters has an infinite subset with the property `P`. -/
def Often (P : Set ℕ → Prop) : Prop := ∀ I : Set ℕ, I.Infinite → ∃ J ⊆ I, J.Infinite ∧ P J

/-! ## Predictors -/

/-- A rational number in `[-1, 1]`, written in binary. -/
abbrev Estimate : Type := Set.Icc (-1 : ℚ) 1

instance : Coded Estimate := .comap (fun t : Estimate => Binary.mk t.val) fun _ _ h => Subtype.ext (Binary.mk.inj h)

/-- A PPT algorithm that estimates a sign from `κ` and a view. -/
structure Predictor (V : Type) [Coded V] where
  run : ℕ → V → Law Estimate
  ppt : PPT run

variable {V X Y : Type} [Coded V]

/-- `f.ex κ μ φ` is `E[φ(Y, f(V))]`, where the view `V` and the sign `Y` are drawn from `μ` and `f` is run once. -/
def Predictor.ex (f : Predictor V) (κ : ℕ) (μ : Law (V × F2)) (φ : ℝ → ℝ → ℝ) : ℝ :=
  μ.ex fun p => (f.run κ p.1).ex fun t => φ (bitSign p.2) t.val

/-- The mean-square error. -/
def Predictor.error (f : Predictor V) (κ : ℕ) (μ : Law (V × F2)) : ℝ := f.ex κ μ fun y t => (y - t) ^ 2

/-- The computational advantage on `I` is at most `p` (Definition 9.1). -/
def AdvLE (I : Set ℕ) (μ : ℕ → Law (V × F2)) (p : ℝ) : Prop :=
  ∀ f : Predictor V, LimsupLE I (fun κ => f.ex κ (μ κ) fun y t => y * t) p

/-- The computational mean-square advantage on `I` is at most `a`. -/
def Adv₂LE (I : Set ℕ) (μ : ℕ → Law (V × F2)) (a : ℝ) : Prop :=
  ∀ f : Predictor V, LimsupLE I (fun κ => f.ex κ (μ κ) fun y t => 2 * y * t - t ^ 2) a

/-- On `I`, the outputs of `π` have correlation at least `α`, and efficient parties have mean-square advantages at most `a`
and `b`. -/
def HasParametersOn (I : Set ℕ) (π : ℕ → Protocol F2 F2) (α a b : ℝ) : Prop :=
  (∀ᶠ κ in along I, α ≤ (π κ).source.correlation) ∧
    Adv₂LE (V := View Unit) I (fun κ => (π κ).source.forAlice) a ∧
    Adv₂LE (V := View Unit) I (fun κ => (π κ).source.forBob) b

/-- On `I`, the outputs of `π` have `α > √(ab)`. -/
def IsPastThresholdOn (I : Set ℕ) (π : ℕ → Protocol F2 F2) : Prop := ∃ α a b : ℝ, √(a * b) < α ∧ HasParametersOn I π α a b

/-- `π` is a `(p, q, ε)`-weak OT protocol on `I` (Definition 9.3). -/
structure IsWeakOTOn (I : Set ℕ) (π : ℕ → Protocol Sent Received) (p q ε : ℝ) : Prop where
  sender : AdvLE (V := View Unit) I (fun κ => (π κ).source.forSender) p
  receiver : AdvLE (V := View Unit × F2) I (fun κ => (π κ).source.forReceiver) q
  error : LimsupLE I (fun κ => (π κ).source.error) ε

/-! ## What both parties know -/

/-- On `J`, Alice has an estimate `f` of Bob's sign that no efficient estimate beats by more than `δ`, and Bob computes it to
within `δ` in mean square, by running `g`. -/
def BobKnowsAlicesEstimate (J : Set ℕ) (δ : ℝ) (π : ℕ → Protocol Unit F2) : Prop :=
  ∃ f g : Predictor (View Unit),
    (∀ f' : Predictor (View Unit), ∀ᶠ κ in along J, f.error κ (π κ).source.forAlice ≤ f'.error κ (π κ).source.forAlice + δ) ∧
    ∀ κ ∈ J, ((π κ).results (f.run κ) (g.run κ)).ex (fun t => (t.1.val - t.2.val : ℝ) ^ 2) ≤ δ

/-- The value `z` that `Z` computes from the view `v` is, up to `δ`, all that can be learned efficiently about `y`: no
distinguisher notices when `y` is drawn afresh from a law that depends on nothing but `z`. -/
def Explains [Coded Y] {n : ℕ} (J : Set ℕ) (δ : ℝ) (Z : ℕ → V → Law (Fin n)) (μ : ℕ → Law (V × Y)) : Prop :=
  ∃ ν : Fin n → Law Y, ∀ D : ℕ → V × Fin n × Y → Law F2, PPT D → ∀ᶠ κ in along J,
    advantage (D κ)
      (do let (v, y) ← μ κ; let z ← Z κ v; return (v, z, y))
      (do let (v, _) ← μ κ; let z ← Z κ v; let y ← ν z; return (v, z, y)) ≤ δ

/-- `π` is `δ`-trivial on `J` (Definition 12.3): both parties can compute one value of constant length, and it tells each of
them all that it can learn about the other's output. -/
def IsTrivialOn [Coded X] [Coded Y] (J : Set ℕ) (δ : ℝ) (π : ℕ → Protocol X Y) : Prop :=
  ∃ (n : ℕ) (ZA ZB : ℕ → View Unit → Law (Fin n)), PPT ZA ∧ PPT ZB ∧
    (∀ κ ∈ J, ((π κ).results (ZA κ) (ZB κ)).pr (fun z => z.1 ≠ z.2) ≤ δ) ∧
    Explains J δ ZA (fun κ => (π κ).source.forAlice) ∧ Explains J δ ZB (fun κ => (π κ).source.forBob)

end OTThreshold
