import OTThreshold.Definitions.Predictors
import OTThreshold.Definitions.Tasks

/-!
# Attackers with advice (Remark 11.2)

Advice is a sequence `z` of strings. An attacker reads `z κ` beside its view, in time polynomial in `κ` and in the lengths of
both. Honest parties have no advice. Below, `Z` is a set of such sequences. All those of polynomial length give circuits of
polynomial size, and `{fun _ => []}` gives uniform attackers.
-/

noncomputable section
namespace OTThreshold
open Complexity
open Cryptography (Str)

abbrev Advice := List Bool

/-- The advice `z` is added to both views, where attackers can read it. -/
abbrev Source.withAdvice {X Y : Type} (S : Source X Y) (z : Advice) : Source X Y where
  views := S.views.map fun v => ((v.1, z), (v.2, z))
  outA v := S.outA v.1
  outB v := S.outB v.1

/-- One PPT protocol is an OT on `I` against all the advice in `Z`. This asks nothing if `Z` is empty. -/
def OTExistsAgainst (Z : Set (ℕ → Advice)) (I : Set ℕ) : Prop :=
  ∃ π : ℕ → Protocol Sent Received, IsPPT π ∧ ∀ z ∈ Z, IsOTOn I fun κ => (π κ).source.withAdvice (z κ)

/-- There is a `(p, q, ε)`-weak OT protocol on `I` in which no advice in `Z` raises the advantages above `p` and `q`. -/
def WeakOTExistsAgainst (Z : Set (ℕ → Advice)) (I : Set ℕ) (p q ε : ℝ) : Prop :=
  ∃ π, IsPPT π ∧ IsWeakOTOn I π p q ε ∧ ∀ z ∈ Z,
    AdvLE (V := View Unit × Advice) I (fun κ => ((π κ).source.withAdvice (z κ)).forSender) p ∧
    AdvLE (V := (View Unit × Advice) × F2) I (fun κ => ((π κ).source.withAdvice (z κ)).forReceiver) q

/-- Some protocol computes `φ` privately, and stays private against all the advice in `Z`. -/
def PrivatelyComputableAgainst (Z : Set (ℕ → Advice)) {ℓ : ℕ} (φ : Str ℓ → Str ℓ → F2) (ε ρ : ℝ) : Prop :=
  ∃ π, IsPPT π ∧ ComputesPrivately π φ ε ρ ∧ ∀ z ∈ Z,
    let alice x y κ := ((π κ).views x y).map fun v => (v.1, z κ)
    let bob x y κ := ((π κ).views x y).map fun v => (v.2, z κ)
    (∀ x y y', Neighbors y y' → WithinFactor ε (alice x y) (alice x y')) ∧
    ∀ x x' y, Neighbors x x' → WithinFactor ε (bob x y) (bob x' y)

end OTThreshold
