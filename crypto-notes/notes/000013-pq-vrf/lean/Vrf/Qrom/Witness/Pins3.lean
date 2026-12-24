import Vrf.Qrom.Statement.Normal
import Vrf.Qrom.Statement.Hide
/-! # Pins: what a layer costs in a budget, and what the planting lemma, close samples and part (a) of the normal form give -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Quantum Vrf.Core Vrf.Qrom.Normal
open Common hiding right

/-- A layer is free if it does not call the oracle. Otherwise it costs its slots and one unit of depth. -/
def LayerCosts : Prop := ∀ (Q α : Type) (R : Q → Type) (S : Regs) (a o : Q → Bool) j l f (k : Tree S Q R α) q d h,
  Budget a o j (.layer l f k) q d h ↔ ((∀ x, Reads a o (f x) 0) ∧ Budget a o j k q d h) ∨
    ((∀ x, Reads a o (f x) j) ∧ l.card ≤ q ∧ 1 ≤ d ∧ Budget a o j k (q - l.card) (d - 1) h)
/-- Part (a) has three terms. -/
def PseudorandomGives : Prop := Pseudorandom → ∀ (Q J Y En : Type) (R : Q → Type) (S : System Q R) (cell : En → S.Entry)
  (name : S.Pub → En → J) (μ : PMF Y) (M : S.Sim) η k (E : Env Q R) (ε : ℝ) (A : (hashed S Y cell name).Player Prop) j q d h,
  M.Still η k → Tabled E all → 0 ≤ ε → (∀ c, Spread (η c) ε) → (∀ i, Counted (hashed S Y cell name).mark onHash j q d h (A i)) →
  (simulator cell name M η).delta (world E _ μ) (fun _ => μ) A ≤
    M.delta E η ((toValues cell name μ).run A) + √(work (j * q) d h * ε) + clash name M E η
/-- The root form of the planting lemma, at any ε and ε'. -/
def PlantGives : Prop := Plant → ∀ (Ω Z α : Type) (V : Z → Type) (τ : PMF Ω) (tab : Ω → Table V) (P : Planting Ω α) win (p : Prog Z V α)
  o j q d h (ε ε' : ℝ), 0 ≤ ε → 0 ≤ ε' → Counted all o j q d h p → P.Covers τ win → (∀ w z, ¬ o z → P.load tab w z = 0) →
  mean τ (fun w => ⨆ z, P.load tab w z) ≤ .ofReal ε → mean τ (fun w => ⨆ y, P.heap w y) ≤ .ofReal ε' →
  wins τ tab p win ≤ (√(ε' + h * ε) + 2 * √(j * q * d * ε)) ^ 2
/-- The additive bound for samples within statistical distance ε. -/
def CloseGives : Prop := CloseSamples → ∀ (Z : Type) (V : Z → Type) (ν ν' : (z : Z) → PMF (V z)) (p : Prog Z V Prop) o j q d h (ε : ℝ),
  0 ≤ ε → Counted all o j q d h p → (∀ z, ¬ o z → ν z = ν' z) → (∀ z, statDist (ν z) (ν' z) ≤ ε) →
  |(Env.random ν).Pr p - (Env.random ν').Pr p| ≤ 2 * (h * ε + 2 * √(j * q * d * ε))
theorem spelled : LayerCosts ∧ PseudorandomGives ∧ PlantGives ∧ CloseGives :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => .rfl,
    fun c Q J Y En R S cell name μ M η k E ε A j q d h s => (c Q J Y En R S cell name μ M η k s).2 E ε A j q d h,
    fun c Ω Z α V τ tab P win p o j q d h ε ε' a₁ a₂ a₃ a₄ a₅ a₆ a₇ => (c Ω Z α V τ tab P win p o j q d h ε ε' a₁ a₂ a₃ a₄ a₅ a₆ a₇).1,
    fun c Z V ν ν' p o j q d h ε a₁ a₂ a₃ a₄ => ((c Z V ν ν' p o j q d h ε a₁ a₂ a₃).2 a₄).1⟩
end Vrf.Qrom.Witness
