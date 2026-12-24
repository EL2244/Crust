import MaskedHiding.QuantumSeededLeafDefs
import MaskedHiding.OracleAlgorithmDefs
/-! Quantum algorithms and straight-line extractors. -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Val α : Type} [Fintype B]

/-- F H f ψ is the mean of f (output) for a quantum algorithm on H with d rounds, T queries, C calls -/
inductive QAlg : ℕ → ℕ → ℕ → ((Pt → Val) → (α → ℝ) → Vec B → ℝ) → Prop
  | done (d T C : ℕ) (a : α) : QAlg d T C fun _ f ψ => ‖ψ‖ ^ 2 * f a
  | call (d T C : ℕ) (x : Pt) (k : Val → (Pt → Val) → (α → ℝ) → Vec B → ℝ) : (∀ y, QAlg d T C (k y)) →
      QAlg d T (C + 1) fun H => k (H x) H
  | coin (d T C : ℕ) {β : Type} (μ : Law β) (k : β → (Pt → Val) → (α → ℝ) → Vec B → ℝ) :
      (∀ b, QAlg d T C (k b)) → QAlg d T C fun H f ψ => μ.E fun b => k b H f ψ
  | query (d T C : ℕ) (Q : Qry B Pt Val) (k : (Pt → Val) → (α → ℝ) → Vec B → ℝ) : QAlg d T C k →
      QAlg (d + 1) (T + Q.s) C fun H f ψ => k H f (Q.U H ψ)
  | meas (d T C n : ℕ) (M : Fin n → Vec B →ₗ[ℂ] Vec B) (hM : ∀ v, ∑ i, ‖M i v‖ ^ 2 = ‖v‖ ^ 2)
      (k : Fin n → (Pt → Val) → (α → ℝ) → Vec B → ℝ) : (∀ i, QAlg d T C (k i)) →
      QAlg d T C fun H f ψ => ∑ i, k i H f (M i ψ)

/-- A straight-line extractor as a black box, for tables of law ν.  Ext F is the joint law of F's output and the extracted
value.  It keeps the law of the output, up to distance η.  If F flags only outputs accepted under H, then flag and failure
have chance at most ε. -/
def KSQ {Out Wit : Type} (ν : Law (Pt → Val)) (Acc : (Pt → Val) → Out → Prop)
    (R : Out → Wit → Prop) (out : α → Out) (ψ : Vec B)
    (Ext : ((Pt → Val) → (α → ℝ) → Vec B → ℝ) → Law (α × Wit)) (d T C : ℕ) (η ε : ℝ) : Prop :=
  ∀ F, QAlg d T C F →
    (∀ f : α → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) → |((Ext F).E fun r => f r.1) - ν.E fun H => F H f ψ| ≤ η) ∧
    ∀ flag : α → Prop, (∀ H, F H (fun a => if flag a ∧ ¬ Acc H (out a) then 1 else 0) ψ = 0) →
      ((Ext F).Pr fun r => flag r.1 ∧ ¬ R (out r.1) r.2) ≤ ε
end MaskedHiding
