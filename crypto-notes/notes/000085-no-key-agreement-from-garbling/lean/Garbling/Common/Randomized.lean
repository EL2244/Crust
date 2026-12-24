import Shared.Cryptography.Ideal.Basic
import Shared.Probability.Basic

/-! # Algorithms that toss their coins as they go -/

noncomputable section
namespace Garbling
open Cryptography Classical

/-- An algorithm with an oracle that may also draw a sample from any law. -/
inductive RandAlg (Q R α : Type) : Type 1
  | ret (a : α)
  | ask (q : Q) (k : R → RandAlg Q R α)
  | sample {ι : Type} (μ : Law ι) (k : ι → RandAlg Q R α)

namespace RandAlg
variable {Q R α β : Type}

@[simp] def run (O : Q → R) : RandAlg Q R α → Law α
  | ret a => .pure a
  | ask q k => (k (O q)).run O
  | sample μ k => μ.bind fun i => (k i).run O

@[simp] def CostsAtMost (cost : Q → ℕ) : RandAlg Q R α → ℕ → Prop
  | ret _, _ => True
  | ask q k, n => cost q ≤ n ∧ ∀ r, (k r).CostsAtMost cost (n - cost q)
  | sample μ k, n => ∀ i ∈ μ.support, (k i).CostsAtMost cost n

/-- Run a deterministic algorithm, and then go on with its output. -/
@[simp] def after : QueryAlg Q R α → (α → RandAlg Q R β) → RandAlg Q R β
  | .ret a, f => f a
  | .ask q k, f => ask q fun r => after (k r) f

@[simp] theorem run_after (O : Q → R) (A : QueryAlg Q R α) (f : α → RandAlg Q R β) :
    (after A f).run O = (f (A.run O)).run O := by
  induction A <;> simp [*]

variable {cost : Q → ℕ} {m n : ℕ}

theorem CostsAtMost.mono {A : RandAlg Q R α} (h : A.CostsAtMost cost m) (le : m ≤ n) : A.CostsAtMost cost n := by
  induction A generalizing m n with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
  | sample μ k ih => exact fun i hi => ih i (h i hi) le

theorem costsAtMost_after {A : QueryAlg Q R α} {f : α → RandAlg Q R β} (h : A.CostsAtMost cost m)
    (hf : ∀ a, (f a).CostsAtMost cost n) : (after A f).CostsAtMost cost (m + n) := by
  induction A generalizing m with
  | ret a => exact (hf a).mono (Nat.le_add_left _ _)
  | ask q k ih =>
    have := h.1
    exact ⟨by omega, fun r => (ih r (h.2 r)).mono (by omega)⟩

end RandAlg

variable {Q R : Type}

/-- Ask every query of a list, and return the answers as a function, which is `other` elsewhere. -/
def askAll (other : Q → R) : List Q → QueryAlg Q R (Q → R)
  | [] => .ret other
  | q :: l => .ask q fun r => (askAll other l).map fun f q' => if q' = q then r else f q'

theorem run_askAll (O other : Q → R) (l : List Q) (q : Q) :
    (askAll other l).run O q = if q ∈ l then O q else other q := by
  induction l with
  | nil => simp [askAll]
  | cons p l ih => by_cases h : q = p <;> simp [askAll, h, ih]

@[simp] theorem asked_askAll (O other : Q → R) (l : List Q) : (askAll other l).asked O = l := by
  induction l <;> simp [askAll, *]

theorem costsAtMost_askAll (cost : Q → ℕ) (other : Q → R) (l : List Q) :
    (askAll other l).CostsAtMost cost (l.map cost).sum := by
  induction l with
  | nil => trivial
  | cons q l ih => exact ⟨by simp, fun r => (ih.map _).mono (by simp)⟩

end Garbling
