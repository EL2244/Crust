import LossyFunctions.Hybrids.Tactic
import Shared.Cryptography.Efficient
import LossyFunctions.Hybrids.Instances

/-!
# An efficient algorithm has small circuits
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

variable [Regime] {s : Scale}

@[small_rule] theorem Poly.codeLength_nat {m : Index → ℕ} (h : Poly s m) : Poly s fun i => codeLength (m i) := by
  simpa only [codeLength_eq] using h.size_nat

@[small_rule] theorem Poly.codeLength_pair {α β : Type} [Coded α] [Coded β] {a : Index → α} {b : Index → β}
    (ha : Poly s fun i => codeLength (a i)) (hb : Poly s fun i => codeLength (b i)) :
    Poly s fun i => codeLength (a i, b i) := by
  simp only [codeLength_eq] at *
  exact ha.size_node hb

variable {α : Type} [Coded α]

theorem Poly.of_ptime {f : α → ℕ} (h : PTime enc f) (a : Index → α) (ha : Poly s fun i => codeLength (a i)) :
    Poly s fun i => f (a i) := .of_pbound h.pbound a (by simpa only [codeLength_eq] using ha)

theorem Small.of_efficient {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
    [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Y a} (h : Efficient f) (hX : PSpace enc X) (hY : PSpace enc Y)
    (a : Index → α) (ha : Poly s fun i => codeLength (a i)) : Small s fun i => f (a i) :=
  .of_ptime (efficient_iff.1 h) hX hY a (by simpa only [codeLength_eq] using ha)

end LossyFunctions
