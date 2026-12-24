import ShallowCiphers.Definitions.Oracle
import Shared.Cryptography.ExtraGates.Rules

/-! # Building circuits and formulas with oracle gates

The library has the rules for putting such circuits together. -/

namespace ShallowCiphers.Oracle
open Complexity Cryptography

variable {O : Oracle} {α β : Type} [Bits α] [Bits β] {s t n : ℕ}

/-- One query. -/
theorem HasCirc.ask (l : ℕ) : O.HasCirc (O.ask l) (l + 1) :=
  ⟨0 + (1 + l), by omega, _, AddGatesWith.start.extra 1 l (O.ask l) (fun i (x : Str l) => x i) 0 ⟨rfl, rfl⟩
    fun i => IsProj.apply (δ := fun _ => F2) i (), fun _ => .inl (by simp)⟩

/-- A computation in n steps. -/
theorem HasCirc.iterate {state : ℕ → α → β} {step : ℕ → α × β → β} (start : O.HasCirc (state 0) t)
    (steps : ∀ i < n, O.HasCirc (step i) s) (next : ∀ i < n, ∀ x, state (i + 1) x = step i (x, state i x)) :
    O.HasCirc (state n) (t + n * s) := by
  induction n with
  | zero => exact start.mono (by omega)
  | succ n ih =>
    have before := ih (fun i _ => steps i (by omega)) fun i _ => next i (by omega)
    exact ((before.share (steps n (by omega))).congr (next n (by omega))).mono (by rw [Nat.succ_mul]; omega)

namespace HasDepth
variable {f g : α → F2} {d e : ℕ}

theorem congr (h : O.HasDepth f d) (same : ∀ x, g x = f x) : O.HasDepth g d := by rwa [funext same]

theorem mono (h : O.HasDepth f d) (le : d ≤ e) : O.HasDepth f e := by
  induction h generalizing e with
  | leaf wire => exact .leaf wire
  | gate op _ _ left right =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    exact .gate op (left (by omega)) (right (by omega))
  | @query l _ _ _ ih =>
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + (l.log2 + 1) := ⟨e - (l.log2 + 1), by omega⟩
    exact .query fun i => ih i (by omega)

end HasDepth
end ShallowCiphers.Oracle
