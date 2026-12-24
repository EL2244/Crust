import SumsOfProducts.Formulas
import Shared.Complexity.Definitions.Circuit

/-! # A circuit unfolds into a formula of the same depth -/

namespace SumsOfProducts

open Complexity

variable {X : Type} {D : ℕ}

/-- A function on `Bool`, read as a function on bits. -/
def onBits (f : (X → Bool) → Bool) : BoolFun X := fun x => if f (fun i => x i = 1) then 1 else 0

theorem onBits_gate_mem {k : ℕ} (binary : k ≤ 2) (op : (Fin k → Bool) → Bool) {arg : Fin k → (X → Bool) → Bool}
    (h : ∀ a, onBits (arg a) ∈ ofDepth D) : (onBits fun x => op fun a => arg a x) ∈ ofDepth (D + 1) := by
  have padded (i : ℕ) : ∃ g ∈ ofDepth D, ∀ a : Fin k, a.val = i → g = onBits (arg a) := by
    by_cases hi : i < k
    · exact ⟨_, h ⟨i, hi⟩, by rintro a rfl; rfl⟩
    · exact ⟨_, const_mem_ofDepth 0, fun a eq => absurd (eq ▸ a.2) hi⟩
  obtain ⟨f, hf, first⟩ := padded 0
  obtain ⟨g, hg, second⟩ := padded 1
  have read (x : X → 𝔽₂) (a : Fin k) : decide ((if a.val = 0 then f x else g x) = 1) = arg a fun i => x i = 1 := by
    have eq : (if a.val = 0 then f x else g x) = onBits (arg a) x := by
      split_ifs with zero
      exacts [congrFun (first a zero) x, congrFun (second a (by omega)) x]
    rw [eq, onBits]
    cases arg a fun i => x i = 1 <;> decide
  have mem := gate_mem_ofDepth (fun b b' => if op (fun a => (if a.val = 0 then b else b') = 1) then 1 else 0) hf hg
  simp only [read] at mem
  exact mem

theorem onBits_mem_ofDepth {f : (X → Bool) → Bool} {s : ℕ} (h : InSizeDepth .binary f s D) : onBits f ∈ ofDepth D := by
  obtain ⟨C, binary, -, ⟨level, lower⟩, computes⟩ := h
  let wire : Source X C.size → (X → Bool) → Bool
    | .input i, x => x i
    | .const b, _ => b
    | .gate j, x => C.value x j
  have leaves (d : ℕ) (w) (h : ∀ j, w = .gate j → onBits (wire w) ∈ ofDepth d) : onBits (wire w) ∈ ofDepth d := by
    obtain i | b | j := w
    · have same : ∀ b : 𝔽₂, b = if decide (b = 1) then 1 else 0 := by decide
      exact ⟨.var i, d.zero_le, funext fun x => same (x i)⟩
    · exact const_mem_ofDepth (if b then 1 else 0)
    · exact h j rfl
  have unfolded (d : ℕ) : ∀ w, (∀ j, w = .gate j → (level j).val < d) → onBits (wire w) ∈ ofDepth d := by
    induction d with
    | zero => exact fun w low => leaves 0 w fun j eq => absurd (low j eq) (Nat.not_lt_zero _)
    | succ d ih =>
      refine fun w low => leaves _ w fun j eq => ?_
      have value : wire w = fun x => (C.gate j).fn fun a => wire (C.arg j a) x := funext fun x => by
        rw [eq]
        show C.value x j = _
        rw [Circuit.value]
        refine congrArg _ (funext fun a => ?_)
        split <;> rename_i source <;> rw [source]
      rw [value]
      exact onBits_gate_mem (binary j) _ fun a => ih _ fun i source =>
        Nat.lt_of_lt_of_le (lower j a i source) (Nat.le_of_lt_succ (low j eq))
  have output : f = wire (C.out ()) := funext fun x => by
    rw [← congrFun (congrFun computes x) (), Circuit.eval]
    cases C.out () <;> rfl
  exact output ▸ unfolded D _ fun j _ => (level j).2

end SumsOfProducts
