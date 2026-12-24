import BlockCiphers.Standard.Translation.Foundations
import Foundations.Circuit.ClassW
import Mod2Mod3.Definitions

/-! # Layered functions

The papers that we quote write `InW f r B K` for "f is (r, B, K)-layered", and allow f to have many output bits. -/

namespace Mod2Mod3
open Pke BlockCiphers.Standard

variable {α : Type}

/-- f is (r, n^c, n^(1/12))-layered. -/
def InClass {β : Type} [Bits α] [Bits β] (f : α → β) (r c n : ℕ) : Prop := InW f r (n ^ c) ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊

/-- A function that is layered in the sense of the statements is so in the sense of these papers. -/
theorem Layered.inW [Bits α] [Complexity.Bits α] [SameBits α] {f : α → F2} {r B K : ℕ} (h : Layered f r B K) : InW f r B K := by
  obtain ⟨W, wires, output⟩ := h
  have affine {W : Set (α → F2)} : Submodule.span F2 W ≤ affSpan W := Submodule.span_le.2 subset_affSpan
  have same : inputs α = Complexity.inputs α := congrArg (· ∪ _) SameBits.range_eq
  refine ⟨W, ?_, fun _ => affine output⟩
  clear output
  induction wires with
  | start => exact same ▸ .start
  | layer gate arg _ below lower => exact lower.layer _ fun i => ⟨arg i, gate i, fun j => affine (below i j), fun _ => rfl⟩

/-- The converse. -/
theorem Layered.of_inW [Bits α] [Complexity.Bits α] [SameBits α] {f : α → F2} {r B K : ℕ} (h : InW f r B K) : Layered f r B K := by
  obtain ⟨W, wires, output⟩ := h
  have linear {W : Set (α → F2)} (one : 1 ∈ W) : affSpan W = Submodule.span F2 W := by rw [affSpan, Set.insert_eq_of_mem one]
  suffices both : LayeredWires B K r W ∧ 1 ∈ W from ⟨W, both.1, (linear both.2).le (output ())⟩
  clear output
  induction wires with
  | start => exact ⟨by rw [inputs, SameBits.range_eq]; exact .start, .inr ⟨1, rfl⟩⟩
  | layer g _ gates lower =>
    choose arg gate below value using gates
    obtain rfl := funext₂ value
    exact ⟨lower.1.layer gate arg fun i j => (linear lower.2).le (below i j), .inl lower.2⟩

end Mod2Mod3
