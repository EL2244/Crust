import ConstantDepthEncryption.Background.Circuits
import Shared.Probability.Basic

/-! # The rules for hybrid arguments -/

noncomputable section

namespace ConstantDepthEncryption.LookAlike

open Complexity

variable {X Y Ξ : Type} [Bits X] [Bits Y] {B : GateSet} {s s' d d' : ℕ} {ε ε' : ℝ} {μ ν ρ : Law X}

theorem of_close (h : Close ε μ ν) : LookAlike B s d ε μ ν := fun _ _ => h _

theorem nonneg (h : LookAlike B s d ε μ ν) : 0 ≤ ε := (abs_nonneg _).trans (h (fun _ => true) .wiring)

theorem symm (h : LookAlike B s d ε μ ν) : LookAlike B s d ε ν μ :=
  fun eve small => (abs_sub_comm _ _).trans_le (h eve small)

theorem trans (h : LookAlike B s d ε μ ν) (h' : LookAlike B s d ε' ν ρ) : LookAlike B s d (ε + ε') μ ρ :=
  fun eve small => (abs_sub_le ..).trans (add_le_add (h eve small) (h' eve small))

theorem mono (h : LookAlike B s d ε μ ν) (smaller : s' ≤ s) (shallower : d' ≤ d) (le : ε ≤ ε') : LookAlike B s' d' ε' μ ν :=
  fun eve small => (h eve (small.mono smaller shallower)).trans le

theorem weaken (h : LookAlike B s d ε μ ν) (le : ε ≤ ε') : LookAlike B s d ε' μ ν := h.mono le_rfl le_rfl le

/-- Coins that the two experiments share may be fixed. -/
theorem bind (coins : Law Ξ) {f g : Ξ → Law X} (h : ∀ ξ ∈ coins.support, LookAlike B s d ε (f ξ) (g ξ)) :
    LookAlike B s d ε (coins.bind f) (coins.bind g) := fun eve small => by
  rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub]
  exact (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun ξ mem => h ξ mem eve small)

/-- A reduction adds its size and its depth to those of the distinguisher. -/
theorem map {f : X → Y} (h : LookAlike B (s' + s) (d' + d) ε μ ν) (hf : HasCircuit B f s' d') :
    LookAlike B s d ε (μ.map f) (ν.map f) := fun _ small => h _ (small.comp hf)

/-- Rearranging bits and adding constants costs nothing. -/
theorem map_wiring (h : LookAlike B s d ε μ ν) (f : X → Y) (hf : IsProj f := by fun_prop) :
    LookAlike B s d ε (μ.map f) (ν.map f) := fun _ small => h _ (small.comp_wiring f hf)

end ConstantDepthEncryption.LookAlike
