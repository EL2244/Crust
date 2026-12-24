import Superlinear.Oracles.Computes
import Superlinear.Routing.Letters

/-! # Accepting if every position is filled (Sections 17.2 and 17.5)

A program for permuting must reject labels that are not a permutation. It is enough to deliver the words, and to accept
if every position has received one. So that a word can be told from an empty position, we send it in an *envelope*. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {ι α ω : Type} [Strings ω] {N v c s : ℕ}

/-- A word together with one bit 1, padded to `v` bits. -/
def envelope (v : ℕ) (X : ω) : Word v := recode (Word v) (true, X)

@[gate_rule] theorem hasCirc_envelope [Bits α] {f : α → ω} (h : HasCirc f s) :
    HasCirc (fun x => envelope v (f x)) s := by
  unfold envelope
  gates

theorem open_envelope (fits : len ω < v) (X : ω) : recode (Bool × ω) (envelope v X) = (true, X) :=
  recode_recode (by lengths; omega) _

theorem envelope_injective (fits : len ω < v) : Function.Injective (envelope v : ω → Word v) := fun X Y same =>
  congrArg Prod.snd ((open_envelope fits X).symm.trans (same ▸ open_envelope fits Y))

theorem envelope_ne_zero (fits : len ω < v) (X : ω) : envelope v X ≠ bin v 0 := fun same => by
  simpa [← same, open_envelope fits] using recode_zero_flag (α := ω) (v := v)

/-- Each position `i` has sent `word i` to the position `label i`, and the array `received` is the result. -/
structure FullDelivery (label : ι → ι) (word received : ι → Word v) : Prop where
  /-- A position stays empty unless some label names it. -/
  sound : ∀ p, received p ≠ bin v 0 → ∃ i, label i = p
  /-- If the labels are distinct, every word arrives. -/
  complete : Function.Injective label → ∀ i, received (label i) = word i

/-- An envelope has arrived at every position if and only if the labels are a permutation. -/
theorem FullDelivery.moves_eq [Finite ι] {label : ι → ι} {X : ι → ω} {received : ι → Word v}
    (h : FullDelivery label (fun i => envelope v (X i)) received) (fits : len ω < v) (Y : ι → ω) :
    moves label X Y = 𝟙[(fun p => envelope v (Y p)) = received] := by
  refine ind_congr ⟨fun ⟨bijective, moved⟩ => funext fun p => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := bijective.2 p
    rw [moved, h.complete bijective.1]
  · rintro rfl
    have bijective := Function.Surjective.bijective_of_finite fun p => h.sound p (envelope_ne_zero fits _)
    exact ⟨bijective, fun i => envelope_injective fits (h.complete bijective.1 i)⟩

/-- **A program that delivers envelopes permutes**, at the same cost and under the same promise `P`. -/
theorem ComputesOn.moves_of_delivery [Fintype ι] [Strings α] {P : α → Prop} {f : α → ι → Word v}
    (program : ComputesOn O N P f c) (label : α → ι → ι) (X : α → ι → ω) (fits : len ω < v)
    (delivers : ∀ x, P x → FullDelivery (label x) (fun i => envelope v (X x i)) (f x)) :
    ∃ F : α → (ι → ω) → ℝ, Runs O N F c ∧ ∀ x, P x → ∀ Y, F x Y = moves (label x) (X x) Y := by
  obtain ⟨F, runs, value⟩ := program
  have wrap : HasCirc (fun (Y : ι → ω) p => envelope v (Y p)) 0 := by gates
  exact ⟨_, runs.substitute Circ.id wrap (envelope_injective fits).comp_left,
    fun x promise Y => (value x promise _).trans ((delivers x promise).moves_eq fits Y).symm⟩

end Superlinear.Recursion
