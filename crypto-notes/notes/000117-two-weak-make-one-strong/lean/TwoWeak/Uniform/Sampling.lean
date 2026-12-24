import TwoWeak.Definitions.Groups
import Shared.Complexity.PolyTime
import Shared.Complexity.PolyTime.Search.Numbering
import Shared.Cryptography.Efficient
import Shared.Probability.Fourier.Definitions

/-! # What a classical machine can draw exactly from fair coins -/

noncomputable section
namespace TwoWeak.Uniform
open Complexity Cryptography Function
variable {α : Type} {e : α → Tree} {m : α → ℕ} {Y : α → Type} [∀ a, Coded (Y a)]

/-- A machine can draw a uniform number from a range that is as long as needed, if the length is a power of two. -/
theorem exists_psample_range (hm : PBound e m) :
    ∃ L : α → ℕ, PTime e L ∧ (∀ a, m a ≤ L a) ∧ PSample e fun a => unif (Fin (L a + 1)) := by
  obtain ⟨b, hb, le⟩ := hm.exists_ptime
  have small : PBound e fun a => 2 ^ ((b a).log2 + 1) :=
    (hb.pbound.two_pow_of_le_log 1 fun _ => (Nat.one_mul _).ge).mul (.const 2)
  have hL : PTime e fun a => 2 ^ ((b a).log2 + 1) - 1 := by ptime
  have range : Listed e fun a => Fin (2 ^ ((b a).log2 + 1) - 1 + 1) := by ptime
  obtain ⟨number, hnumber⟩ := (Listed.cube (by ptime) small).exists_equiv range fun a => by
    simp [Nat.sub_add_cancel Nat.one_le_two_pow]
  exact ⟨_, hL, fun a => (le a).trans (Nat.le_sub_one_of_lt Nat.lt_log2_self),
    _, fun a => number a, by ptime, hnumber.unlam, fun a => (law_bijective (number a).bijective).symm⟩

/-- The coins of a sampler may be taken to be a block of Booleans. -/
theorem exists_sampler {ν : ∀ a, Law (Y a)} (h : PSample e ν) : ∃ (c : α → ℕ) (sample : ∀ a, Block (c a) → Y a),
    PTime e c ∧ PTime (ext e fun a => Block (c a)) (fun x => sample x.1 x.2) ∧ ∀ a, ν a = law (sample a) := by
  obtain ⟨c, g, hc, hg, same⟩ := h
  exact ⟨c, fun a r => g a fun i => if r i then 1 else 0, hc, by ptime,
    fun a => (same a).trans (law_equiv (.piCongrRight fun _ => BitType.toBool.symm) (g a)).symm⟩

end TwoWeak.Uniform
