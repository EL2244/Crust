import RandomizedEncodings.Calls.Depth
import Shared.Complexity.Boolean.GateSets
import Shared.Complexity.Circuit.Bool

/-! # From depth over `F₂` to the circuits of the statements -/

noncomputable section

namespace RandomizedEncodings

open Complexity

variable {ι κ μ : Type} {s s' d d' : ℕ}

section Bounds
variable [Fintype ι] [Fintype κ] {F : (ι → Bool) → κ → Bool} {d d' : ℝ}

theorem HasSizeDepth.relax (h : HasSizeDepth F s d) (hs : s ≤ s') (hd : d ≤ d') : HasSizeDepth F s' d' :=
  ⟨h.1.trans hs, h.2.1.trans hs, h.2.2.mono hs (Nat.floor_le_floor hd)⟩

theorem HasSizeDepth.hasSize (h : HasSizeDepth F s d) : HasSize F s := ⟨h.1, h.2.1, h.2.2.size⟩

theorem HasSize.relax (h : HasSize F s) (hs : s ≤ s') : HasSize F s' := ⟨h.1.trans hs, h.2.1.trans hs, h.2.2.mono hs⟩

end Bounds

/-- The elements of `F₂` as truth values. -/
@[simps] def boolEquiv : F2 ≃ Bool := ⟨F2.toBool, F2.ofBool, F2.ofBool_toBool, F2.toBool_ofBool⟩

/-- A quantity of depth `d` in the input bits has a circuit of depth `d` and size below `2 ^ d`. -/
theorem HasDepth.inSizeDepth {f : (ι → Bool) → F2} (h : HasDepth (Set.range fun i x => F2.ofBool (x i)) d f) :
    InSizeDepth .binary (fun x => F2.toBool (f x)) (2 ^ d - 1) d := by
  induction h with
  | input hf =>
    obtain ⟨i, rfl⟩ := hf
    exact (InSizeDepth.input i).congr (by simp)
  | const c => exact .const _
  | @gate d _ _ op _ _ hf hg =>
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    exact ((InSizeDepth.op (fun a b => F2.toBool (op (F2.ofBool a) (F2.ofBool b))) hf hg).congr (by simp)).mono
      (by omega) le_rfl

/-- The map `F` over `F₂` has a circuit of `s` gates and depth `d`. -/
def HasCircuit (F : (ι → F2) → κ → F2) (s d : ℕ) : Prop :=
  MapInSizeDepth .binary (fun x j => F2.toBool (F (fun i => F2.ofBool (x i)) j)) s d

theorem HasCircuit.mono {F : (ι → F2) → κ → F2} (h : HasCircuit F s d) (hs : s ≤ s') (hd : d ≤ d') :
    HasCircuit F s' d' := MapInSizeDepth.mono h hs hd

theorem HasCircuit.comp {F : (ι → F2) → κ → F2} {G : (κ → F2) → μ → F2} (hG : HasCircuit G s' d')
    (hF : HasCircuit F s d) : HasCircuit (fun x => G (F x)) (s + s') (d + d') :=
  (MapInSizeDepth.comp hG hF).congr (by simp)

theorem HasMapDepth.hasCircuit [Fintype κ] {F : (ι → F2) → κ → F2} (h : HasMapDepth F d) :
    HasCircuit F (Fintype.card κ * (2 ^ d - 1)) d :=
  MapInSizeDepth.pi fun j => HasDepth.inSizeDepth <|
    (h.apply (e := 0) (S := Set.range fun i (x : ι → Bool) => F2.ofBool (x i)) (a := fun x i => F2.ofBool (x i))
      (fun i => .input ⟨i, rfl⟩) j).mono (by omega)

end RandomizedEncodings
