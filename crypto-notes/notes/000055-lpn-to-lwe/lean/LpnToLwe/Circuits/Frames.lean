import LpnToLwe.Circuits.Reader
import Shared.Complexity.Math.F2

/-!
# Frames and branching

A *frame* for `(π, σ)` is the reader's encoding of the memory `σ`, multiplied by a condition `π`. Feeding a frame to a
copy of the reader splits it in two, according to any bit of the memory. This is *branching* (Lemma 8.9(a)).

A branching begins by copying the frame into gates whose checks never fail. The frame may have coefficients that depend
on public bits, and after it has been copied we are free to multiply by a public bit again.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {R X Y B : Type} [CommRing R] [DecidableEq B] {pub : Set (Y → F2)} {V V' : Submodule R (Y → R)}

/-! ## Copying a circuit -/

section Copy
variable (π : Y → Prop) (σ : Y → X)

/-- Evaluate a function at `σ y`, and multiply by the condition `π y`. -/
def guarded : (X → R) →ₗ[R] Y → R := LinearMap.mulLeft R (fun y => 𝟙[π y]) ∘ₗ LinearMap.funLeft R R σ

theorem guarded_apply (u : X → R) (y : Y) : guarded π σ u y = 𝟙[π y] * u (σ y) := rfl

theorem guarded_ind (w : X → Prop) : guarded π σ (fun x => (𝟙[w x] : R)) = fun y => 𝟙[π y ∧ w (σ y)] :=
  funext fun _ => (ind_and _ _).symm

open Classical in
/-- The gate `g` at the input `σ y`. It vanishes, together with its checks, where `π` is false. -/
def Gate.copy (g : Gate X) : Gate Y where
  wire y := π y ∧ g.wire (σ y)
  checks := g.checks
  fails y := if π y then g.fails (σ y) else ∅

variable {π σ} {U : Submodule R (X → R)} {gs : List (Gate X)}

theorem Gate.Fits.copy {g : Gate X} {h j : ℕ} (fits : g.Fits h j) : (g.copy π σ).Fits h j :=
  ⟨fits.1, fun y => by by_cases hy : π y <;> simp [Gate.copy, hy, fits.2]⟩

theorem extend_copy (h : U ≤ V.comap (guarded π σ)) :
    extend U gs ≤ (extend V (gs.map (.copy π σ))).comap (guarded π σ) :=
  extend_le.2 ⟨h.trans (Submodule.comap_mono le_extend), fun g hg => by
    rw [Submodule.mem_comap, guarded_ind]
    exact wire_mem_extend (g := g.copy π σ) (List.mem_map_of_mem hg)⟩

theorem IsCircuit.copy (circuit : IsCircuit ∅ U gs) (h : U ≤ V.comap (guarded π σ)) :
    IsCircuit pub V (gs.map (.copy π σ)) := by
  induction gs generalizing U V with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨fun i hi => le_withPublic ?_, ih circuit.2 (extend_copy (gs := [g]) h)⟩
    convert Submodule.mem_comap.1 (h (withPublic_empty.le (circuit.1 i hi))) using 1
    funext y
    by_cases hy : π y <;> simp [Gate.copy, guarded_apply, hy]

end Copy

open Classical in
/-- The number of gates that do not vanish at `y` together with their checks. -/
def activeCount (gs : List (Gate Y)) (y : Y) : ℕ := gs.countP fun g => g.Active y

namespace Reader
variable (ρ : Reader R B) {π π' : Y → Prop} {σ : Y → B → F2} {h j : ℕ}

/-! ## Frames -/

/-- The forms `V` contain a frame for `(π, σ)`. -/
def IsFrame (V : Submodule R (Y → R)) (π : Y → Prop) (σ : Y → B → F2) : Prop :=
  ∀ i, (fun y => 𝟙[π y ∧ ρ.input i (σ y)]) ∈ V

namespace IsFrame
variable {ρ}

theorem mono (frame : ρ.IsFrame V π σ) (le : V ≤ V') : ρ.IsFrame V' π σ := fun i => le (frame i)

theorem congr (frame : ρ.IsFrame V π σ) (h : ∀ y, π y ↔ π' y) : ρ.IsFrame V π' σ := by
  simpa only [IsFrame, h] using frame

theorem forms_le (frame : ρ.IsFrame V π σ) : forms R (Set.range ρ.input) ≤ V.comap (guarded π σ) :=
  LpnToLwe.forms_le.2 <| Set.forall_mem_range.2 fun i => by rw [Submodule.mem_comap, guarded_ind]; exact frame i

/-- By (Constant), a frame contains its condition. -/
theorem condition (frame : ρ.IsFrame V π σ) : (fun y => 𝟙[π y]) ∈ V := by
  convert Submodule.mem_comap.1 (frame.forms_le ρ.constant) using 1
  exact funext fun _ => (mul_one _).symm

/-- By (Writing), it costs nothing to overwrite a register whose old and new contents are constant where `π` holds. -/
theorem write (frame : ρ.IsFrame V π σ) (r : B) {new : Y → F2} {β β' : F2} (h : ∀ y, π y → σ y r = β ∧ new y = β') :
    ρ.IsFrame V π fun y => Function.update (σ y) r (new y) := fun i => by
  obtain ⟨u, form, value⟩ := ρ.writing i r β β'
  convert Submodule.mem_comap.1 (frame.forms_le form) using 1
  funext y
  by_cases hy : π y
  · simp [guarded_apply, hy, value _ (h y hy).1, (h y hy).2]
  · simp [guarded_apply, hy]

/-- A condition on a public bit goes into the coefficients. -/
theorem and_public (frame : ρ.IsFrame V π σ) (h : (fun y => 𝟙[π' y]) ∈ affineIn pub R) :
    ρ.IsFrame (withPublic pub V) (fun y => π y ∧ π' y) σ := fun i => by
  convert mul_mem_withPublic h (frame i) using 1
  funext y
  simp only [ind_and, Pi.mul_apply]
  ring

end IsFrame

/-! ## Branching -/

/-- The input wires, as gates with `h` checks that never fail. -/
def inputGates (h : ℕ) : List (Gate (B → F2)) := univ.toList.map fun i => ⟨ρ.input i, h, fun _ => ∅⟩

/-- The gates of one branching: a copy of every wire of the reader. -/
def branching (h : ℕ) (π : Y → Prop) (σ : Y → B → F2) : List (Gate Y) := (ρ.inputGates h ++ ρ.gates).map (.copy π σ)

theorem isFrame_inputGates : ρ.IsFrame (extend V ((ρ.inputGates h).map (.copy π σ))) π σ := fun i =>
  wire_mem_extend (g := Gate.copy π σ ⟨ρ.input i, h, fun _ => ∅⟩)
    (List.mem_map_of_mem (List.mem_map.2 ⟨i, by simp, rfl⟩))

theorem isCircuit_branching (frame : ρ.IsFrame (withPublic pub V) π σ) : IsCircuit pub V (ρ.branching h π σ) := by
  rw [branching, List.map_append, isCircuit_append]
  refine ⟨isCircuit_of_isChecked ?_, ρ.isCircuit.copy ρ.isFrame_inputGates.forms_le⟩
  simp only [inputGates, List.forall_mem_map]
  exact fun i _ _ _ => by simpa [Gate.copy] using frame i

/-- **Lemma 8.9(a).** By (Products), a branching gives a frame for each value of each register. -/
theorem isFrame_branching (r : B) (β : F2) :
    ρ.IsFrame (extend V (ρ.branching h π σ)) (fun y => π y ∧ σ y r = β) σ := fun i => by
  have product : (fun x => 𝟙[x r = β ∧ ρ.input i x]) ∈ extend (forms R (Set.range ρ.input)) ρ.gates := by
    rcases F2.eq_zero_or_one β with rfl | rfl
    · convert sub_mem (le_extend (mem_forms (Set.mem_range_self i))) (ρ.products i r) using 1
      funext x
      rcases F2.eq_zero_or_one (x r) with hx | hx <;> simp [hx]
    · exact ρ.products i r
  have := extend_copy (ρ.isFrame_inputGates (V := V) (h := h) (π := π) (σ := σ)).forms_le product
  simpa only [Submodule.mem_comap, guarded_ind, branching, List.map_append, extend_append, and_assoc] using this

theorem fits_branching (fits : ρ.Fits h j) : ∀ g ∈ ρ.branching h π σ, g.Fits h j := by
  simp only [branching, inputGates, List.forall_mem_map, List.forall_mem_append]
  exact ⟨fun _ _ => .copy ⟨le_rfl, by simp⟩, fun g hg => (fits g hg).copy⟩

@[simp] theorem length_branching : (ρ.branching h π σ).length = ρ.size := by simp [branching, inputGates, size]

theorem activeCount_branching (y : Y) [Decidable (π y)] :
    activeCount (ρ.branching h π σ) y ≤ if π y then ρ.size else 0 := by
  split_ifs with hy
  · exact List.countP_le_length.trans ρ.length_branching.le
  · refine (List.countP_eq_zero.2 (List.forall_mem_map.2 fun g _ => ?_)).le
    simp [Gate.Active, Gate.copy, hy]

theorem failures_branching (y : Y) [Decidable (π y)] :
    failures (ρ.branching h π σ) y = if π y then failures ρ.gates (σ y) else 0 := by
  split_ifs with hy <;> simp [failures, branching, inputGates, Gate.copy, Function.comp_def, hy]

end Reader
end LpnToLwe
