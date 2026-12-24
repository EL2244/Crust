import Bridges.ThreeXors.Descriptions
import Shared.Complexity.Circuit.Gates

/-! # Describing a circuit with a parameter

The companion paper (note 000023) states the hint problem for one universal map, which reads its parameter as the description of a
circuit. A description has a truth table for each pair of wires, and `Bridges.describe` makes one from a list of gates.

Here we describe a given circuit whose inputs include a parameter ρ. Each bit of ρ gets a constant gate of its own. Then
every bit of the description is a constant or a bit of ρ, so writing it down costs no gates. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Bridges

variable {ι κ R : Type} [Bits R] {L m r s t : ℕ}

/-- The description of a circuit with L inputs, s inner wires, and L output strings of L bits each. -/
abbrev Description (L s : ℕ) : Type := Str (4 * (L + s + L * L) ^ 2)

/-- The universal map evaluates the circuit with the description c on the hidden bits x. -/
def universalMap (s : ℕ) (c : Description L s) (x : Str L) (q : Fin L) : Str L := fun j =>
  ThreeXors.wire (L + s + L * L) c x (L + s + (q * L + j))

/-- A wire comes from the parameter, from another input, from a constant or from a gate. This is its new name when the r
bits of the parameter become the first r gates. -/
def renumberWire : (Fin r ⊕ ι) ⊕ F2 ⊕ Fin t → ι ⊕ F2 ⊕ Fin (r + t)
  | .inl (.inl j) => .inr (.inr (j.castAdd t))
  | .inl (.inr i) => .inl i
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr g) => .inr (.inr (g.natAdd r))

/-- The circuit C, with constant gates that set its parameter to ρ. -/
def withParameter (C : Gates (Fin r ⊕ ι) κ t) (ρ : Str r) : Gates ι κ (r + t) where
  op := Fin.append (fun j _ _ => ρ j) C.op
  left := Fin.append (fun _ => .inr (.inl 0)) fun g => renumberWire (C.left g)
  right := Fin.append (fun _ => .inr (.inl 0)) fun g => renumberWire (C.right g)
  out k := renumberWire (C.out k)

theorem run_withParameter (C : Gates (Fin r ⊕ ι) κ t) (ρ : Str r) (x : ι → F2) :
    (withParameter C ρ).run x = C.run (Sum.elim ρ x) := by
  have reads (w : Str t) (g : Fin t) :
      ∀ v, Gates.read x (Fin.append ρ w) (g.natAdd r) (renumberWire v) = Gates.read (Sum.elim ρ x) w g v := by
    have earlier (j : Fin r) : j.castAdd t < g.natAdd r := Nat.lt_add_right _ j.2
    rintro ((j | i) | b | g') <;> simp [Gates.read, renumberWire, earlier]
  have values : (withParameter C ρ).value x = Fin.append ρ (C.value (Sum.elim ρ x)) :=
    Gates.value_unique _ _ <| Fin.addCases (by simp [withParameter]) fun g => by
      simpa only [withParameter, Fin.append_right, reads] using C.value_eq (Sum.elim ρ x) g
  funext k
  rw [Gates.run_apply, Gates.run_apply, values]
  rcases wire : C.out k with (j | i) | b | g <;> simp [withParameter, wire, renumberWire]

/-- The tables of a constant gate only copy its bit, and those of the later gates do not depend on the parameter. -/
theorem isProj_describe_withParameter (C : Gates (Fin r ⊕ Fin L) (Fin m) t) :
    IsProj fun ρ => describe (withParameter C ρ) := by
  suffices ∀ g j v w, IsProj fun ρ => table (withParameter C ρ) g j v w from .pi fun _ => this _ _ _ _
  intro g j v w
  rcases lt_or_ge g r with early | late
  · have gate (ρ : Str r) : node (withParameter C ρ) g = _ := node_gate _ (Fin.castAdd t ⟨g, early⟩)
    simp only [table, gate]
    simp only [withParameter, Fin.append_left, chainStep]
    fun_prop
  · obtain ⟨gate, same⟩ : ∃ gate, ∀ ρ, node (withParameter C ρ) g = gate :=
      ⟨node (withParameter C 0) g, by simp [node, withParameter, List.ofFn_add, List.getElem?_append_right, late]⟩
    simp only [table, same]
    exact .const _

/-- **Every map with a parameter is a case of the universal map,** and its description takes no gates to write. -/
theorem exists_description {φ : R → Str L → Fin L → Str L} {T : ℕ} (pos : 0 < L) (size : HasCirc (Function.uncurry φ) T)
    (fits : len R + T ≤ s) : ∃ c : R → Description L s, IsProj c ∧ ∀ ρ, universalMap s (c ρ) = φ ρ := by
  obtain ⟨t, rfl⟩ : ∃ t, s = len R + t := ⟨s - len R, by omega⟩
  obtain ⟨C, computes⟩ := hasCirc_iff_gates.1 (size.mono (t := t) (by omega))
  -- Number the inputs and the outputs of the circuit.
  have number : Idx R ≃ Fin (len R) := Finite.equivFin _
  let string (ρ : R) : Str (len R) := fun j => bit (number.symm j) ρ
  obtain ⟨C', runs⟩ : ∃ C' : Gates (Fin (len R) ⊕ Fin L) (Fin (L * L)) t,
      ∀ ρ x k, C'.run (Sum.elim (string ρ) x) k = φ ρ x k.divNat k.modNat := by
    refine ⟨C.rename (Sum.map number Sigma.fst) fun k => ⟨k.divNat, k.modNat, ()⟩, fun ρ x k => ?_⟩
    refine (congrFun (C.run_rename ..) k).trans (.trans ?_ (congrFun (computes (ρ, x)) ⟨k.divNat, k.modNat, ()⟩))
    refine congrArg (C.run · _) (funext ?_)
    rintro (i | i)
    exacts [congrArg (bit · ρ) (number.symm_apply_apply i), rfl]
  refine ⟨fun ρ => describe (withParameter C' (string ρ)),
    (isProj_describe_withParameter C').comp (.pi fun _ => IsProj.id.bit _), fun ρ => funext₃ fun x q j => ?_⟩
  have output := wireOf_output (withParameter C' (string ρ)) x pos (q.mkDivMod j)
  rwa [run_withParameter, runs, Fin.divNat_mkDivMod, Fin.modNat_mkDivMod, Fin.coe_mkDivMod, mul_comm L q] at output

end OwnKey
