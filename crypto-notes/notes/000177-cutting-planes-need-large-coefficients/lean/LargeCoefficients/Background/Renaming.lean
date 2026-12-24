import LargeCoefficients.Definitions
import Shared.ProofSystems.Derivation.Basic
/-! # Renaming variables changes neither refutations nor circuits -/
namespace LargeCoefficients
open ProofSystems CuttingPlanes
variable {V W : Type} (e : V ≃ W)

def rename (Φ : CNF V) : CNF W := Φ.map fun C => C.map fun l => (e l.1, l.2)

def renameLine (I : Inequality V) : Inequality W := ⟨fun w => I.coeff (e.symm w), I.bound⟩

variable {Φ : CNF V} {lines : List (Inequality V)}

@[simp] theorem length_rename : (rename e Φ).length = Φ.length := List.length_map _

theorem rename_symm : rename e.symm (rename e Φ) = Φ := by simp [rename, Function.comp_def]

theorem widthAtMost_rename {k : ℕ} (h : Φ.WidthAtMost k) : (rename e Φ).WidthAtMost k := by
  simpa [rename, CNF.WidthAtMost] using h

theorem CoefficientsBelow.rename {B : ℝ} (h : CoefficientsBelow lines B) : CoefficientsBelow (lines.map (renameLine e)) B :=
  List.forall_mem_map.2 fun I hI _ => h I hI _

theorem CoefficientsBelow.mono {B B' : ℝ} (h : CoefficientsBelow lines B) (le : B ≤ B') : CoefficientsBelow lines B' :=
  fun I hI v => (h I hI v).trans_le le

theorem NumbersBelow.rename {B : ℝ} (h : NumbersBelow lines B) : NumbersBelow (lines.map (renameLine e)) B :=
  ⟨h.1.rename e, List.forall_mem_map.2 h.2⟩

theorem NumbersBelow.mono {B B' : ℝ} (h : NumbersBelow lines B) (le : B ≤ B') : NumbersBelow lines B' :=
  ⟨h.1.mono le, fun I hI => (h.2 I hI).trans_le le⟩

theorem MonotoneRealCircuit.rename {f : (V → Bool) → Bool} {wires} (h : MonotoneRealCircuit f wires) :
    MonotoneRealCircuit (fun x => f fun v => x (e v)) (wires.map fun g x => g fun v => x (e v)) := by
  refine ⟨h.1.map _ fun _ _ gate => ⟨_, ?_, List.Subset.refl _⟩, List.mem_map.2 ⟨_, h.2, rfl⟩⟩
  cases gate with
  | input i => exact .input (e i)
  | apply _ _ mono => exact .apply _ _ mono

variable [Fintype V] [Fintype W]

theorem holds_renameLine {I : Inequality V} {x : W → Bool} : (renameLine e I).Holds x ↔ I.Holds fun v => x (e v) := by
  simp [Inequality.Holds, renameLine, ← e.sum_comp]

variable [DecidableEq V] [DecidableEq W]

theorem axiom_rename {I : Inequality V} (h : Axiom Φ I) : Axiom (rename e Φ) (renameLine e I) := by
  cases h with
  | @clause C h =>
    have mem (w t) : (w, t) ∈ C.map (fun l => (e l.1, l.2)) ↔ (e.symm w, t) ∈ C :=
      List.mem_map.trans ⟨by rintro ⟨l, hl, ⟨⟩⟩; simpa, fun h => ⟨_, h, by simp⟩⟩
    have : renameLine e (ofClause C) = ofClause (C.map fun l => (e l.1, l.2)) := by
      simp only [renameLine, ofClause, mem, ← e.symm.sum_comp]
    exact this ▸ .clause (List.mem_map_of_mem h)
  | nonneg v => simpa only [renameLine, e.symm_apply_eq] using Axiom.nonneg (e v)
  | le_one v => simpa only [renameLine, e.symm_apply_eq] using Axiom.le_one (e v)

theorem refutation_rename (h : Refutation Φ lines) : Refutation (rename e Φ) (lines.map (renameLine e)) := by
  refine ⟨h.1.map _ fun _ _ rule => ⟨_, ?_, List.Subset.refl _⟩, List.mem_map.2 ⟨_, h.2, rfl⟩⟩
  cases rule with
  | given h => exact .given (axiom_rename e h)
  | add I J => exact .add (renameLine e I) (renameLine e J)
  | multiply I pos => exact .multiply (renameLine e I) pos
  | divide a b pos => exact .divide _ b pos

theorem semanticRefutation_rename (h : SemanticRefutation Φ lines) :
    SemanticRefutation (rename e Φ) (lines.map (renameLine e)) := by
  refine ⟨h.1.map _ fun _ _ rule => ⟨_, ?_, List.Subset.refl _⟩, List.mem_map.2 ⟨_, h.2, rfl⟩⟩
  cases rule with
  | given h => exact .given (axiom_rename e h)
  | implied h => exact .implied fun x => by simpa only [holds_renameLine] using h _

end LargeCoefficients
