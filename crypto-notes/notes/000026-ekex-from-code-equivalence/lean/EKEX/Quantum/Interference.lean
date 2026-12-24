import EKEX.Quantum.SmallRegisters
import Shared.Quantum.Programs.Amplify

/-! # A control register in superposition

The filter and the Fourier sampler have one shape. They put a control register in superposition, act on the work register as it says,
transform the control again, and look at the part in which the work register is back at its start. -/

noncomputable section
namespace EKEX
open Matrix Complexity Shared.Quantum
open scoped Kronecker

theorem hasCirc_gate {α : Type} [Bits α] (op : Bool → Bool → Bool) {f g : α → Bool} (hf : IsProj f) (hg : IsProj g) :
    HasCirc (fun x => op (f x) (g x)) 16 :=
  ((HasCirc.table fun y : Bool × Bool => op y.1 y.2).comp_proj (hf.prodMk hg)).mono (by simp [len_prod, len_bool])

variable [Model] {X Y C W O : Type} [Register X] [Register Y] [Register C] [Register W] [Register O] {c c' g : ℝ} {s : ℕ}

/-- Computes a part of what a circuit reads, without copying the rest. -/
theorem reads_computed {V : Oracle → X × Y → Op W} (h : Reads g V) {f : C → Y} (hf : HasCirc f s) :
    Reads (g + 8 * s + 2 ^ 7 * len Y) fun H (x : X × C) => V H (x.1, f x.2) :=
  (Runs.rewire ((h.wire IsWiring.comm).uncurry.comap hf) ((IsWiring.comm.prod .refl).trans .assoc)
    ((IsWiring.comm.prod .refl).trans .assoc)).congr fun _ =>
      Matrix.ext fun y z => (ite_and _ _ _ _).symm.trans (if_congr (and_comm.trans (Prod.ext_iff (x := y.1) (y := z.1)).symm) rfl rfl)

theorem measures_fst {N : Oracle → X → O → Op W} : Measures g N → Measures g fun H (x : X × Y) => N H x.1
  | ⟨J, _, _, reads, h⟩ => ⟨J, _, _, reads.fst, fun H x => h H x.1⟩

theorem interference {A B : Op C} {V : Oracle → X × C → Op W} (hA : Runs c fun _ => A) (hV : Reads g V) (hB : Runs c' fun _ => B)
    (start : C) (w : W) : ∃ K : Oracle → X → Law (C × W), Gives (c + g + c') (len C + len W) K ∧
      ∀ H x e, (K H x).mass (e, w) = ‖∑ d, B e d * A d start * V H (x, d) w w‖ ^ 2 := by
  obtain ⟨K, gives, law⟩ := Gives.of_unitary
    (((hA.kronecker (runs_one (α := W))).reads.andThen hV.uncurry).andThen (hB.kronecker (runs_one (α := W))).reads) (start, w)
  refine ⟨K, gives.mono (by linarith) (by simp [len_prod]), fun H x e => ?_⟩
  rw [Law.mass_def, law, outcomeProb_single, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_one_mulVec, mulVec_ket]
  refine congrArg (‖·‖ ^ 2) (Finset.sum_congr rfl fun d _ => ?_)
  simp only [controlled_mulVec]
  simp [mulVec, dotProduct, Matrix.one_apply, mul_comm, mul_assoc, mul_left_comm]

end EKEX
