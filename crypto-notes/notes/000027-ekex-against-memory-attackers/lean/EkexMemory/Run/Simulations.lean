import EkexMemory.Run.Gated
import EkexMemory.Run.Circuits

/-! # The simulations of the final phase have small circuits -/

noncomputable section
namespace EkexMemory.Parameters
open Matrix EKEX EKEX.Run Schedule
set_option synthInstance.maxSize 2048
variable {P : Parameters} (valid : P.Valid)
include valid

/-- The simulation for Bob's last mask. -/
theorem Valid.cheap_answer (past z M) (w : Fin (P.n P.last) → Bool) :
    Cheap fun C : Code 53 (P.schedule.Coord P.last) × Code 53 (P.schedule.Coord P.last) =>
      (P.schedule.withBody P.last past (C.1, z)).map fun stage => (stage, push (onValue M) C.2, w) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [withBody]

/-- The simulation for Alice's last mask. -/
theorem Valid.cheap_extended (stage : P.schedule.Stage P.last 53) (a) (w : Fin (P.n P.last) → Bool) :
    Cheap fun C : Code 53 (P.schedule.Coord P.last) × Code 53 (P.schedule.Coord P.last) =>
      (extended a C.2.dual).map fun X => ((stage, C.1, w), X) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

theorem Valid.cheap_finalCode (a w) : Cheap fun t : P.Answered => (finalCode a w t.2).map fun X => (t, X) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

theorem Valid.cheap_realCodes (s : Story P.last) (w) : Cheap fun stage => realCodes s w stage := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [realCodes]

theorem Valid.cheap_idealCodes : Cheap fun stage => idealCodes (P := P) stage := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

/-- One sample, from a syndrome and the noise under both cosets. -/
theorem Valid.cheap_sample (μ : Fin 4 → 𝔽) (u) :
    Cheap fun x : Commitment 53 (Twelve (P.n P.last)) × (Bool → (Fin (P.n P.last) → Bool) × 𝔽) =>
      Law.pure (((x.1.code, fun j => (x.2 j).1), μ, echelon x.1.code *ᵥ (x.1.syndrome + u), fun j => (x.2 j).2) :
        P.Base × Sample (P.n P.last)) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

/-- A run with a given sample in place `i`. -/
theorem Valid.cheap_among (E : P.Setting) (s) (c : Fin P.samples → P.SampleCoins) (i) :
    Cheap fun x : P.Base × Sample (P.n P.last) =>
      .pure (E.gate s x.1 fun k => if k = i then x.2 else opened x.1.1 x.1.2 (c k).1 (c k).2) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [Setting.gate, opened]

/-- A run with given codes. -/
theorem Valid.cheap_gate (E : P.Setting) (w) (c : Fin P.samples → P.SampleCoins) :
    Cheap fun t : P.Answered × Code 53 (Twelve (P.n P.last)) => .pure (E.gate t.1 (t.2, w) fun i => opened t.2 w (c i).1 (c i).2) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [Setting.gate, opened]

end EkexMemory.Parameters
