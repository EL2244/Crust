import EKEX.Run.Gated
import EKEX.Run.Model
import EKEX.Run.PlanCircuits

/-! # The simulations of the final phase have small circuits -/

noncomputable section
namespace EKEX.Parameters
open Matrix Run Schedule
variable {P : Parameters} (valid : P.Valid)
include valid

theorem Valid.cheap_finalCode (b w) :
    Cheap fun s : P.schedule.Stage P.last 37 => (finalCode b (signsOf s.2.2) w s.2.1).map (s, ·) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

theorem Valid.cheap_beside (X : Code 37 (Final (P.n P.last))) : Cheap fun s : P.schedule.Stage P.last 37 => .pure (s, X) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap

theorem Valid.cheap_extended (b past z) : Cheap fun C : Code 37 (P.schedule.Coord P.last) × Code 37 (P.schedule.Coord P.last) =>
    (extended b C.2.dual).bind fun X => (P.schedule.withBody P.last past (C.1, z)).map (·, X) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [withBody]

theorem Valid.cheap_sample (b) :
    Cheap fun x : Commitment 37 (P.schedule.Coord P.last) × (Bool → (Fin (P.n P.last) → Bool) × F) =>
      (extended b x.1.code).bind fun X => law fun μ =>
        (((X, fun j => (x.2 j).1), echelon X *ᵥ arrange b μ x.1.syndrome, fun j => (x.2 j).2) : P.Base × Sample _) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [arrange_eq]

theorem Valid.cheap_among (E : P.Setting) (s) (c : Fin P.samples → P.SampleCoins) (i) :
    Cheap fun x : P.Base × Sample (P.n P.last) => .pure (E.gate s x.1 fun k => if k = i then x.2 else opened x.1 (c k)) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [Setting.gate, opened]

theorem Valid.cheap_gate (E : P.Setting) (w) (c : Fin P.samples → P.SampleCoins) :
    Cheap fun t : P.schedule.Stage P.last 37 × Code 37 (Final (P.n P.last)) =>
      .pure (E.gate t.1 (t.2, w) fun i => opened (t.2, w) (c i)) := by
  obtain ⟨sized, _, _, _, _, _, _⟩ := valid.final_sizes
  cheap [Setting.gate, opened]

end EKEX.Parameters
