-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldForgerParameters
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
section
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par} {p : ℕ}

lemma fin_hyp (h : Num pa p) (hb : sc.Bounds pa.Q0 pa.qS pa.v) (hq : pa.qS + pa.v ≤ pa.q) :
    sc.Hyp pa := by
  have p0 := h.p0
  have c2 := h.c2pos
  have m0 := h.m0
  refine ⟨hb, hq, by exact_mod_cast h.v1, by exact_mod_cast h.k1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h.k16.trans ((h.pw (by norm_num)).trans h.m13)
  · have : (0 : ℝ) < pa.S := by rw [h.S]; positivity
    exact_mod_cast this
  · have : (0 : ℝ) < pa.N := by rw [h.N]; positivity
    exact_mod_cast this
  · rw [h.eL]; positivity
  · rw [h.e2]; positivity
  · rw [h.e3]; positivity
  · rw [h.dl]; positivity
  · rw [h.dl, div_le_one (by positivity)]; exact one_le_pow₀ h.p1
  · rw [h.bb]; exact one_le_pow₀ h.p1
  · rw [h.L]; positivity
end Scheme
end
end PlainSigFloors
