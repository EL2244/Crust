-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldLearnerBridge
/-! Lemmas for the lower bound's one-try forger in the plain game: a law's sample space is nonempty, tryT has query depth at most q, and setf agreeing with the oracle on the cells read and on the stopping set leaves infoR and the stopping set unchanged. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]

lemma CellLearner.law_nonempty {Ω : Type} [Fintype Ω] (L : Law Ω) : Nonempty Ω := by
  by_contra h
  have := L.sum_one
  rw [not_nonempty_iff] at h
  simp at this

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}

lemma tryT_depthR (h : sc.Hyp pa) (sk' pk ρ) : (sc.tryT sk' pk ρ).Depth pa.q :=
  (Q.Depth.bind (fun _ => Q.Depth.traceK _ (h.bd.ver _ _ _)) (h.bd.sign _ _ _)).mono h.hq

lemma stop_setfR {B : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) (ω : (Om X Y M R0 R pa)) (g : X → Y)
    (hg : ∀ x ∈ (sc.dom ω fun _ => True) ∪ B ω, g x = ω.f x) :
    sc.infoR (ω.setf g) = sc.infoR ω ∧ ((sc.dom (ω.setf g) fun _ => True) = sc.dom ω fun _ => True) ∧
      B (ω.setf g) = B ω ∧ tabf g (B ω) = tabf ω.f (B ω) := by
  obtain ⟨a1, a2⟩ := sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)
  exact ⟨a1, a2, hB ω _ a1 fun x hx => hg x (mem_union_right _ hx),
    tabf_congr fun x hx => hg x (mem_union_right _ hx)⟩

end Scheme
end PlainSigFloors
