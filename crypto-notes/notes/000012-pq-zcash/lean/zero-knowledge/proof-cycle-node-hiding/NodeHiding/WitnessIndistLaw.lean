import NodeHiding.RecordCloseIdeal
import NodeHiding.NodeBounds
/-! wi_step_law with the law of its proof. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Finite K] [Finite Z] [Field F] [CharP F 2] [Finite F] [Algebra K F]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256)
include hZ

/-- one proof: lawX is built from the sampler, for every x -/
theorem wi_proof_law {P : Circ F} (h : P.Z) (H : Hsh _ _ _ _ K Z 55 8) {x W} (s : Sat S P x W) :
    KLle ((unif _).map (prec (iop S P) H x W)) (lawX S P H x) (n0 * δ) :=
  delta_is (words_card S) hZ ▸ (lawX_dv S h s H).kl

/-- wi_step_law_node; law has no input among its arguments -/
theorem wi_step_law_node {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S) {st inp} (v : N.R.Valid st inp) :
    KLle ((N.node S).two.one st inp) (N.law S st) ((n0 + 1) * δ) := by
  have o : (N.node S).two.Ok N.R.L₁ (fun st p => (lawX S (N.circ st.1) (N.h st.1)
      (N.R.hdr st.1 st.2 (N.R.acc st.1 p))).map fun r => (N.R.acc st.1 p, r)) δ (n0 * δ) := by
    refine ⟨fun st i _ => delta_is (words_card S) hZ ▸ (N.R.pt_dv st i).kl, fun st i d v => DV.kl ?_⟩
    have := (wi_proof_law S hZ (h.Z _ v.1) (N.h st.1) ((fold_sat_uniform S hZ h v).1 d)).dv.map
      fun r => (N.R.acc st.1 (N.R.pt st i d), r)
    rw [Reproofs.map_map] at this
    exact this
  exact ((o.one v).mono (le_of_eq (by ring))).kl
end NodeHiding.HidingResults
