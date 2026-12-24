import NodeHiding.FamilyUnlinkability
import NodeHiding.SatisfactionFacts
import NodeHiding.IopHiding
import NodeHiding.SeededDrawBounds
/-! The family bounds for nodes that prove with the typed prover, under ZSC. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Finite K] [Finite Z] [Field F] [CharP F 2] [Finite F] [Algebra K F]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256)

omit [Finite K] [Finite F] [CharP F 2] in
include S in
theorem words_card : Nat.card K = 2 ^ 64 := by simp [Nat.card_congr S.bits.toEquiv]

omit [Finite Z] in
theorem node_premises {e : ℕ} {N : NodeFormat K F Id Rt Pf Dt Z As e} (h : N.ZSC S) : (N.node S).Prem :=
  ⟨fun i c => ⟨iop_hid S _ (h.Z i c), fun _ _ => rfl, Nat.succ_pos _⟩, h.S', h.C⟩

section
variable {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S)
include hZ h
theorem fold_sat_uniform {st inp} (v : N.R.Valid st inp) :
    (∀ d, Sat S (N.circ st.1) (N.R.pub st inp d) (N.P.table st inp d)) ∧ (N.R.slots st.1 ≠ [] →
      KLle ((unif (Pads K F 8)).map fun d (i : Fin (N.R.n st.1)) => N.R.pt st inp d i) (unif _) δ) :=
  ⟨fold_valid h.S' h.C v, fun c => (fold_point_close (words_card S) hZ _ _ _ c).1⟩

theorem wi_node : let T := (N.node S).two
    (∃ D : Id × Rt → Law _, ∀ st inp, N.R.Valid st inp → KLle (T.one st inp) (D st) ((n0 + 1) * δ)) ∧
    (∀ (A : Adversary (Request N.R.Valid) _) (n Q : ℕ), 0 < Q →
      let g := fun b => stepG A (fun q => T.one q.1.1 (q.1.2 b)) (fun q => T.res q.1.1) 8 n Q
      adv (g false) (g true) ≤ ε Q ∧ ε Q < 2 ^ (-118.2 : ℝ) * √Q) ∧
    ∀ A : Adversary (Request N.R.Valid) _,
      adv (game A (T.step 8) 1 false) (game A (T.step 8) 1 true) < 2 ^ (-116.7 : ℝ) ∧
      adv (game A (T.step 8) (2 ^ 40) false) (game A (T.step 8) (2 ^ 40) true) < 2 ^ (-96.7 : ℝ) :=
  have s := fun A => wi_whole_steps (words_card S) hZ (Nat.card_fin _) _ (node_premises S h) A
  ⟨wi_step_law (words_card S) hZ (Nat.card_fin _) _ (node_premises S h),
    fun A n Q q => ⟨wi_capped_steps (words_card S) hZ (Nat.card_fin _) _ (node_premises S h) A 8 n Q,
      wi_figures.1 _ (Nat.cast_pos.mpr q)⟩,
    fun A => ⟨(s A 1).trans_lt (by simpa using wi_figures.2.1),
      (s A _).trans_lt (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact wi_figures.2.2.1)⟩⟩

theorem unlink_node {Req Ob Ans : Type} (A : Adversary Req Ans) (st : Req → Id × Rt)
    (op : Bool → Req → Op Ob (Inp Id Rt F Pf Dt)) (ok : ∀ b q, (op b q).Ok (N.R.Valid (st q)))
    (bad : Bool → Req → Law Ans) (rel) (n Q : ℕ) :
    let T := (N.node S).two
    let g := fun b => releases A (fun q => (op b q).run) (bad b) (fun q => T.one (st q)) (fun q => T.res (st q)) rel 8 n Q
    let P := fun b => (g b).Pr fun o => o.2.2 = true
    adv ((g false).map Prod.fst) ((g true).map Prod.fst) ≤ ε Q + P false + P true :=
  unlink_requests (words_card S) hZ (Nat.card_fin _) _ (node_premises S h) A st op ok bad rel 8 n Q
end

variable {Td Tau : Type} [Finite Td] [Nonempty Td] [Finite Tau] [Nonempty Tau] (Fn : Td → Tau)
  (N : Tau → NodeFormat K F Id Rt Pf (Dt × Option Td) Z As 8) (app : Tau → _)
  (hR : ∀ τ, (N τ).R.app = branch (app τ) Fn τ) (h : ∀ td, (N (Fn td)).ZSC S) (ids : Set Id)
include hZ hR h
/-- on true draws; see also sim_branch_range, sim_output_checks -/
theorem sim_branch (n Q : ℕ) : let N' := fun τ => (N τ).node S
    (∀ td base A, Bases (N (Fn td)).R ids base →
      adv (realG N' ids 8 n Q (Fn td) A) (simG Fn N' ids 8 n Q td base A) ≤ ε Q) ∧
    ∀ (mk : Td → Law (Option _)) (junk : Td → Law Bool) (A : ∀ τ, Adversary (Ask (N τ).R ids) _),
      (∀ td base, (mk td).w (some base) ≠ 0 → Bases (N (Fn td)).R ids base) →
      let B := fun τ => realG N' ids 8 n Q τ (A τ)
      adv ((unif Tau).bind B)
          ((unif Td).bind fun td => (mk td).bind fun o => o.elim (junk td) fun base => simG Fn N' ids 8 n Q td base (A _))
        ≤ prg Fn B + ε Q + ((unif Td).bind mk).w none :=
  ⟨fun td base A hb => sim_branch_steps (words_card S) hZ (Nat.card_fin _) Fn (fun τ => (N τ).node S) app hR ids 8 n Q td
      (node_premises S (h td)) base hb A,
    fun mk junk A hb => sim_branch_bases (words_card S) hZ (Nat.card_fin _) Fn (fun τ => (N τ).node S) app hR ids 8 n Q
      (fun td => node_premises S (h td)) mk hb junk A⟩
end NodeHiding.HidingResults
