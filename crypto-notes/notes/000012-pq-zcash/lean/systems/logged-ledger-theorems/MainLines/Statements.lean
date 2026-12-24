import MainLines.Toy
import MainLines.Variants
import Extraction.SixRoundNode
import Extraction.NodeChecksLinear
/-!
# Main statements

M.space.PP is the product measure of the main extended run and all infinite tapes. Ev A is the event that A holds
for all long enough cuts of the tapes; MeanU f is the mean of the limit of f. Time is counted in draws.
-/
open Finset BigOperators Classical
namespace TapeTheorems.CompiledLine.MainStatementsModel
open Car Sys Space Main
variable {S : Sys} (M : Main S)

/-- The hypotheses on M. |Link| = 2^μ; N is N*; S.wb is w-bar. -/
structure Hyp (Q T : ℕ) (κ N : ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  hκ : M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) ≤ κ
  hN : ∀ H, #(M.Need H) ≤ N
  Z0 : 0 < N * S.wb
  work : M.Work T N
variable {Q T : ℕ} {κ N : ℝ}

/-- The main theorem; m, mN, mL bound the three maxima. -/
theorem main_theorem_form (ok : S.OK) {Ψ} (wt : S.Weights Ψ) (h : Hyp M Q T κ N) :
    (∀ m, S.Max (S.Λ T (1 + Ψ) (S.F + Ψ)) m → M.fail ≤
      κ + 1.5 * Q * T / Fintype.card S.Link + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) + Q * m) ∧
    (∀ mN, S.Max S.ΛN mN → M.TN ≤ Q * mN) ∧
    ∀ mL, S.Max S.ΛL mL → M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ≤ .ofReal (Q * mL) := by
  refine ⟨fun m hm => ?_, fun m hm => M.TN_le.trans (budget h.hQ (fun _ _ _ _ => (ΛNL0 _ _ _ _).1) hm),
    fun m hm => M.space.MeanU_le (fun _ _ => sum_nonneg fun _ _ => fillTime_nonneg _ _ _) fun n => (M.fill_cost ok n).trans
      (budget h.hQ (fun _ _ _ _ => (ΛNL0 _ _ _ _).2) hm)⟩
  linarith [M.fail_weights ok wt T.cast_nonneg h.Z0 h.work, M.not_open Q T h.hQ h.hT h.QT h.hκ, budget h.hQ (Λ0 ok T.cast_nonneg
    (P := 1 + Ψ) (G := S.F + Ψ) (fun _ _ _ => add_nonneg zero_le_one (wt.Ψ0 _ _ _)) fun _ _ _ => add_nonneg (F0 _ _ _) (wt.Ψ0 _ _ _)) hm]

/-- Non-vacuity: a node over a leaf. All hypotheses hold; with probability 1 an object is shown; on good runs a node
and a leaf are needed; the bound tends to 0 as |Link|, |K| and W grow. -/
theorem toy {K Lk : Type} [Field K] [Fintype K] [Fintype Lk] [Nonempty Lk] (h2 : (2 : K) = 0) {W : ℝ} (W0 : 0 < W)
    (x : K) (l0 : Lk) : (Toy.sys K Lk W).OK ∧ (Toy.sys K Lk W).Weights 0 ∧ Hyp (Toy.M W x l0) 5 5 0 5 ∧
    (Toy.M W x l0).law.P (fun H => (Toy.M W x l0).tops H ≠ []) = 1 ∧
    (∀ H, (Toy.M W x l0).tops H ≠ [] → (Toy.M W x l0).Open H → ∀ id, ∃ a ∈ (Toy.M W x l0).Need H, a.rc.id = id) ∧
    (Toy.M W x l0).fail ≤ 37.5 / Fintype.card Lk + 270 / Fintype.card K + 4705 / W := by
  have h : Hyp (Toy.M W x l0) 5 5 0 5 := ⟨Toy.hQ W x l0, le_rfl, Toy.hT W x l0, (Law.P_mono _ fun _ h => h.2 trivial).trans
    (Law.P_false _).le, fun H => by exact_mod_cast need_card _ (Toy.hQ W x l0) (cb := 1) (fun _ => le_rfl) H, by norm_num,
    Toy.work W x l0 W0⟩
  exact ⟨Toy.ok h2 W0, Toy.weights, h, (Toy.full W x l0).1, (Toy.full W x l0).2,
    ((main_theorem_form _ (Toy.ok h2 W0) Toy.weights h).1 _ (Toy.max W W0)).trans_eq (by push_cast; ring)⟩

/-- For every occurrence: each live slot of a fresh occurrence, in any object and under any cut, is a
needed item with the same first query, type, header and content. -/
theorem every_slot {H o p c R} (op : M.Open H) (pl : Placed (M.tops H) o p) (fr : S.Fresh (M.L H) o.rc)
    (hc : o.content c = some R) :
    ∃ a ∈ M.Need H, a.rc.q 0 = o.rc.q 0 ∧ a.rc.id = o.rc.id ∧ a.rc.hd = o.rc.hd ∧ a.c = c ∧ a.R = R := by
  obtain ⟨a, ha, q, rfl⟩ := M.need_all H op.1 op.2 o p c pl fr (by simp [hc])
  exact ⟨a, ha, q, (Rec.of_q q).1, Sum.inl.inj (Qry.step.inj q).2.2.1, rfl, (same_slot ha pl q hc).1⟩

open AllButCoins NodeRounds.Sys in
/-- One-slot soundness of the node. AllBut e P: P holds for all challenges but a share e; nesting is
round by round. The first round is the first-round bound of the multiplier. The rows W depend on (f, ρ1, g). -/
theorem node_one_slot_sound {F B K' K J I1 I2 A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B]
    [Algebra F K] [Algebra B K'] [Fintype K'] [Fintype K] [Fintype J] [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2]
    [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q]
    (S : TapeTheorems.NodeRounds.Sys F B K J (I1 × I2) A1 A2 T2 E σ Q) (h : S.OK) (r1 : 1 ≤ S.r) (f : I1 × I2 → S.Dom → B) :
    AllBut ((2 / Fintype.card K') ^ (S.r + 1) * (#S.Dom).choose (S.k + 2 * S.r + 1) / (S.Θ - S.r).choose (S.k + S.r))
      fun ρ1 : Fin (S.r + 1) → (I1 → K') × (I2 → K') => ∀ g, ∃ W, ∀ c Γ y, S.Sound f (psi ρ1) g W c Γ y :=
  (pinned h r1 f).mono fun _ p g => (sound h p g).imp fun _ w => w.1
alias six_has_leaf := Six.hasL
end TapeTheorems.CompiledLine.MainStatementsModel
