import FeeChannel.ChannelWitness
import FeeChannel.BuildAnswers
/-! Non-vacuity of evid_some, lead_how and build_answers on the tale: the last baton's evidence is rebuilt, and a fourth, thin, payment is built. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def heldF := fb.found kF.o kF.P (HS kF) (au 1) (vr 1) (rows taleF.ch) []
def qF := (taleF.lg.headD (tale.2.1, [])).1
def xF := qF.cells.getLast?.getD ⟨[], [], 0, 0, 0, 0, false, none⟩
def more2 := devC (NS kF).sc (au 1) qF ++ heldF.flatMap (HN.calls (NS kF).sc 2)
def t2 : BT Nat := eval% BT.of kF (calls kF more2 taleF.toScn)
/-- qF, read off any scene that equals the tale -/
def qOf (s : Sc) (_ : taleF = s) := (s.lg.headD (tale.2.1, [])).1
theorem qF_eq {s} (h : taleF = s) : qF = qOf s h := by subst h; rfl
theorem evid_ex (g) : ∃ b ∈ bodies taleF.ch, b.As.length = 2 ∧ (fb.evid kF.o kF.P (HS kF) (au 1) (vr 1) heldF b g).isSome = true := by
  obtain ⟨c, Z, zb, H, _⟩ := (bare_ex taleF_bare more2).of_nc (BT.nc (t := t2) (by rw [more2, qF_eq taleF_eq]; tale_decide [heldF]))
  have k : (∃ b ∈ bodies taleF.ch, qF.hd = b.toHd ∧ b.As.length = 2 ∧ b.x.toNat < 2) ∧ (sign kF.o kF.P byWord (fun _ _ => true) (au 1) qF).isSome = true ∧ qF.tau = none ∧
      ((fb.prs qF.hd).any fun m => (fb.mine kF.o (vr 1) qF.hd m).2.2.2 == rest kF.o kF.P (au 1) qF) = true ∧
      (∀ y ∈ heldF, y.1.au = au 1 ∧ y.2.pk = y.1.pk kF.o kF.P) ∧ (∀ n ∈ qF.acts true, n ∈ heldF.map (·.2)) ∧
      (qF.lo = 0 ∧ qF.cells.length = qF.hd.As.length) ∧ qF.cells.getLast? = some xF ∧
      qF.hd.A kF.o = (xF.link kF.o kF.P (au 1) 0 (.ofNat qF.cells.length)).cell (val kF.o) kF.P ∧ xF.z = fb.coin kF.o (vr 1) (rest kF.o kF.P (au 1) qF) 0 ∧ xF.blinds.length = kF.P.C ∧
      (∀ i < kF.P.C, xF.acts[i]?.any (·.sp) = false → xF.blinds[i]? = some (fb.coin kF.o (vr 1) (rest kF.o kF.P (au 1) qF) (i + 1))) ∧ ∀ a ∈ xF.acts, a.vr = none := by
    rw [xF, qF_eq taleF_eq]; tale_decide [heldF]
  obtain ⟨⟨b, mb, hd, l, j⟩, sg, t, pm, hs, ha, k1, k2, k3, k4, k5, k6, k7⟩ := k
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ mb)
  have sb := append_subset.1 (show more2 ⊆ calls kF more2 taleF.toScn from fun _ m => mem_append_left _ (mem_append_right _ m))
  obtain ⟨_, sg⟩ := Option.isSome_iff_exists.1 sg
  obtain ⟨m, pm, er⟩ := (Option.any_eq_true ..).1 pm
  have dv := (c.sign (N := NS kF) sg sb.1).2.2
  rw [t] at dv
  obtain ⟨e, u, _⟩ := evid_some c (H.body z mz).1 dv hd ⟨k1, k2, k3, k4, k5, k6, k7⟩ pm (beq_iff_eq.1 er) j
    (fun y m => ⟨(hs y m).1, (hs y m).2, fun _ q => sb.2 (mem_flatMap.2 ⟨y, m, q⟩)⟩) (fun n m => let ⟨y, a, b⟩ := mem_map.1 (ha n m); ⟨y.1, b ▸ a⟩) g
  exact ⟨_, mb, l, u ▸ rfl⟩
def rF := taleF.ask 5 9 [1] 2 81
theorem build_ex : (∀ y ∈ rF.2, y.how.isRight = true) ∧ ∃ p, fb.build kF.o kF.P box .ofNat (fun _ => true) (au 1) (vr 1) taleF.x rF = some p ∧
    (fb.chkS kF.o kF.P rF.2 (au 1) (vr 1) p.q).isSome = true := by
  have k : (∀ y ∈ rF.2, y.how.isRight = true) ∧ (∀ y ∈ rF.ins, y.2.pk = y.1.pk kF.o kF.P ∧ y.1.au = au 1) ∧ (taleF.held.filter (·.2.v > 20)).isEmpty = false ∧ rF.chg.toNat < 2 ^ 56 ∧
      (bX1 kF.P taleF.x rF.ext.till).toNat = taleF.x + 1 ∧
      (draft kF.o kF.P (fun _ => true) (fun a => rF.ks kF.o (au 1) (vr 1) a.2) taleF.x (fb.req kF.o (au 1) rF) rF.z [] none rF.lane).isSome = true ∧
      ((fb.plan kF.o kF.P box .ofNat (fun _ => true) (au 1) (vr 1) taleF.x rF).all fun p => decide (∀ n ∈ p.q.acts false, ∀ y ∈ rF.2,
        n = fb.note kF.o (fb.go kF.o (au 1) (vr 1) y n.psi) → fb.isChg kF.o kF.P (au 1) (vr 1) n = false)) = true := by tale_decide [rF]
  obtain ⟨th, hi, ne, cv, ex, dr, k⟩ := k
  have := send_answers (Au := box) (low := .ofNat) (Hs := HS kF) (bs := rows taleF.ch) (ms := []) (ok := taleF.live) (a := full kF.o kF.P fb aB) (bx := (5 + 2 ^ 56 * 9, [1])) (t := 1)
    (more := []) kF.ok rfl (by decide) dr hi (isEmpty_eq_false_iff.1 ne) (forall_mem_singleton.2 ⟨⟨by decide, rfl⟩, fun _ => rfl, by decide, rfl⟩) nofun cv (by decide)
  rw [ex] at this
  exact ⟨th, this rfl rfl fun p h n m y u e => ⟨of_decide_eq_true ((Option.all_eq_true ..).1 k p h) n m y u e, fun _ v _ => (mem_singleton.1 v).trans (mem_singleton.1 u).symm⟩⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.evid_ex
#print axioms LedgerRules.Safe.Demo.build_ex
