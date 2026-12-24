import WalletProgram.LossOnNet
import WalletProgram.SetupClosedTerms
import WalletProgram.UnconditionalLinkLaws
import PaymentPages.DeviceSpecPage
import WalletProgram.LinkDevice
/-! LOSS for the wallet program, on the node; every list is a closed term. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks LedgerRules.Safe List
variable (cf : Conf) (X : Xt)
/-- tests on the table, made at start; pk: the lane signer's keys have 32 bytes (opaque) -/
structure Ready (pk h) : Prop extends Built cf X pk h where
  (tab : cf.tb.ok = true) (hd : cf.tb.rows.head? = some X.b0) (len : cf.d.up.toList.length + 1 = cf.tb.rows.length) (cap : cf.tb.cap = 8) (d : X.b0.d ≤ 6) (dq : cf.dq = X.b0.d)
  (own : ∀ c, (cf.d.sel c).P.own = false) (vs : DefaultFormat.all cf.tb.tab ⊆ [2, 3, 4, 5].map vsN) (key : ∀ a b, TransparentLane.pkOf FixedLane.prim a b < 2 ^ 256)
variable {cf X} {pk h} (r : Ready cf X pk h) (st : Bool)
abbrev Ready.F := r.1.quadSetup.fam
abbrev spK (cf : Conf) (_ : Nat) := cf.d.sp != 0
include r
theorem Ready.off (k) : cf.d.P.off k = false := (r.ok false).on k
omit r in
theorem rows_at {α} {R : List α} {d} : ∀ {u : List Nat}, u.length ≤ 1 → u.length + 1 = R.length → 0 ∉ u → ∀ b ∈ R, ∃ t ∈ 0 :: u, b = R.getD (u.countP (· ≤ t)) d := fun {u} a l z b m =>
  match u, R, a, l, m, z with
  | [], [_], _, _, .head _, _ => ⟨0, .head _, rfl⟩
  | [u], [_, _], _, _, .head _, z => ⟨0, .head _, by have : ¬ u ≤ 0 := fun e => z (by simp; omega); simp only [countP_cons, this]; rfl⟩
  | [u], [_, _], _, _, .tail _ (.head _), _ => ⟨u, by simp, by simp⟩
theorem Ready.from0 : 0 ∉ (setup cf X).rowFrom := fun m => let ⟨u, v, e⟩ := mem_map.1 m; Nat.ne_of_gt (r.two u (Option.mem_toList.1 v)).1 e
theorem Ready.rows : ∀ b ∈ cf.tb.rows, ∃ t ∈ 0 :: (setup cf X).rowFrom, b = br (setup cf X) t :=
  rows_at (by show (map _ _).length ≤ 1; cases cf.d.up <;> simp) ((congrArg (· + 1) (length_map _)).trans r.len) r.from0
theorem Ready.dok : DOk (S := setup cf X) r.F :=
  ⟨⟨⟨r.tab, r.hd, (congrArg (· + 1) (length_map _)).trans r.len, by show Pairwise _ (map _ _); cases cf.d.up <;> simp, r.cap⟩, fun b m => by
      obtain ⟨t, -, rfl⟩ := r.rows b m; have v c := congrArg Virt.on (r.vt c); rw [r.par, show (setup cf X).b0.par = _ from r.b0]; exact ⟨r.ok _, congrArg (_, _, _, _, _, _, _, ·) ((v _).trans (v _).symm), v _, r.own _⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨congrArg Ops.num r.o, congrArg Ops.lt r.o⟩, rfl, r.d⟩, r.key, fun b m => let ⟨t, u, e⟩ := r.rows b m; ⟨t, u, e ▸ r.quadSetup.tie.par t⟩⟩
theorem Ready.pg : PgOk (setup cf X) := have o := r.dok.ok
  pgOk_of (H := FixedLane.prim.H) (kinds := fun _ => 1) (Ka := psN 8 2) (Kb := dkW 0) r.tab (mem_of_head? r.hd) o.tab.2.2.1 o.tab.2.2.2.1 r.from0 o.num.1 r.vs r.lane.1
    (by unfold setup FixedLane.cz; funext b; dsimp only; unfold FixedLane.decM; with_reducible rfl)
def Ready.lossC (G : HushGames.Env (netW cf X)) (Y : Lst (linkK cf X st).prog) : Cs := let k := callsK (specK r.off) r.F G Y
  .join [nodeCs _ r.F (spK cf) (hons G Y) Y.blk, k, .join [nodeC r.F (spK cf) Y, pageF (mix _ r.F (spK cf)) (specK r.off).occ (askK cf X st) G Y, k]]
theorem Ready.page : Gives (P := (linkK cf X st).prog) (fun G Y => .join [nodeC r.F (spK cf) Y, pageF (mix _ r.F (spK cf)) (specK r.off).occ (askK cf X st) G Y, callsK (specK r.off) r.F G Y]) PageLaw :=
  page_spec (specK r.off) r.quadSetup.tie r.pg r.dok fun _ _ _ _ _ _ _ d e => (drew_pay d e r.off).elim fun _ x => x.2
noncomputable def Ready.mkL {G ms a} (w : G.wf) (t : (r.lossC st G (.of G ms)).Sub a) (g : OnceLinks.Good (setup cf X) a) : LawL (.of G ms) G := have O := r.dok; have i := of_in G ms; have s := t.of_join (.tail _ (.head _))
  DevL.lawL ⟨_, _, fun h => (hon_ok O i g s h).2, law_avk O i g s, law_one O g s, law_many O i g s, law_own O i g s w, fun d m _ => law_sig O i g s r.lane.1 w d m, law_lab1 O i g s,
    fun ⟨⟨_, _, _, _, _, _, _, e⟩, _⟩ => PlanLaws.law_labN e⟩ r.quadSetup.tie r.lane i (t.of_join (.head _)) g ((r.page st).2 G ms a w (t.of_join (.tail _ (.tail _ (.head _)))) g)
theorem Ready.lawL : Gives (r.lossC st) fun G U => Nonempty (LawL U G) :=
  ⟨fun G Y => .join (by simp [node_wf r.quadSetup.tie, calls_wf fun t => (r.quadSetup.tie.tg t).a, (r.page st).1 G Y]), fun _ _ _ w s g => ⟨r.mkL st w s g⟩⟩
/-- LOSS -/
theorem loss_K : Meets (linkK cf X st).prog (fun G ms => (r.lossC st G (.of G ms)).list) .loss := (r.lawL st).meets (by rw [show zero (setup cf X).o = _ from r.dok.z]; rfl) fun _ _ _ f ⟨L⟩ => loss L f
omit r
/-- the closed instance: sc, spread (sp > 0) or recursive rows (prof=R) by the dials -/
theorem readyQuad (u sp as p b) (r : kn as "r" < 2 ^ 32 ∧ kn as "dq" 4 ≤ 6) (t : (confOf (dQuad u sp) as p).tb.ok = true) (key : ∀ a b, TransparentLane.pkOf FixedLane.prim a b < 2 ^ 256) :
    Ready (confOf (dQuad u sp) as p) (xOf (confOf (dQuad u sp) as p) b) ((PY false).chid 1) histDials :=
  have d : (xOf (confOf (dQuad u sp) as p) b).b0.d = kn as "dq" 4 := by show Branch.d (ite ..) = _; simp only [apply_ite Branch.d, ite_self]
  ⟨builtQuad u sp as p b r.1, t, rfl, rfl, rfl, d ▸ r.2, d.symm, fun c => by cases c <;> rfl, by
    intro V m; simp only [DefaultFormat.all, Table.tab, confOf, tabOf, mem_flatMap, mem_map] at m; obtain ⟨_, ⟨_, ⟨⟨y, i⟩, m, rfl⟩, rfl⟩, x, n, rfl⟩ := m; obtain ⟨c, -, rfl⟩ := mem_map.1 (fst_mem_of_mem_zipIdx m)
    simp only [apply_ite Branch.memo, ite_self] at n; cases c <;> cases mem_singleton.1 n <;> exact .head _, key⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.loss_K
#print axioms WalletNet.PlanLaws.readyQuad
