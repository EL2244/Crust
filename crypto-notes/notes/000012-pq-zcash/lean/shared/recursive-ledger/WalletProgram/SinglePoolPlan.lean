import WalletProgram.PaymentLive
import WalletProgram.ScreenFitsAct
/-! LawD.dev on linkK: a single's pool plan. -/
variable [WalletNet.Prims]
namespace WalletNet.PlanLaws
open LedgerRules LedgerRules.ChainCircuits LedgerRules.HushGames LedgerRules.HushGames.OnceLinks List
attribute [local irreducible] FixedLane.prim TransparentLane.laneMsg Codec.toLE
variable (cf : Conf) (X : Xt) (st : Bool)
def meanF (Y : Lst (linkK cf X st).prog) : Cs := { D := Y.st.flatMap fun x => x.2.s.core.toList.flatMap fun c => x.2.s.pend.flatMap fun q => c.k.flatMap (meanD cf · q.plan) }
variable {cf X st}
theorem meanF_wf (Y) : (meanF cf X st Y).Wf (setup cf X) := ⟨fun y m => by
  have := Safe.Tg_flat (fun _ => Safe.Tg_flat fun _ => Safe.Tg_flat fun _ => Safe.Tg_flat fun _ => meanD_tg _ _) y m; unfold Safe.ledgerTag at this; omega, nofun, nofun, nofun⟩
theorem ask_quo {a l x i pl co b} (h : ask cf a l x i pl co = some b) (eo : cf.d.eo = false) (t : a.t = 1) : b.quo = none := by
  simp only [ask, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h; obtain ⟨_, -, _, -, rfl⟩ := h
  dsimp only; split; rfl; exact ite_eq_right (by rw [show (cf.at l).eo = false from eo, t]; simp)
/-- the tag of a press is the card's -/
theorem press_tags (c r o k p rd d) : ∀ t ∈ (linkK cf X st).tags (c, .press r (req o k p rd d)), t.2 ∈ (linkK cf X st).gave (.card d) := fun _ m => mem_singleton.1 m ▸ .head _
theorem law_dev {F} (O : DOk (S := setup cf X) F) (dq : cf.dq = X.b0.d) (off : ∀ k, cf.d.P.off k = false) (L : LiveOk cf X) (sl : SlhOk FixedLane.prim) (al : X.b0.alg < 256) {G} {U : Univ (linkK cf X st).prog} {Y a} (I : U.In Y)
    (g : Good (setup cf X) a) (sm : (meanF cf X st Y).Sub a) {c : HushGames.Cfg (netW cf X)} (one : c.grp = none) {k i y lg v x o ch ins pl co p u sd d} (is : ConsentProgram.Is (linkK cf X st) k i y false lg v x)
    (b : ((linkK cf X st).fn c).build o k ch x ins pl co = some p) (pn : U.plan k p) (m : G.seeds[u]? = some sd)
    (cd : let F := (linkK cf X st).fn c; (∃ R, F.fit R d = true ∧ k = F.keysR R) ∨ (∃ l, F.keys1 l = some k ∧ ∀ e ∈ l, F.cdAcct e = F.cdAcct d → e = d) ∧ ∃ q s y, Drew U G u q s (.card d, y))
    (ac : ((linkK cf X st).fn c).cdAcct d = p.act.acct) (r o' rd co') : ∃ pg w sg z, (linkK cf X st).dev sd (c.grp, .press r (req o' k p rd d)) co' = some (pg, .pressed r w, sg) ∧ OnceLinks.read (setup cf X) pg = some z ∧
      (∀ e rd, good cf ((linkK cf X st).ora e [] sg []) k p rd d w = true) ∧ ∀ s n, z = .pay s n → ∃ j < cf.tb.cap, s.lab = some (true, cf.d.o.num j) ∧ (OnceLinks.one (setup cf X) sd j).au = s.src := by
  have h0 := (build_sane b).1; obtain ⟨rfl, -, -, -, A, ka, kd⟩ := build_act h0; obtain ⟨n, at'⟩ := card_at O (cd.imp_right And.left); have lt := (List.getElem?_eq_some_iff.1 ka).1; rw [ac] at at'; cases ka.symm.trans (at' lt)
  have sg : d.c.single = true := Decidable.byContradiction fun e => by have : (if (cf.for c.grp c.born).n == 1 && !d.c.single then 999 else cdAcct d) = _ := ac; rw [one, Bool.eq_false_iff.2 e] at this; change 999 = _ at this; omega
  obtain ⟨_, _, _, dr⟩ := (cd.resolve_left fun ⟨_, f, _⟩ => by obtain ⟨-, -, _, -, e, -⟩ := fit_spec f; rw [e] at sg; cases sg).2; obtain ⟨t, ok, m', rfl, -⟩ := card_made O dq off al dr.1; cases m.symm.trans m'
  obtain ⟨t1, n1, -, j, jl, lb⟩ := ok.one sg; obtain ⟨z, az, _, _, _, ez⟩ := is_act is; have kz : p.act.kind ≠ .lane ∧ p.act.kind ≠ .deposit := by
    rw [ez]; simp only [actK, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at az; obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := az; simp only [Bool.false_eq_true, ite_false]; split <;> simp
  obtain ⟨-, B, _, _, ak, es, eq, -, -, -, _, -, -, sh⟩ := kd.resolve_left (kz.1 ·.1); simp only [Bq.shows, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, beq_eq_false_iff_ne.2 kz.2, ← es] at sh
  obtain ⟨_, hs, s, ⟨C, mc, rfl⟩, ⟨q, mq, rfl⟩, -⟩ := pn
  obtain ⟨pg, w, l, z, e, rd0, gd⟩ := pay_live O dq off L sl al g.nc dr.1 b ka (fun _ i => sm.D (mem_flatMap.2 ⟨_, I.st s, mem_flatMap.2 ⟨C, Option.mem_toList.2 mc, mem_flatMap.2 ⟨q, mq, mem_flatMap.2 ⟨_, mem_of_getElem? ka, i⟩⟩⟩⟩))
    (by rw [eq, ask_quo ak L.eo (congrArg UInt64.toNat t1)]; rfl) (fun z n => ⟨fun e => (nomatch sg.symm.trans e), by rw [List.isEmpty_iff.1 (sh.2.2 z n).1.1]; nofun⟩) _ m c.grp r o' rd co'
  refine ⟨pg, w, l, z, e, rd0, fun E rd => gd E _ _ _ rd (Subset.refl _), ?_⟩; rintro s _ rfl; obtain ⟨-, _, _, _, h1, h2⟩ := read_inv rd0; obtain ⟨_, dv, -⟩ := (specK (X := X) (st := st) off).dev (s := t.s) (q := (c.grp, .press r _)) (co := co') e
  obtain ⟨_, e', -⟩ := Option.map_eq_some_iff.1 e; obtain ⟨_, e', -⟩ := Option.bind_eq_some_iff.1 e'; obtain ⟨_, e', -⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨_, mb, -, bn⟩ := SingleDevice.tag_inv dv (by simp only [specK, askK]; rw [e']; exact (ask_inv e').1); rw [(O.same mb).1] at bn; obtain ⟨a1, rfl, -, rfl⟩ := Page.acct.inj (Pg.pg.inj (Option.some.inj (bn.symm.trans h1)))
  exact ⟨j, jl, h2.trans (congrArg some (Prod.ext (beq_iff_eq.2 n1) ((ite_eq_left (beq_iff_eq.2 n1)).trans lb))), by rw [← (okAcct O jl).2, ← a1]; exact one_au (okAcct O jl).1 ok rfl n1 rfl lb.symm⟩
end WalletNet.PlanLaws
#print axioms WalletNet.PlanLaws.law_dev
#print axioms WalletNet.PlanLaws.meanF_wf
