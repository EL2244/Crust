import SeedRecovery.Sending
import SeedRecovery.HonestRunKept
/-! Non-vacuity: all premises of send, Open and formC hold on 13 blocks of a run under the pin test; a thin payment is built, signed, proved and mined beside lx.
    The same for stays, goes_pin and, on a run under the floor rule, goes_floor. Kernel-checked. -/
namespace LedgerRules.Safe.Ex
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.SeedWallet LedgerRules.Safe.SeedWalletLaws LedgerRules.Safe.Demo List Fam Lean
set_option maxRecDepth 100000
deriving instance ToExpr for ChainCircuits.SeedWallet.Cr
def sS : Sc := eval% { sP with ch := sP.ch.drop 2 }
/-- the link, parent climb and pin of the last press of the run; fresh coins, another value -/
def inS : Option (Cr Nat × Pr) := eval% do
  let y ← sP.mined.getLast?; pure (← (bal (sS.log' [] 1)).find? ((y.1.q.acts true).contains ·.nt), y.1)
abbrev BP := bsP o P (XD []).off 2
abbrev eS := exX o FD.at' 2 ixD lnD sS.bk
abbrev aS := archS o P HD FD.sch (mbX o eS sS.cm)
def askS (x : Cr Nat) (p : Pr) (y : Pay Nat (Cl Nat)) := ask1 2 x (some (y, 8)) p.q.hd.till 2 p.q.hd.lane 901 902 903 p.ev.X p.pin
def lo (x : Nat) : U := .ofNat x
def DS : List (Call Nat) := sS.D [] ++ inS.toList.flatMap fun i => i.2.ev.ys.head?.join.toList.flatMap fun y => let r := askS i.1 i.2 y
  (r.build o P HD box (XD []) BP (au 1) (vr 1) lo).toList.flatMap fun p => formC (XD []) r (au 1) (vr 1) p aS [] 1 12 ND.sc
def okS : Bool := inS.any fun i => match i.2.ev.ys.head?.join with
  | some (.thin pk hr k y tx) => (bal (sS.log' [] 1)).contains i.1 && i.1.t < 12 && 10 ≤ i.1.nt.v.toNat && i.2.q.hd.till == 14 && pk != 0 && tx.length == 1 && opnP o P i.2.pin i.2.q i.2.ev.X &&
    BP.shows y.g i.2.ev.X (((XD []).note o pk ((XD []).fp o pk hr) k y.psi y.v y.ht).cm o) (Ver.paNf o P HD (au 1) (vr 1) y) == some 8 &&
    pinOk o P back aS.ancs 13 ⟨i.2.q.hd, 0, [], 0, 0⟩ i.2.pin.1 i.2.pin.2.1
  | _ => false
theorem send_inst : ∃ r p ls, (XD []).check o P HD BP (au 1) (vr 1) p.q r.ev = some ls ∧ ls.map (fun a => (a.nt.v, a.fat)) = [(8, false)] ∧ Goes r (au 1) (vr 1) p [] 1 12 FD eS sS.cm := by
  have sub : sS.D [] ⊆ DS := subset_append_left ..
  have c : Cx o P DS := ⟨BT.nc (t := eval% BT.of kD DS) (by decide +kernel), kD.num, kD.ok⟩
  obtain ⟨_, pre, _⟩ := preP (s := sS) (t := eval% BT.of kD (sS.D [])) (by decide +kernel)
  obtain ⟨n, w⟩ := node_ok (off := []) (s := sS) (by decide +kernel)
  have n : NodeIX FD DS 2 ixD lnD sS.bk sS.cm := { n with calls := n.calls.trans sub }
  obtain ⟨ZB, e, I, _⟩ := n.wit (Sg := (· ∈ sS.log)) c (fun _ _ _ => True) fun l r u y my f mf => let ⟨x, m, k⟩ := w l r u y my f mf; ⟨x, k, (subD.2.1 _ m).trans sub, trivial⟩
  have G : H1 o P HD (XD []) BP DS (bcP o P) nfD (· ∈ sS.log) (au 1) (vr 1) := fun m s =>
    let ⟨q, ev, ls, ⟨⟨a, b, c, d, e, f, g, h, i, j, k⟩, u, v⟩, w⟩ := pre.h1 1 (.head _) m s; ⟨q, ev, ls, ⟨⟨a, b, c, d, e, f, g, h, i, j.trans sub, k⟩, u, v.trans sub⟩, w⟩
  have K : Kept o P HD (XD []) DS nfD (blocks sS.cm) (au 1) (vr 1) := bods_eq ▸ fun x m => ⟨(subD.2.2.2.2.2 1 (.head _) x m).trans sub, fun t i b ⟨l, a, k⟩ _ u => sub <| by
    have : b.x ∈ [0, 1] := (show ∀ l ∈ sS.bods, ∀ b ∈ l, b.x ∈ [0, 1] by decide +kernel) l (mem_of_getElem? a) b (mem_of_getElem? k)
    exact mem_flatten.2 ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), mem_flatMap.2 ⟨1, .head _, mem_flatMap.2 ⟨x, mem_crs.2 m, mem_append_right _ (mem_flatMap.2 ⟨_, this, u⟩)⟩⟩⟩⟩
  obtain ⟨⟨x, pr⟩, ei, k⟩ := (Option.any_eq_true ..).1 (show okS = true by decide +kernel)
  dsimp only at k; split at k; swap; cases k
  next pk hr ch y tx ey =>
  simp only [Bool.and_eq_true, contains_iff_mem, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, _⟩ := k
  obtain ⟨i, ok⟩ := ask1_ok (o := o) (P := P) (Hs := HD) (X := XD []) (B := BP) (au := au 1) (vr := vr 1) (r := askS x pr (.thin pk hr ch y tx)) rfl ⟨rfl, (by decide : 1 < P.C), by decide, by decide⟩
    (by rintro _ ⟨⟩; exact ⟨(by decide : (5 : U) ≤ 8), (by decide : 8 ≤ P.MAX), k5, k6, fun q t => by
      simp only [Ver.parent]; erw [k8]; simp [Ver.ends, show q.hd.till = 14 from t.trans k4, XD]⟩) k3 (by rw [k4]; decide)
    fun q a _ _ _ => by simp only [bsP, opnP, a]; exact k7
  obtain ⟨p, ls, _, b, l1, l2, _, _, _, _, g⟩ := send (Au := box) (n := 12) c ⟨n.node, I.ok, I.lay, e, (append_subset.1 n.calls).1⟩ law G K ok (by simp [i])
    (i ▸ forall_mem_singleton.2 ⟨x, bods_eq ▸ k1, rfl, k2⟩) (fun _ _ _ _ _ => rfl) lo 1 rfl
  refine ⟨_, p, ls, l1, (map_map.symm.trans (congrArg (map fun v => (v.2.2.2.2.1, v.2.2.2.2.2)) l2) :), g [] 1 (hGap_law o false kD.ok 2 kD.ord kD.num nofun)
    (fun _ u => mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 ei, mem_flatMap.2 ⟨_, Option.mem_toList.2 ey, mem_flatMap.2 ⟨p, Option.mem_toList.2 b, u⟩⟩⟩)) ?_⟩
  obtain ⟨l, wd⟩ : aS.views.length = 13 ∧ ∀ v ∈ aS.views, v.pairs.length ≤ 2 ^ P.dI := by decide +kernel
  exact ⟨l ▸ (by decide : 12 ≤ 13), l ▸ (show 13 ≤ pr.q.hd.till.toNat by rw [k4]; decide), l ▸ (by decide : 13 ≤ HD.exp (P.x 12)),
    fun _ a _ => hGap_cap false (P := P) (Nat.le_of_eq a) (by decide : P.x 12 ≤ HD.cap), (by decide : 1 ≤ (2 : U).toNat), ⟨rfl, rfl⟩, l ▸ (by decide : 13 + 1 < 2 ^ P.dH), wd⟩
section
variable {β} {B : Bs Nat β (Cl Nat)} {bc : BC Nat β (Cl Nat)} {s : Sc}
abbrev Sc.ex (s : Sc) := exX o FD.at' 2 ixD lnD s.bk
abbrev Sc.ar (s : Sc) := archS o P HD FD.sch (mbX o s.ex s.cm)
/-- the ledger's premises stay true when more calls are listed -/
theorem ledger {ev ins E} (pre : Pre [] s B bc ev ins) (n : s.node = true) (bx : (s.bods.all (·.all fun b => [0, 1].contains b.x)) = true) (c : Cx o P (s.D [] ++ E)) :
    NodeIX FD (s.D [] ++ E) 2 ixD lnD s.bk s.cm ∧ H1 o P HD (XD []) B (s.D [] ++ E) bc nfD (· ∈ s.log) (au 1) (vr 1) ∧ Kept o P HD (XD []) (s.D [] ++ E) nfD (blocks s.cm) (au 1) (vr 1) ∧
      ∃ ZB, chOf ZB = blocks s.cm ∧ IX FD (· ∈ s.log) (s.D [] ++ E) s.lx (viewsM o P (mbX o s.ex s.cm)) ZB (mkM o P s.cm) 2 ixD lnD s.bk := by
  have sub : s.D [] ⊆ s.D [] ++ E := subset_append_left ..
  obtain ⟨n, w⟩ := node_ok (off := []) n
  have n : NodeIX FD (s.D [] ++ E) 2 ixD lnD s.bk s.cm := { n with calls := n.calls.trans sub }
  obtain ⟨ZB, e, I, _⟩ := n.wit (Sg := (· ∈ s.log)) c (fun _ _ _ => True) fun l r u y my f mf => let ⟨x, m, k⟩ := w l r u y my f mf; ⟨x, k, (subD.2.1 _ m).trans sub, trivial⟩
  have k := kept bx (sd := 1) (.head _)
  exact ⟨n, fun m s => let ⟨q, ev, ls, ⟨⟨a, b, c, d, e, f, g, h, i, j, k⟩, u, v⟩, w⟩ := pre.h1 1 (.head _) m s; ⟨q, ev, ls, ⟨⟨a, b, c, d, e, f, g, h, i, j.trans sub, k⟩, u, v.trans sub⟩, w⟩,
    bods_eq ▸ fun x m => ⟨(k x m).1.trans sub, fun t i b a => ((k x m).2 t i b a).trans sub⟩, ZB, e, I⟩
abbrev lawD := hGap_law o false kD.ok 2 kD.ord kD.num nofun
theorem open13 {r : ChainCircuits.SeedWallet.Ask Nat β (Cl Nat)} {p} (t : r.till = 14) (cp : r.cap = 2) (l : s.ar.views.length = 13) (wd : ∀ v ∈ s.ar.views, v.pairs.length ≤ 2 ^ P.dI) :
    Open (o := o) (P := P) (Hs := HD) r (au 1) (vr 1) box p s.ar [] 1 12 lawD :=
  ⟨l ▸ (by decide : 12 ≤ 13), l ▸ (by rw [t]; decide), l ▸ (by decide : 13 ≤ HD.exp (P.x 12)),
    fun _ a _ => hGap_cap false (P := P) (Nat.le_of_eq a) (by decide : P.x 12 ≤ HD.cap), by rw [cp]; decide, ⟨rfl, rfl⟩, l ▸ (by decide : 13 + 1 < 2 ^ P.dH), wd⟩
/-- the plan does not depend on the evidence -/
theorem build_eq {x pk hr ch pa pa' tx v till cap lane ck tau z R R' b b' p p'}
    (h : (ask1 2 x (some (.thin pk hr ch pa tx, v)) till cap lane ck tau z R b).build o P HD box (XD []) B (au 1) (vr 1) lo = some p)
    (h' : (ask1 2 x (some (.thin pk hr ch pa' tx, v)) till cap lane ck tau z R' b').build o P HD box (XD []) B (au 1) (vr 1) lo = some p') : p = p' := by
  simp only [Ask.build, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h h'
  obtain ⟨q, a, n, g, es, e, rfl⟩ := h; obtain ⟨q', a', n', g', es', e', rfl⟩ := h'
  cases (a.symm.trans a' :); cases g.symm.trans g'
  suffices es.map (·.1) = es'.map (·.1) by rw [this]; rfl
  generalize q.q.cells = cs at e e'
  cases cs with
  | nil => cases e; cases e'; rfl
  | cons c cs =>
    simp only [Ask.ev, ask1, Option.toList, map_cons, map_nil, cons_append, nil_append, filterMap_cons, ChainCircuits.SeedWallet.Sl.payOf, head?_cons, Option.map_some, zip_cons_cons, zip_nil_right, zipIdx_cons, zipIdx_nil,
      mapM_cons, mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Ver.cellE] at e e'
    obtain ⟨u, e, _, rfl, rfl⟩ := e; obtain ⟨u', e', _, rfl, rfl⟩ := e'
    generalize (outsOfCell c).filter (!isVoid o ·) = l at e e'
    match l, e, e' with
    | [m], e, e' => simp only [Option.ite_none_right_eq_some, Option.some.injEq] at e e'; rw [← e.2, ← e'.2]; rfl
variable (B bc s) in
/-- the premises that goes_pin and goes_floor ask of the chain and the user, on 13 blocks, for a thin line of 8 on a parent below 10; the request is built and its form is mined -/
def Paid (D : List (Call Nat)) : Prop := s.cm.length = 13 ∧ ∃ ZB x, ∃ y : Out Nat, ∃ tx, Cx o P D ∧ NodeIX FD D 2 ixD lnD s.bk s.cm ∧ chOf ZB = blocks s.cm ∧
  IX FD (· ∈ s.log) D s.lx (viewsM o P (mbX o s.ex s.cm)) ZB (mkM o P s.cm) 2 ixD lnD s.bk ∧ H1 o P HD (XD []) B D bc nfD (· ∈ s.log) (au 1) (vr 1) ∧
  Kept o P HD (XD []) D nfD (blocks s.cm) (au 1) (vr 1) ∧ x ∈ bal ((XD []).Rec o P HD (au 1) (vr 1) (blocks s.cm)) ∧ x.t < 12 ∧
  Want o P HD (XD []) (au 1) (vr 1) 10 2 s.cm 14 (some (y.nt.pk, y.hr, tx, 8, false)) (fun a => ∃ pa, a = some (.thin y.nt.pk y.hr y.ch pa tx, 8)) ∧
  ∃ r p, r.asked o (XD []) (vr 1) = [(0, y.nt.pk, y.hr, tx, 8, false)] ∧ r.ins = [(x.j, x.nt)] ∧ Sends (XD []) B r (au 1) (vr 1) box D 12 FD s.ex s.cm ∧
    r.build o P HD box (XD []) B (au 1) (vr 1) lo = some p ∧ formC (XD []) r (au 1) (vr 1) p s.ar [] 1 12 ND.sc ⊆ D ∧
    Open (o := o) (P := P) (Hs := HD) r (au 1) (vr 1) box p s.ar [] 1 12 lawD ∧ Goes r (au 1) (vr 1) p [] 1 12 FD s.ex s.cm
end
/-- the input is in the balance, and the payee is on the channel of a live parent -/
def thinOk (s : Sc) (i : Cr Nat × Pr) : Bool := match i.2.ev.ys.head?.join with
  | some (.thin pk hr k _ tx) => (bal (s.log' [] 1)).contains i.1 && i.1.t < 12 && 10 ≤ i.1.nt.v.toNat && pk != 0 && tx.length == 1 &&
    (Ver.parents ((XD []).Rec o P HD (au 1) (vr 1) (s.bods.take 10))).any fun y => y.nt.pk == pk && y.hr == hr && y.ch == k && 14 ≤ y.t + 6
  | _ => false
theorem thinOk_elim {s i} (h : thinOk s i = true) : ∃ y : Out Nat, ∃ pa tx, i.2.ev.ys.head?.join = some (.thin y.nt.pk y.hr y.ch pa tx) ∧ i.1 ∈ bal ((XD []).Rec o P HD (au 1) (vr 1) (blocks s.cm)) ∧ i.1.t < 12 ∧
    10 ≤ i.1.nt.v.toNat ∧ Want o P HD (XD []) (au 1) (vr 1) 10 2 s.cm 14 (some (y.nt.pk, y.hr, tx, 8, false)) (fun a => ∃ pa, a = some (.thin y.nt.pk y.hr y.ch pa tx, 8)) := by
  unfold thinOk at h; split at h; swap; cases h
  next pk hr k pa tx e =>
  simp only [Bool.and_eq_true, contains_iff_mem, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, y, my, ⟨⟨rfl, rfl⟩, rfl⟩, k6⟩ := h
  exact ⟨y, pa, tx, e, bods_eq ▸ k1, k2, k3, .thin (bods_eq ▸ my) rfl k6 k4 k5 (by decide : (5 : U) ≤ 8)⟩
/-- goes_pin applied -/
theorem goes_pin_inst : Paid BP (bcP o P) sS DS := by
  have c : Cx o P DS := ⟨BT.nc (t := eval% BT.of kD DS) (by decide +kernel), kD.num, kD.ok⟩
  obtain ⟨_, pre, _⟩ := preP (s := sS) (t := eval% BT.of kD (sS.D [])) (by decide +kernel)
  obtain ⟨n, G, K, ZB, e, I⟩ := ledger pre (by decide +kernel) (by decide +kernel) c
  obtain ⟨⟨x, pr⟩, ei, k, t, a, ea, ln, bd⟩ : ∃ i ∈ inS, thinOk sS i = true ∧ i.2.q.hd.till = 14 ∧ ∃ a ∈ aS.ancs[10]?, i.2.q.hd.lane = pinW o 0 4 (a.word o P) ∧
    i.2.ev.ys.head?.join.all (fun y => ((askS i.1 i.2 y).build o P HD box (XD []) BP (au 1) (vr 1) lo).isSome) = true := by decide +kernel
  obtain ⟨y, pa, tx, ey, k1, k2, k3, wt⟩ := thinOk_elim k
  obtain ⟨l, wd, lc⟩ : aS.views.length = 13 ∧ (∀ v ∈ aS.views, v.pairs.length ≤ 2 ^ P.dI) ∧ sS.cm.length = 13 := by decide +kernel
  obtain ⟨r, ⟨_, ⟨pa', rfl⟩, a', ea', er⟩, r1, r2, r3, r4, _, _, _, sn, _⟩ := goes_pin (Au := box) (n := 12) (cap := 2) (ck := 901) (tau := 902) (z := 903) (l := 0) (f := 4) (j := 4) (back := back)
    c law n e I K k1 k2 (by decide) (lc ▸ (by decide : 10 ≤ 13)) rfl G wt ⟨rfl, (by decide : 1 < 2), by decide, by decide⟩ k3 ⟨rfl, rfl⟩
  cases (Option.mem_unique ea ea' :)
  obtain ⟨p, _, _, b, _, _, _, _, _, _, g⟩ := sn lo 1 rfl
  dsimp only at ey t ln bd; rw [ey] at bd; obtain ⟨p', b'⟩ := Option.isSome_iff_exists.1 (show Option.isSome _ = true from bd)
  have f : formC (XD []) r (au 1) (vr 1) p sS.ar [] 1 12 ND.sc ⊆ DS := fun _ u =>
    mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 ei, mem_flatMap.2 ⟨_, Option.mem_toList.2 ey, mem_flatMap.2 ⟨p', Option.mem_toList.2 b', by
      unfold askS at b' ⊢; dsimp only; rw [t, ln] at b' ⊢; subst er; cases build_eq b b'; exact u⟩⟩⟩)
  exact ⟨lc, ZB, x, y, tx, c, n, e, I, G, K, k1, k2, wt, r, p, r1, r2, sn, b, f, open13 r3 r4 l wd, g [] 1 lawD f (open13 r3 r4 l wd)⟩
def sG : Sc := eval% { sF with ch := sF.ch.drop 2 }
def inG : Option (Cr Nat × Pr) := eval% do
  let y ← sF.mined.getLast?; pure (← (bal (sG.log' [] 1)).find? ((y.1.q.acts true).contains ·.nt), y.1)
abbrev BF := bsF o P (XD []).off 2
def askG (x : Cr Nat) (p : Pr) (y : Pay Nat (Cl Nat)) := ask1 2 x (some (y, 8)) 14 2 0 901 (o.H DomainTagNumber.fl [902, p.ev.X]) 903 p.ev.X [(902, x.nt.cm o)]
def DG : List (Call Nat) := sG.D [] ++ inG.toList.flatMap fun i => i.2.ev.ys.head?.join.toList.flatMap fun y => let r := askG i.1 i.2 y
  (r.build o P HD box (XD []) BF (au 1) (vr 1) lo).toList.flatMap fun p => formC (XD []) r (au 1) (vr 1) p sG.ar [] 1 12 ND.sc
/-- goes_floor applied -/
theorem goes_floor_inst : Paid BF (bcF o) sG DG := by
  have c : Cx o P DG := ⟨BT.nc (t := eval% BT.of kD DG) (by decide +kernel), kD.num, kD.ok⟩
  obtain ⟨_, pre, _⟩ := preF (off := []) (s := sG) (t := eval% BT.of kD (sG.D [])) (by decide +kernel) (by decide +kernel)
  obtain ⟨n, G, K, ZB, e, I⟩ := ledger pre (by decide +kernel) (by decide +kernel) c
  obtain ⟨⟨x, pr⟩, ei, k, t, bd⟩ : ∃ i ∈ inG, thinOk sG i = true ∧ i.2.ev.X = rtOf o P sG.lx 10 ∧
    i.2.ev.ys.head?.join.all (fun y => ((askG i.1 i.2 y).build o P HD box (XD []) BF (au 1) (vr 1) lo).isSome) = true := by decide +kernel
  obtain ⟨y, pa, tx, ey, k1, k2, k3, wt⟩ := thinOk_elim k
  obtain ⟨l, wd, lc⟩ : sG.ar.views.length = 13 ∧ (∀ v ∈ sG.ar.views, v.pairs.length ≤ 2 ^ P.dI) ∧ sG.cm.length = 13 := by decide +kernel
  obtain ⟨r, ⟨_, ⟨pa', rfl⟩, er⟩, r1, r2, r3, r4, _, _, _, _, sn⟩ := goes_floor (Au := box) (n := 12) (cap := 2) (ck := 901) (z := 903) (lane := 0) (s := 902)
    c law n e I K k1 k2 (by decide) (lc ▸ (by decide : 10 ≤ 13)) rfl G wt ⟨rfl, (by decide : 1 < 2), by decide, by decide⟩ k3
  obtain ⟨p, _, _, b, _, _, _, _, _, _, g⟩ := sn lo 1 rfl
  dsimp only at ey t bd; rw [ey] at bd; obtain ⟨p', b'⟩ := Option.isSome_iff_exists.1 (show Option.isSome _ = true from bd)
  have f : formC (XD []) r (au 1) (vr 1) p sG.ar [] 1 12 ND.sc ⊆ DG := fun _ u =>
    mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 ei, mem_flatMap.2 ⟨_, Option.mem_toList.2 ey, mem_flatMap.2 ⟨p', Option.mem_toList.2 b', by
      unfold askG at b' ⊢; dsimp only; rw [t] at b' ⊢; subst er; cases build_eq b b'; exact u⟩⟩⟩)
  exact ⟨lc, ZB, x, y, tx, c, n, e, I, G, K, k1, k2, wt, r, p, r1, r2, sn, b, f, open13 r3 r4 l wd, g [] 1 lawD f (open13 r3 r4 l wd)⟩
/-- the premises of stays hold for a made plan with one input and a thin line of 8, and no mined bundle spends the input: the plan goes -/
theorem stays_inst : ∃ ZB r p, Cx o P DS ∧ Nd DS FD (· ∈ sS.log) eS sS.cm ZB ∧ Made o P HD (XD []) BP r (au 1) (vr 1) box p ∧ formC (XD []) r (au 1) (vr 1) p aS [] 1 12 ND.sc ⊆ DS ∧
    Open (o := o) (P := P) (Hs := HD) r (au 1) (vr 1) box p aS [] 1 12 lawD ∧ (r.ins.map (·.2.cm o)).Nodup ∧ (∀ y ∈ r.ins, ∃ l ∈ (leavesM (mbX o eS sS.cm)).take 12, y.2.cm o ∈ l) ∧
    r.ins.length = 1 ∧ (r.asked o (XD []) (vr 1)).map (·.2.2.2.2) = [(8, false)] ∧ Goes r (au 1) (vr 1) p [] 1 12 FD eS sS.cm := by
  obtain ⟨_, ZB, _, _, _, c, n, e, I, G, K, _⟩ := goes_pin_inst
  have N : Nd DS FD (· ∈ sS.log) eS sS.cm ZB := ⟨n.node, I.ok, I.lay, e, (append_subset.1 n.calls).1⟩
  obtain ⟨⟨x, pr⟩, ei, k9, ka, kb⟩ : ∃ i ∈ inS, i.1.nt.pk = pkJ o P (au 1) (vr 1) i.1.j ∧ i.1.nt.v ≤ P.MAX ∧
    ∃ l ∈ (leavesM (mbX o eS sS.cm)).take 12, i.1.nt.cm o ∈ l := by decide +kernel
  have k : okS = true := by decide +kernel
  rw [okS, show inS = some (x, pr) from ei, Option.any_some] at k
  dsimp only at k; split at k; swap; cases k
  next pk hr ch y tx ey =>
  simp only [Bool.and_eq_true, contains_iff_mem, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, _⟩ := k
  obtain ⟨i, ok⟩ := ask1_ok (o := o) (P := P) (Hs := HD) (X := XD []) (B := BP) (au := au 1) (vr := vr 1) (r := askS x pr (.thin pk hr ch y tx)) rfl ⟨rfl, (by decide : 1 < P.C), by decide, by decide⟩
    (by rintro _ ⟨⟩; exact ⟨(by decide : (5 : U) ≤ 8), (by decide : 8 ≤ P.MAX), k5, k6, fun q t => by
      simp only [Ver.parent]; erw [k8]; simp [Ver.ends, show q.hd.till = 14 from t.trans k4, XD]⟩) k3 (by rw [k4]; decide)
    fun q a _ _ _ => by simp only [bsP, opnP, a]; exact k7
  obtain ⟨p, b, m⟩ := (ok (i ▸ forall_mem_singleton.2 ⟨k9, ka⟩)).build kD.ok kD.num law box lo
  have f : formC (XD []) (askS x pr (.thin pk hr ch y tx)) (au 1) (vr 1) p aS [] 1 12 ND.sc ⊆ DS := fun _ u =>
    mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 ei, mem_flatMap.2 ⟨_, Option.mem_toList.2 ey, mem_flatMap.2 ⟨p, Option.mem_toList.2 b, u⟩⟩⟩)
  obtain ⟨l, wd⟩ : aS.views.length = 13 ∧ ∀ v ∈ aS.views, v.pairs.length ≤ 2 ^ P.dI := by decide +kernel
  have op := open13 (s := sS) (r := askS x pr (.thin pk hr ch y tx)) (p := p) k4 rfl l wd
  have nd : ((askS x pr (.thin pk hr ch y tx)).ins.map (·.2.cm o)).Nodup := by simp [i]
  have ins : ∀ z ∈ (askS x pr (.thin pk hr ch y tx)).ins, ∃ l ∈ (leavesM (mbX o eS sS.cm)).take 12, z.2.cm o ∈ l := i ▸ forall_mem_singleton.2 kb
  refine ⟨ZB, _, p, c, N, m, f, op, nd, ins, by rw [i]; rfl, rfl, (stays c N m f op nd ins).resolve_right ?_⟩
  rintro ⟨t, j, b, a, g | ⟨y, u, g, _⟩⟩
  · exact g.1 rfl
  · rw [i] at u; cases mem_singleton.1 u; exact ((bal_iff c law (N.facts c) G K).1 (bods_eq ▸ k1)).2 t j b a g
end LedgerRules.Safe.Ex
#print axioms LedgerRules.Safe.Ex.send_inst
#print axioms LedgerRules.Safe.Ex.goes_pin_inst
#print axioms LedgerRules.Safe.Ex.goes_floor_inst
#print axioms LedgerRules.Safe.Ex.stays_inst
