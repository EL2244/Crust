import SeedRecovery.GoodAsk
import SeedRecovery.LiveBranches
import SeedRecovery.RootBindsBodies
/-! A made plan has a form at any live anchor and fee, which the node takes beside any native leaves, unless an input or the coin is gone. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Ver Fam
variable {W β γ : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : Ver W} {B : Bs W β γ} {r : Ask W β γ} {au vr : W} {Au Au' : Auth} {p : Plan W}
  {N : Slot o P Hs} {D : List (Call W)} {spent : Note W → Prop} {used : Nat → Prop} {a : Arch W (Hs.S W)} {sig : Rows W} {fee n : Nat}
variable (X r au vr p a sig fee n) in
/-- the calls of one form -/
def formC (N : SC o P Hs) : List (Call W) :=
  Safe.hdC o p.q.hd ++ ChainCircuits.planC o P N.nfC p (r.all o P X au vr) (r.slot o P X au vr) (.ofNat (P.x n)) fee ++ saltC o r.ck r.cells.flatten.length ++
  r.ins.flatMap (fun y => heldC N (pakV o au vr y.1) y.2 (P.x a.views.length)) ++
  (((prove o P Hs a (nkOf o au vr) p sig fee n).map (·.2)).getD []).flatMap fun | .own f w => witC N (f, w) | _ => []
variable (r au vr Au p a sig fee n) in
/-- deadlines, age cap, fee cap, signature, room, view width -/
structure Open (law : ChainCircuits.Law o P Hs) : Prop where
  le : n ≤ a.views.length
  till : a.views.length ≤ r.till.toNat
  age : a.views.length ≤ Hs.exp (P.x n)
  cap : ∀ ps : Ps W, ps.length = P.C → (∀ u ∈ ps, u.1 = true → ∃ y ∈ r.ins,
    u.2 = ((pakV o au vr y.1).mkk o P y.2, birth o P ((a.find o P n (y.2.cm o)).getD []))) → law.cap (P.x n) ps
  fee : fee ≤ r.cap.toNat
  sig : sig.map Row.shape = Au.shape ∧ P.ok (Au.met (val o) p.au (p.q.msg o P) sig) = true
  room : a.views.length + 1 < 2 ^ P.dH
  wide : ∀ v ∈ a.views, v.pairs.length ≤ law.wide
variable (o P r au vr Au p a sig fee n) in
/-- the prover answers with y; each fact is true, S on the one signed message; the floor rule's rows exist if tau names a root below the anchor; the node takes y -/
structure Form (y : ChainCircuits.Ent W) (tab : List (Fact W × Wit W)) : Prop where
  hd : y.1.toHd = p.q.hd ∧ y.1.fee.toNat = fee ∧ y.1.leaves.length ≤ P.maxN + 1
  pv : prove o P Hs a (nkOf o au vr) p sig fee n = some ([y], tab.map fun y => .own y.1 y.2)
  cover : y.1.facts o P y.2.2 = tab.map (·.1)
  tru : ∀ x ∈ tab, True1 o P Hs Au (· = (p.au, p.q.msg o P)) x
  flr : ∀ g k s, g ≤ P.dH → 0 < k → k * 2 ^ g ≤ n → r.tau = o.H DomainTagNumber.fl [s, rtOf o P a.leaves (k * 2 ^ g)] → ∀ x ls w, (.v x, .v ls w) ∈ tab →
    ∃ u : FRow W Bool, u.p.length + g = P.dH ∧ P.ok (flr (val o) x w u) = true
  node : ∀ ms, (y.1.leaves ++ ms).length ≤ P.room → ∃ s', apply o P Hs a.st [[y]] ms = .ok s'
theorem Made.spend (m : Made o P Hs X B r au vr Au' p) {i} (h : i ∈ r.all o P X au vr) (s : i.1.sp = true) :
    ∃ y ∈ r.ins, i.1.nt = y.2 ∧ i.key o P p.au = (pakV o au vr y.1).mkk o P y.2 ∧ (P.Ok → y.2.pk = (pakV o au vr y.1).pk o P) := by
  obtain ⟨y, my, e⟩ := mem_map.1 (all_sp (P := P) (X := X) (r := r) ▸ mem_map_of_mem (f := fun a : Item W => (a.1.nt, a.2.1, a.2.2.1)) (mem_filter.2 ⟨h, s⟩))
  simp only [Prod.mk.injEq] at e; have u := m.own.2 (m.own.1 (ne_nil_of_mem my))
  exact ⟨y, my, e.1.symm, by rw [Item.key, ← e.1, ← e.2.1, ← e.2.2, u]; rfl, fun hP => by
    rw [e.1, (m.ok.item i h).pk s, ← e.2.1, ← e.2.2, u, PK.pk, ChainCircuits.u_on o hP.on]; rfl⟩
theorem Made.form (m : Made o P Hs X B r au vr Au' p) {law : ChainCircuits.Law o P Hs} (c : ArchOk o P Hs a) (cx : Cx o P D) (H : Guard Au N D a.leaves a.views spent used)
    (cD : ancsC o P a.ancs ⊆ D) (vD : formC X r au vr p a sig fee n N.sc ⊆ D) (op : Open r au vr Au p a sig fee n law) (nd : (r.ins.map (·.2.cm o)).Nodup)
    (ins : ∀ y ∈ r.ins, (∃ l ∈ a.leaves.take n, y.2.cm o ∈ l) ∧ ¬ spent y.2) (coin : r.coin = 0 ∨ ¬ used r.coin) : ∃ y tab, Form o P r au vr Au p a sig fee n y tab := by
  have hP := cx.ok; have le := op.le; have b := m.ok
  obtain ⟨an, e⟩ : ∃ an, a.ancs[n]? = some an := ⟨_, getElem?_eq_getElem (by rw [c.spec.anc.len]; omega)⟩
  obtain ⟨o1, o2, _⟩ := c.spec.anc.opn n an e
  simp only [formC, append_subset] at vD
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := vD
  have d4 : ∀ y ∈ r.ins, heldC N.sc (pakV o au vr y.1) y.2 _ ⊆ D := fun y m _ g => d4 (mem_flatMap.2 ⟨y, m, g⟩)
  have d6 := fun y m => (append_subset.1 (d4 y m)).1
  have un := fun y m pk => (ins y m).1.elim fun _ g => c.unspent H (d4 y m) pk (mem_of_mem_take g.1) g.2 (ins y m).2
  obtain ⟨ws, hw, hR⟩ := c.wits (Au := Au) hP law b e (sig := sig) (fee := fee)
    (fun a u t => let ⟨y, my, g, _⟩ := m.spend u t; g ▸ (ins y my).1)
    (fun a u t w l => let ⟨y, my, _, k, pk⟩ := m.spend u t; k ▸ (un y my (pk hP)).1 w (by have := P.x_mono le; omega))
    (fun k ex hl => op.cap _ (by rw [psOf_length, hl]; have := chunk_le P (r.all o P X au vr) k; omega) fun u mu t =>
      let ⟨i, mi, si, e⟩ := psOf_mem o P mu t; let ⟨y, my, g, j, _⟩ := m.spend (chunk_sub P _ k mi) si; ⟨y, my, by rw [e, g, j]⟩)
    (UInt64.le_iff_toNat_le.2 (Nat.le_of_lt_succ (UInt64.toNat_lt _))) op.fee op.sig op.wide
  have fl : fee < UInt64.size := Nat.lt_of_le_of_lt op.fee r.cap.toNat_lt
  have pv : prove o P Hs a (nkOf o au vr) p sig fee n = some ([(p.body o P Hs (P.x n) fee ws, n, an.word o P)],
      (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws).map fun y => .own y.1 y.2) := by
    simp only [prove, e, Option.bind_some, proveWith_eq, hw, Option.filter, o1, Option.map_some, ite_true, Bool.and_self, fl, decide_true,
      (vOk_iff o P Hs Au).2 fun k w m => (hR k w m).1,
      b.live hw fun a u t => let ⟨y, my, _, k, pk⟩ := m.spend u t; k ▸ (un y my (pk hP)).2]
  have nd := b.nodup (N := N.toSound) cx.nc hP hw (P.x n) fee (o1 ▸ d2) (by
    have s1 : (((r.all o P X au vr).filter (·.1.sp)).map (·.1.nt.psi)).Nodup := by
      have := congrArg (map (·.1.psi)) (all_sp (o := o) (P := P) (X := X) (r := r) (au := au) (vr := vr)); simp only [map_map] at this
      refine this ▸ pairwise_map.2 ((pairwise_map.1 nd).imp_of_mem fun {y y'} u u' ne g => ne ?_)
      obtain ⟨_, ml, v⟩ := (ins y u).1; obtain ⟨_, ml', v'⟩ := (ins y' u').1
      exact H.psi (d6 y u) (mem_of_mem_take ml) v (d6 y' u') (mem_of_mem_take ml') v' g
    have s2 : (r.all o P X au vr).Pairwise fun i j => i.1.sp = false → j.1.sp = false → i.2.2.1 ≠ j.2.2.1 := by
      have ln := b.n.2.2; have := hP.sum.2; rw [Ask.all, length_map, length_zipIdx] at ln
      have g : ∀ y : Sl W γ × Nat, ((r.raw o P X au vr y).res (nkOf o au vr)).1.sp = false → ((r.raw o P X au vr y).res (nkOf o au vr)).2.2.1 = ChainCircuits.coin o r.ck (4 * y.2 + 2) :=
        fun ⟨y, _⟩ => by cases y; nofun; exact fun _ => rfl; exact fun _ => rfl
      refine pairwise_map.2 ((zip_pw _ 0).imp_of_mem fun {i j} mi mj ne u v q => ne ?_)
      have li := (List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 mi)).1; have lj := (List.getElem?_eq_some_iff.1 (mem_zipIdx_iff_getElem?.1 mj)).1
      rw [g i u, g j v] at q
      have := congrArg UInt64.toNat (cx.num.n (cx.two (d3 (mem_map_of_mem (mem_range.2 li))) (d3 (mem_map_of_mem (mem_range.2 lj))) q).2)
      simp only [UInt64.toNat_ofNat'] at this; omega
    refine pairwise_map.2 (((pairwise_filter.1 (pairwise_map.1 s1)).and s2).imp_of_mem fun {i j} mi mj g q => ?_)
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    cases s : i.1.sp
    · have s' := q1 ▸ s
      have k : ∀ {i}, i ∈ r.all o P X au vr → i.1.sp = false → (DomainTagNumber.pad, [p.rho o, i.2.2.1]) ∈ D := fun u s =>
        d2 (.tail _ (.tail _ (mem_flatMap.2 ⟨_, u, by simp [ChainCircuits.itemC, s]⟩)))
      exact g.2 s s' (cx.two (k mi s) (k mj s') (((b.item i mi).psi s).symm.trans (q2.trans ((b.item j mj).psi s')))).2
    · exact g.1 s (q1 ▸ s) q2)
  have nt := b.native (Hs := Hs) (ws := ws) (P.x n) fee (by have := (c.small hP le).2; omega)
  have ok : BodyOk o P Hs a.ancs a.views.length (p.body o P Hs (P.x n) fee ws, n, an.word o P) :=
    ⟨(b.count hP hw _ _).1, nd, nt.1, nt.2.1, .inr (by rw [nt.2.2.1, m.hd.1]; exact op.till), Nat.le_of_eq nt.2.2.2, ⟨an, e, rfl⟩, nt.2.2.2.symm ▸ op.age, b.short hP⟩
  have fc := b.facts (Hs := Hs) hP hw (P.x n) fee n (an.word o P)
  simp only [Pack.facts, flatMap_cons, flatMap_nil, append_nil] at fc
  rw [pv] at d5
  have wd : ∀ g ∈ (p.body o P Hs (P.x n) fee ws).facts o P (an.word o P), Wd Au N (fun _ => True) D
      (lookIn (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws)) g := fun g m => by
    obtain ⟨y, l, my⟩ := lookIn_some (fc ▸ m)
    refine ⟨y, l, ?_, fun _ u => d5 (mem_flatMap.2 ⟨_, mem_map_of_mem my, u⟩), fun _ _ _ _ => trivial⟩
    obtain ⟨k, w, mw, u | u⟩ := (mem_tabOf o P).1 my <;> cases u <;> simp [hR k w mw]
  obtain ⟨bz, az⟩ := wb_ok (id := 0) cx c.spec.anc (by have := op.room; omega) cD c.root ok le d1 wd
  have hl : ∀ (k : Nat) w, ws[k]? = some w → ∃ ls, lookIn (tabOf o P (p.body o P Hs (P.x n) fee ws) (an.word o P) ws)
      (.v ((p.body o P Hs (P.x n) fee ws).vpub o P (an.word o P) k)) = some (.v ls w.1) := fun k w mw => by
    obtain ⟨y, l, my⟩ := lookIn_some (mem_map_of_mem ((mem_tabOf o P).2 ⟨k, w, mw, .inl rfl⟩))
    exact ⟨[], b.own hP hw _ _ (nodup_cons.1 nd).2 mw y my ▸ l⟩
  refine ⟨(p.body o P Hs (P.x n) fee ws, n, an.word o P), _, ⟨rfl, Nat.mod_eq_of_lt fl, (b.count hP hw _ _).2.1⟩, pv, fc, fun x u => ?_, fun g k s gd k0 kn tau x ls w u => ?_, fun ms fit =>
    c.accepts hP law H (fun _ => _) (forall_mem_singleton.2 ⟨rfl, rfl, b.wb_real hP hw hl, bz, az, ok, fun i g => ?_, m.hd.2.1 ▸ coin⟩) (pairwise_singleton ..) op.room
      (by simpa [Blk.leaves] using fit) (by simp [Pack.one])⟩
  · obtain ⟨k, w, mw, rfl | rfl⟩ := (mem_tabOf o P).1 u
    · exact ⟨by rw [(hR k w mw).1]; rfl, nofun⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, ew⟩ := (b.wits_inv hw).2 k w mw
      exact ⟨by rw [(hR k w mw).2]; rfl, by rintro _ _ ⟨⟩ ⟨⟩; rw [ew]; rfl⟩
  · obtain ⟨j, v, mw, u | u⟩ := (mem_tabOf o P).1 u <;> cases u
    obtain ⟨cc, pv, ex, rows, hc, hp, hb, hl, _, _, rfl⟩ := (b.wits_inv hw).2 j v mw
    have cl := clr_eq hP.on (w := (witOf o P p an (a.find o P n) sig rows j cc pv (chunk P (r.all o P X au vr) j) ex).1) (gr := p.dr.gr) (rg := True)
      (b.vpub_g (Hs := Hs) hP hw (P.x n) fee (an.word o P) j hl) rfl fun i u => by simpa only [witOf, (b.cell j cc pv hc hp).rho.1] using b.item i (chunk_sub P _ j u)
    cases q : ((j == 0 && p.q.hd.coin != 0) || (chunk P (r.all o P X au vr) j).any (·.2.2.2))
    · exact ⟨⟨s, s, false, replicate (P.dH - g) (false, s)⟩, by simp; omega, by simp only [Par.ok, ChainCircuits.flr, cl.trans q]; simp [Chk.ok]⟩
    · have sm := (c.small hP le).1
      refine rows_live hP.on gd (xs := (a.views.take n).map View.root) (s := s) k0 (by simp; omega) ?_ o2 ?_
      · rw [← Nat.sub_add_cancel gd, Nat.pow_add] at sm; exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt kn sm))
      · simp only [witOf, q, ite_true, m.tr.1, tau, map_take, take_take, c.root, Nat.min_eq_left kn, rtOf, rt2, AppendTrees.root2, ChainCircuits.root_eq, funext (ChainCircuits.root_eq o DomainTagNumber.nd P.dI)]; rfl
  · obtain ⟨j, mj, rfl⟩ := mem_map.1 (b.wb_ins hP hw hl g); obtain ⟨y, my, u, _⟩ := m.spend (mem_filter.1 mj).1 (mem_filter.1 mj).2
    exact u ▸ (ins y my).2
theorem guardY (cx : Cx o P D) {Sg lv vs Z M ex t} {F : Fam o P Hs} (H : F.OkY Sg D lv vs Z M ex) (e : vs.length = t) : Guard (F.Au t) (F.N t) D lv vs
    (fun n => ∃ z ∈ Z, n ∈ (F.mv z).ins) fun u => ∃ z ∈ Z, z.b.coin = u := e ▸
  have H' : F.OkY (fun _ => True) D lv vs Z M ex := { H with body := fun z m => ⟨(H.body z m).1.weak fun _ _ => trivial, (H.body z m).2⟩ }
  have dn : ∀ {t z}, Anch o (F.at' t) (upH Hs (F.h t)) lv vs z → Anch o P Hs lv vs z := fun an k l =>
    let ⟨n, a, b, c, d, sn, r, e⟩ := an k l; ⟨n, a, b, c, d, sn, run_down r, e⟩
  { rng oc ml m := let ⟨_, _, _, g⟩ := H.leaf_made cx oc ml m; g.2.2.2
    psi oc ml m oc' ml' m' g := by
      obtain ⟨t, u, mu, e1, e2, _⟩ := H.leaf_made cx oc ml m
      obtain ⟨t', u', mu', e1', e2', _⟩ := H.leaf_made cx oc' ml' m'
      rw [← e1, ← e1', H.psi cx mu mu' (by rw [e2, e2', g])]
    burn oc pk ml m q md e := H.noBurn cx oc pk ml m (F.nf _ ▸ q) md e
    block t b an mg md e nv := by
      rw [← t] at b nv ⊢
      obtain ⟨y, my, h⟩ := H'.noRoadblock cx b (dn an) mg md e nv
      exact h.imp (fun ⟨n, a, b⟩ => ⟨n, a, y, my, b⟩) fun ⟨a, b⟩ => ⟨a, y, my, b⟩
    cross {z z' _ _ _} t b an t' b' an' mg mg' e e' nv := by
      have b : F.B (fun _ => True) D z := by rw [← t] at b; exact b
      have b' : F.B (fun _ => True) D z' := by rw [← t'] at b'; exact b'
      obtain ⟨_, q, q'⟩ := (H'.word_share cx b (dn an) b' (dn an') mg mg' e e').resolve_right fun v => nv (t ▸ v.1)
      have := H'.root_cases cx b (dn an) b' (dn an') q q'
      simp only [Fam.mv, t, t'] at this; exact this
    shows oc pk := fun ⟨_, mz, m⟩ => let ⟨_, ma, e⟩ := mem_map.1 m
      (H.spent_shows cx oc pk mz ma (e ▸ (note_cm (mem_filter.1 ma).2).symm)).imp fun _ g => ⟨g.1, g.2.2⟩ }
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.Made.form
#print axioms LedgerRules.ChainCircuits.SeedWallet.guardY
