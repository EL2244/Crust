import SeedRecovery.BuildLayout
import SeedRecovery.MemoCodec
import LedgerRules.LivePack
/-! A good ask is built, passes Check with the lines asked, and is signed. Of the hash, only the law on number words is used. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.SeedWallet
open List LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Ver
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (B : Bs W β γ) (r : Ask W β γ) (au vr : W)
def Good (y : Pay W γ × U) : Prop := X.v0 ≤ y.2 ∧ y.2 ≤ P.MAX ∧ match y.1 with
  | .fat s i tx => s.pk ≠ zero o ∧ tx.length = X.t ∧ X.ok s.ek = true ∧ s.es.length = X.V ∧ s.ts.length = X.V ∧ i < X.V
  | .thin pk hr ch z tx => pk ≠ zero o ∧ tx.length = X.t ∧ ∀ q : SReq W, q.hd.till = r.till → X.parent o P Hs B au vr q r.X pk (X.fp o pk hr) ch z = true
structure AskOk : Prop where
  eC : X.C = P.C
  cell : ∀ c ∈ r.cells, c.length = P.C ∧ (c.filterMap Sl.payOf).length ≤ 1 ∧ ∀ y ∈ c.filterMap Sl.payOf, Good o P Hs X B r au vr y
  size : 0 < r.cells.length ∧ r.cells.length * P.C ≤ P.maxN ∧ 3 + r.cells.length * (9 + X.t + X.len) < 65536
  ins : ∀ y ∈ r.ins, y.2.pk = pkJ o P au vr y.1 ∧ y.2.v ≤ P.MAX
  bal : (r.cells.flatten.map Sl.net).sum = r.w.toNat + toInt r.vbal
  vbal : r.vbal ≤ P.MAX ∨ 0 - r.vbal ≤ P.MAX
  w : r.cap ≤ r.w ∧ r.w ≤ P.MAX
  till : X.fit P.branch r.till = true
  coin : r.coin < 2 ^ 256 ∧ (r.coin = 0 → r.ins ≠ [])
  opn : ∀ q : SReq W, q.hd.lane = r.lane → q.hd.branch = P.branch → q.cells.length = r.cells.length → (∀ x ∈ q.cells, x.rho = r.rho o P) → B.opn r.b q r.X = true
def nkOf (j : Nat) : W := (pakV o au vr j).nk
def Ask.all : List (Item W) := r.cells.flatten.zipIdx.map fun a => (r.raw o P X au vr a).res (nkOf o au vr)
def Ask.slot : W × W × U × U := (pkJ o P au vr (X.jF o (X.chg o vr) r.z), X.F o 17 [X.chg o vr, r.z], r.w, r.cap)
/-- what Build gives -/
structure Made (Au : Auth) (p : Plan W) : Prop where
  ok : PlanOk o P p (nkOf o au vr) (r.all o P X au vr) (r.slot o P X au vr) (0 - 1)
  hd : p.q.hd.till = r.till ∧ p.q.hd.coin = r.coin ∧ p.q.hd.lane = r.lane ∧ p.q.hd.vbal = r.vbal
  tr : p.dr.tr = r.tau ∧ p.rho o = r.rho o P
  own : (r.ins ≠ [] → p.q.tau = none) ∧ (p.q.tau = none → p.au = au)
  ins : p.q.acts true = r.ins.map (·.2)
  net : p.q.net o P = toInt r.vbal
  chk : ∃ ls, X.check o P Hs B au vr p.q r.ev = some ls ∧ ls.map Line.view = r.asked o X vr
variable {o P Hs X B r au vr}
theorem chunk_flat {α} : ∀ {L : List (List α)}, (∀ c ∈ L, c.length = P.C) → L.flatten.length = L.length * P.C ∧ ∀ k, chunk P L.flatten k = L.getD k []
  | [], _ => by simp [chunk]
  | c :: L, h => by
    obtain ⟨a, b⟩ := chunk_flat (L := L) fun x m => h x (.tail _ m); have e := h c (.head _)
    refine ⟨by rw [flatten_cons, length_append, a, e, length_cons, Nat.succ_mul, Nat.add_comm], fun k => ?_⟩
    cases k with
    | zero => simp [chunk, ← e]
    | succ k => rw [chunk_succ, flatten_cons, drop_left' e, b]; rfl
theorem mapM_flat {α δ ε} {f : α → Option δ} {g : δ → List ε} {h : α → List ε} : ∀ {l : List α} {es}, l.mapM f = some es → (∀ a ∈ l, ∀ e, f a = some e → g e = h a) →
    es.flatMap g = l.flatMap h
  | [], _, e, _ => by cases e; rfl
  | a :: l, _, e, k => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, u, _, v, rfl⟩ := e; rw [flatMap_cons, flatMap_cons, k a (.head _) y u, mapM_flat v fun b m => k b (.tail _ m)]
theorem net_sum (l : List (Item W)) : sumV ((l.filter (·.1.sp == true)).map (·.1.nt)) - sumV ((l.filter (·.1.sp == false)).map (·.1.nt)) = (l.map Item.net).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases s : a.1.sp <;> simp [sumV, Item.net, s, filter_cons] at ih ⊢ <;> omega
theorem all_sp : ((r.all o P X au vr).filter (·.1.sp)).map (fun a => (a.1.nt, a.2.1, a.2.2.1)) = r.ins.map fun y => (y.2, (pakV o au vr y.1).bl, nkOf o au vr y.1) := by
  unfold Ask.all Ask.ins; generalize r.cells.flatten = l; generalize 0 = k
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases a; exact congrArg (cons _) (ih (k + 1)); exact ih (k + 1); exact ih (k + 1)
theorem all_net : (r.all o P X au vr).map Item.net = r.cells.flatten.map Sl.net := by
  rw [Ask.all, map_map, ← zipIdx_fst Sl.net _ 0]; exact map_congr_left fun ⟨a, _⟩ _ => by cases a <;> rfl
theorem outs_raw : ∀ l : List (Sl W γ × Nat), (∀ y ∈ (l.map (·.1)).filterMap Sl.payOf, Good o P Hs X B r au vr y) → ∃ g : List ((Pay W γ × U) × Nat),
    g.map (·.1) = (l.map (·.1)).filterMap Sl.payOf ∧ ((((l.map fun a => (r.raw o P X au vr a).1).filter fun a => a.vr.isNone && a.sp == false).map (·.nt)).filter (!isVoid o ·)) =
      g.map (r.note o P X vr)
  | [], _ => ⟨[], rfl, rfl⟩
  | (a, i) :: l, h => by
    cases a with
    | pay y v =>
      obtain ⟨g, u, w⟩ := outs_raw l fun y m => h y (.tail _ m)
      have : isVoid o (r.note o P X vr ((y, v), i)) = false := by have := (h _ (.head _)).2.2; cases y <;> simp [isVoid, Ask.note, note, Pay.face, this.1]
      exact ⟨((y, v), i) :: g, congrArg _ u, (filter_cons_of_pos (by show (!isVoid o (r.note o P X vr ((y, v), i))) = true; rw [this]; rfl)).trans (congrArg _ w)⟩
    | inp => exact outs_raw l h
    | void => obtain ⟨g, u, w⟩ := outs_raw l h; exact ⟨g, u, (filter_cons_of_neg (by simp [Ask.raw, isVoid])).trans w⟩
variable (hP : P.Ok) (num : Safe.NumInj o) (L : Safe.SeedWalletLaws.Law o P X) (h : AskOk o P Hs X B r au vr)
include hP h
theorem AskOk.draft : (r.draft o P X au vr).items (nkOf o au vr) = r.all o P X au vr ∧ DraftOk o P (r.draft o P X au vr) (nkOf o au vr) := by
  have e : (r.draft o P X au vr).items (nkOf o au vr) = r.all o P X au vr := by simp [Draft.items, Ask.draft, Ask.all, filterMap_map, Function.comp_def]
  have ln := (chunk_flat fun c m => (h.cell c m).1).1; have sz := h.size; have := hP.sum.2; have := Nat.mul_pos sz.1 hP.C.1
  have la : (r.all o P X au vr).length = r.cells.flatten.length := by rw [Ask.all, length_map, length_zipIdx]
  refine ⟨e, ⟨?_, fun z => ?_, fun z => ?_, ?_, h.vbal, rfl, rfl, h.w, ⟨(by decide : 0 < 65536), h.coin.1⟩, .inr (.inl (Ver.fit_till h.till))⟩, ?_⟩ <;> try rw [e]
  · rw [la]; simp only [Ask.draft, Ask.hd, UInt64.toNat_ofNat']; omega
  · have z : r.coin = 0 := z
    obtain ⟨y, l, ey⟩ := exists_cons_of_ne_nil (h.coin.2 z)
    obtain ⟨a, ma, ea⟩ := mem_filterMap.1 (show y ∈ r.ins from ey ▸ .head _); obtain ⟨i, ei⟩ := getElem?_of_mem ma
    refine any_eq_true.2 ⟨_, mem_map_of_mem (a := (a, i)) (mem_zipIdx_iff_getElem?.2 ei), ?_⟩
    cases a <;> cases ea; simp [Ask.raw, Raw.res, Ask.gr, z, ey]
  · exact ite_eq_right (bne_iff_ne.1 z)
  · rw [all_net, h.bal]; simp only [Ask.draft, Ask.hd, toInt]; split <;> omega
  · refine forall_mem_map.2 fun ⟨a, i⟩ m => ?_
    have m : a ∈ r.cells.flatten := mem_zip1 m
    cases a with
    | inp j n =>
      have k := h.ins (j, n) (mem_filterMap.2 ⟨_, m, rfl⟩)
      exact ⟨fun _ => k.2, fun _ => by have := k.1; rw [pkJ, PK.pk, ChainCircuits.u_on o hP.on] at this; exact this, nofun,
        fun t => ⟨rfl, (beq_iff_eq.1 (Bool.and_eq_true_iff.1 t).2).symm⟩, rfl⟩
    | pay y v => obtain ⟨c, mc, m⟩ := mem_flatten.1 m; exact ⟨fun _ => ((h.cell c mc).2.2 (y, v) (mem_filterMap.2 ⟨_, m, rfl⟩)).2.1, nofun, fun _ => rfl, nofun, rfl⟩
    | void => exact ⟨fun _ => UInt64.zero_le, nofun, fun _ => rfl, nofun, rfl⟩
include num L
theorem AskOk.build (Au low) : ∃ p, r.build o P Hs Au X B au vr low = some p ∧ Made o P Hs X B r au vr Au p := by
  obtain ⟨ei, dk⟩ := h.draft hP; obtain ⟨ln, ck⟩ := chunk_flat fun c m => (h.cell c m).1
  have la : r.cells.flatten.length = (r.draft o P X au vr).acts.length := by simp only [Ask.draft, length_map, length_zipIdx]
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 (close_some (o := o) (Au := Au) (low := low) hP (dk.n.1 ▸ dk.n.2.1) (Perm.refl (range (r.draft o P X au vr).acts.length)))
  obtain ⟨ok, dr, _, hd, _, ta⟩ := close_ok hP dk ep
  rw [Draft.all, range_join, ← Draft.items, ei] at ok; rw [ei] at ta
  replace ok : PlanOk o P p (nkOf o au vr) (r.all o P X au vr) (r.slot o P X au vr) (0 - 1) := ok
  have lall : (r.all o P X au vr).length = r.cells.length * P.C := by rw [Ask.all, length_map, length_zipIdx, ln]
  have lc : p.q.cells.length = r.cells.length := by
    have := hP.C.1; rw [ok.len, lall, Par.cells, Nat.add_sub_assoc this, Nat.add_comm, Nat.add_mul_div_right _ _ this, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have tl : p.q.hd.till = r.till := by rw [hd]; rfl
  have rh : p.rho o = r.rho o P := by rw [Plan.rho, dr]; rfl
  have ce : ∀ k x, p.q.cells[k]? = some x → ∃ pv, ChainCircuits.CellOk o P p (r.all o P X au vr) (r.slot o P X au vr) k x pv := fun k x e =>
    let ⟨_, pv, _, b⟩ := ok.has (List.getElem?_eq_some_iff.1 e).1; ⟨pv, ok.cell k x pv e b⟩
  have key : ∀ a ∈ (p.q.cells.zip r.ev.ys).zipIdx, ∃ e, X.cellE o P Hs B au vr p.q r.X a = some e ∧ e.2.map Line.view = ((r.cells.getD a.2 []).filterMap Sl.payOf).map fun y =>
      let f := Pay.face o X vr (zero o) y.1; (a.2, f.1, f.2.1, f.2.2.2, y.2, y.1.isFat) := fun ⟨⟨x, y⟩, k⟩ m => by
    obtain ⟨ex, ey⟩ := getElem?_zip_eq_some.1 (mem_zipIdx_iff_getElem?.1 m)
    obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 (getElem?_map ▸ ey :)
    obtain ⟨_, co⟩ := ce k x ex; obtain ⟨_, one, gd⟩ := h.cell c (mem_of_getElem? ec)
    have e1 : (chunk P r.cells.flatten.zipIdx k).map (·.1) = c := by rw [← chunk_map, zipIdx_map_fst, ck]; simp [show r.cells[k]? = some c from ec]
    obtain ⟨g, g1, g2⟩ := outs_raw (chunk P r.cells.flatten.zipIdx k) (e1 ▸ gd)
    have e2 : (outsOfCell x).filter (!isVoid o ·) = g.map (r.note o P X vr) := by rw [← g2, outsOfCell, co.acts, Ask.all, chunk_map, map_map]; rfl
    rw [e1] at g1; simp only [getD_eq_getElem?_getD, show r.cells[k]? = some c from ec, Option.getD_some, cellE, e2, ← g1] at one gd ⊢
    match g, one, gd with
    | [], _, _ => simp
    | [((y, v), i)], _, gd =>
      obtain ⟨a, _, b⟩ := gd _ (.head _)
      have : X.payOk o P Hs B au vr p.q r.X (r.note o P X vr ((y, v), i)) y = true := by
        dsimp only at a; cases y <;> dsimp only at b <;> simp [payOk, Ask.note, note, Pay.face, a, b, tl]
      simp only [map_cons, map_nil, head?_cons, Option.map_some, this, ite_true]
      exact ⟨_, rfl, by cases y <;> rfl⟩
  obtain ⟨es, ee⟩ := Option.isSome_iff_exists.1 (mapM_isSome fun a m => let ⟨_, u, _⟩ := key a m; Option.isSome_iff_exists.2 ⟨_, u⟩)
  have le : es.length = r.cells.length := by simp [(mapM_idx ee).1, lc, Ask.ev]
  have cg := ok.chg hP
  generalize em : X.put o (X.rcd o (X.chg o vr) (p.change o (r.slot o P X au vr)).psi [putV o (p.change o (r.slot o P X au vr)).v, r.z]) (es.map (·.1)) = m
  have lm : m.length < 65536 := by
    have s := (put_get (X := X) num (rc := X.rcd o (X.chg o vr) (p.change o (r.slot o P X au vr)).psi [putV o (p.change o (r.slot o P X au vr)).v, r.z]) (es := es.map (·.1))
      (by simp [rcd]) (forall_mem_map.2 fun e u => by
        obtain ⟨k, u⟩ := getElem?_of_mem u; obtain ⟨⟨⟨_, _⟩, _⟩, _, v⟩ := (mapM_idx ee).2 k e u; exact ((cellE_ok L v).wf L).1)).1
    simp only [em, shape, L.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, sizes, length_map, le, sum_cons, sum_nil] at s
    have f : (tys o r.cells.length m).count true ≤ r.cells.length := Nat.le_trans count_le_length (by simp [tys]; omega)
    have := Nat.mul_le_mul_right (4 + X.len) f; have := h.size.2.2
    simp only [Nat.mul_add] at *; omega
  have ia : p.q.acts true = r.ins.map (·.2) := by
    have := congrArg (map (·.1)) (all_sp (o := o) (P := P) (X := X) (r := r) (au := au) (vr := vr)); rw [ok.acts hP]; simpa [Function.comp_def] using this
  refine ⟨p.withMemo m, by simp only [Ask.build, la, ep, cg, ee, em, Option.bind_eq_bind, Option.bind_some, Option.pure_def], ok.withMemo _ _ lm,
    ⟨tl, show p.q.hd.coin = _ by rw [hd]; rfl, show p.q.hd.lane = _ by rw [hd]; rfl, show p.q.hd.vbal = _ by rw [hd]; rfl⟩, ⟨show p.dr.tr = _ by rw [dr]; rfl, rh⟩,
    ⟨fun n => ta.elim (·.2.1) fun t => (n (map_eq_nil_iff.1 (by rw [← ia, ok.acts hP, filter_eq_nil_iff.2 fun a m => by simp [t.1 a m]]; rfl))).elim,
      fun n => ta.elim (·.2.2) fun t => nomatch n.symm.trans t.2.1⟩, ia, ?_, es.flatMap (·.2), ?_, ?_⟩
  · show p.q.net o P = _
    rw [SReq.net, ok.acts hP, ok.acts hP, net_sum, all_net, h.bal, cg]; simp [sumV, Plan.change, Ask.slot]; omega
  · have a1 : (p.withMemo m).q.chg o P = _ := cg
    have a2 : ((p.withMemo m).q.cells.zip r.ev.ys).zipIdx.mapM (X.cellE o P Hs B au vr (p.withMemo m).q r.ev.X) = some es := ee
    have a3 := h.opn (p.withMemo m).q (show p.q.hd.lane = _ by rw [hd]; rfl) ok.branch lc fun x u => by
      obtain ⟨k, u⟩ := getElem?_of_mem u; obtain ⟨_, c⟩ := ce k x u; exact c.rho.1.trans rh
    simp only [check, a1, a2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, gd, and_true, exists_const, Bool.and_eq_true, L.on,
      Bool.false_or, beq_iff_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok.lo, ok.lenAs.symm⟩, ?_⟩, (length_map ..).trans lc.symm⟩, a3⟩, by rw [← h.till, ← tl, ← ok.branch]; rfl⟩, ?_⟩, all_eq_true.2 fun x u => ?_⟩, rfl⟩, em.symm⟩
    · show p.q.plain = true
      rw [SReq.plain, ← all_flatMap, ok.flat hP, all_map]; exact all_eq_true.2 fun a u => by simp [(ok.item a u).nv]
    · exact ok.n.1.trans (by rw [lall, h.eC, Nat.mul_comm]; exact congrArg _ lc.symm)
    · obtain ⟨k, u⟩ := getElem?_of_mem u; obtain ⟨_, c⟩ := ce k x u; obtain ⟨ex, b, l⟩ := c.blinds
      have := chunk_le P (r.all o P X au vr) k; simp [b, l, h.eC]; omega
  · rw [map_flatMap, mapM_flat ee fun a u e v => let ⟨_, x, y⟩ := key a u; Option.some.inj (x.symm.trans v) ▸ y, Ask.asked, range_eq_range',
      show r.cells.length = (p.q.cells.zip r.ev.ys).length by simp [lc, Ask.ev], ← zipIdx_map_snd 0, flatMap_map]
omit num L h in
/-- the device, running Check, signs it -/
theorem Made.sign {Au p sd} (m : Made o P Hs X B r au vr Au p) (e : Au.au o sd = au) : ChainCircuits.sign o P Au (fun _ q => (X.check o P Hs B au vr q r.ev).isSome) sd p.q =
    some (p.q.display o P, if p.q.tau.isNone then [(p.au, p.q.msg o P)] else []) :=
  m.ok.sign hP (fun t => (m.own.2 t).trans e.symm) (Int.le_of_eq (m.net.trans (by rw [m.hd.2.2.2]))) fun _ => let ⟨_, u, _⟩ := m.chk; by rw [u]; rfl
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.AskOk.build
#print axioms LedgerRules.ChainCircuits.SeedWallet.Made.sign
