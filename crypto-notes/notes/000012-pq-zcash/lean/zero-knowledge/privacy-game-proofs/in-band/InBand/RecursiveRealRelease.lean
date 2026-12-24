import InBand.RecursiveServedShape
import InBand.RecursivePlanEvidence
/-! The play on terms, evaluated, is the real game unless it stops: release, forms, openings -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {ω : K Tag Nat → Nat} {s t : Bool}
  {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ET" => envT (U := U) S (rsOf ω U)
local notation "ER" => envR (U := U) S ω
local notation "EV" => Tm.ev ω
def DenS (ω : K Tag Nat → Nat) (t : Bool) {α} (m : M α) (Q : α → Prop) : Prop :=
  (∀ k, (m k).run ω = t) ∨ ∃ a, Q a ∧ Den ω m a
theorem DenS.of {α} {m : M α} {Q a} (d : Den ω m a) (q : Q a) : DenS ω t m Q := .inr ⟨a, q, d⟩
theorem DenS.bind {α β} {m : M α} {f : α → M β} {Q} {R : β → Prop} (a : DenS ω t m Q) (b : ∀ x, Q x → DenS ω t (f x) R) :
    DenS ω t (m >>= f) R := by
  rcases a with a | ⟨x, q, d⟩
  · exact .inl fun k => a _
  · exact (b x q).imp (fun g k => (d _).trans (g k)) fun ⟨y, r, g⟩ => ⟨y, r, d.bind g⟩
theorem DenS.den {α β} {m : M α} {f : α → M β} {x} {R : β → Prop} (a : Den ω m x) (b : DenS ω t (f x) R) : DenS ω t (m >>= f) R :=
  (DenS.of (Q := (· = x)) a rfl).bind fun _ e => e ▸ b
theorem DenS.need (c : Bool) : DenS ω t (need t c) fun _ => c := by
  cases c; exacts [.inl fun _ => rfl, .of (.pure rfl) rfl]
theorem DenS.needAll {α} {f : α → M Bool} (g : α → Bool) {l} (d : ∀ a ∈ l, Den ω (f a) (g a)) :
    DenS ω t (needAll t f l) fun _ => ∀ a ∈ l, g a :=
  .den (Den.each g l d) (by simpa using DenS.need (ω := ω) (t := t) ((l.map g).all id))
theorem DenS.got {α β} {x : Option α} {y} {f : α → M β} {Q} (e : x = some y) (b : DenS ω t (f y) Q) :
    DenS ω t (got t x >>= f) Q := e ▸ .den (.pure rfl) b
theorem DenS.imp {α} {m : M α} {Q Q'} (a : DenS ω t m Q) (g : ∀ x, Q x → Q' x) : DenS ω t m Q' :=
  a.imp_right fun ⟨x, q, d⟩ => ⟨x, g x q, d⟩
theorem DenS.each {α β} {f : α → M β} {Q : α → β → Prop} : ∀ l : List α, (∀ a ∈ l, DenS ω t (f a) (Q a)) →
    DenS ω t (each f l) (List.Forall₂ Q l)
  | [], _ => .of (.pure rfl) .nil
  | a :: l, g => (g a (.head _)).bind fun _ q => (DenS.each l fun b m => g b (.tail _ m)).bind fun _ q' =>
      .of (.pure rfl) (.cons q q')
def EOk (P : Params) (S : PrunedLedger.Scheme Nat) (ω : K Tag Nat → Nat) (e : Entry U T) : Prop :=
  DecEq (Tm.ev ω) .h (Hω ω) ((envT S (rsOf ω U)).K e.a) e.q e.z e.dec id ∧ Ok' P (Hω ω) ((envR S ω).K e.a) (e.q.map (Tm.ev ω))
section
variable {e : Entry U T} (ok : EOk P S ω e)
include ok
theorem EOk.eff : (e.eff P ET).map (EV) = (e.ev ω).eff P ER := by
  simp only [Entry.eff, Entry.plan, Entry.ev, ← K_map]; exact homω.eff ok.1 _
theorem EOk.cells : (e.plan P ET).cells.map (Cell.map (EV)) = ((e.ev ω).plan P ER).cells := by
  simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.cells ok.1 _
theorem EOk.cell (j) : (e.cell P ET j).map (EV) = (e.ev ω).cell P ER j := by
  simp only [Entry.cell, Entry.ev, ← K_map]; exact homω.pcell ok.1 _
theorem EOk.msg : ((e.plan P ET).run.msg .h).ev ω = ((e.ev ω).plan P ER).run.msg (Hω ω) := by
  simp only [Entry.plan, Entry.ev, ← K_map]; exact homω.msg ok.1 _
theorem EOk.change (fee) : (e.change P ET fee).map (EV) = (e.ev ω).change P ER fee := by
  simp only [Entry.change, Note.map, homω.a, ok.eff, co_ev]; simp [Entry.ev, Req.map, Req.c, Req.n]
theorem EOk.out (i) : (e.out ET i).map (Note.map (EV)) = (e.ev ω).out ER i := by
  have : (rho Tm.h ((ET).K e.a) e.q e.z e.dec).ev ω = rho (ER).H ((ER).K e.a) (e.ev ω).q (e.ev ω).z id := by
    simp only [Entry.ev, ← K_map]; exact homω.rho ok.1
  simp only [Entry.out, Option.map_map, Function.comp_def, Note.map, show (ET).H = Tm.h from rfl, homω.h, co_ev,
    List.map_cons, List.map_nil, this]
  simp [Entry.ev, Req.map, Function.comp_def]; rfl
theorem EOk.pairs (ep) : (e.pairs P ET ep).map (fun p => (p.1.ev ω, p.2.ev ω)) = (e.ev ω).pairs P ER ep := by
  simp only [Entry.pairs, ← ok.cells, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    show (ET).H = Tm.h from rfl, homω.pair, Cell.map]; rfl
end
variable (S ω) in
abbrev NT.full (x : NT U) : Full Nat := ((envR S ω).K x.a).full (Hω ω) x.k (x.N.map (Tm.ev ω))
theorem nf_ev (x : NT U) (f) : (tm P ET (x.nf f)).ev ω = (x.full S ω).nf (Hω ω) f := by
  simp only [NT.nf, tm, tm0, show (ET).H = Tm.h from rfl, homω.nf, homω.full, K_map]; rfl
variable (P S ω) in
abbrev Unsp (ch : Chain) (x : NT U) : Prop :=
  ∀ f ∈ List.range (ep P ch.length + 1), (x.full S ω).nf (Hω ω) f ∉ 0 :: ch.flatten.flatMap Form.shows
theorem DenOf.unspentT (ch x) : Den ω (unspentT P ET ch x) (decide (Unsp P S ω ch x)) :=
  (Den.each _ _ fun _ _ => .memW _ _).bind (.pure (by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.any_eq_false, List.forall_mem_map, id, decide_eq_true_eq, nf_ev]))
variable (P S ω) in
structure Good (L : Chain) (x : NT U) (b : Nat) : Prop where
  v : x.N.v ≤ P.M
  pk : (x.N.map (Tm.ev ω)).pk = (x.full S ω).pk (Hω ω)
  bn : born (fullChain P L) ((x.full S ω).cm (Hω ω)) = P.L + b
  le : b ≤ L.length
theorem fullChain_len (L : Chain) : (fullChain P L).length = P.L + 1 + L.length := by simp [fullChain]
theorem shows_of {ch : Chain} {a} (m : a ∈ shown P ch) :
    a.tg.1 ∈ ch.flatten.flatMap Form.shows ∧ a.tg.2 ∈ ch.flatten.flatMap Form.shows := by
  obtain ⟨b, hb, Y, hY, hp, -⟩ := mem_shown' m
  constructor <;> exact List.mem_flatMap.2 ⟨Y, List.mem_flatten.2 ⟨b, hb, hY⟩, List.mem_flatMap.2 ⟨_, hp, by simp⟩⟩
theorem ep_mono {a b} (h : a ≤ b) : ep P a ≤ ep P b := Nat.div_le_div_right (by omega)
theorem rules_ep {ch : Chain} (r : Rules P ch) : ∀ a ∈ shown P ch, a.e ≤ ep P ch.length := fun a m => by
  obtain ⟨x, hx, p, -, rfl⟩ := mem_shown.1 m
  obtain ⟨b, hb, -⟩ := mem_forms.1 hx
  have := (List.getElem?_eq_some_iff.1 hb).1
  obtain ⟨-, ⟨c, -, d⟩, -⟩ := r.2.2.1 x hx
  exact d.trans (ep_mono (by omega))
theorem Good.accept {L x b} (g : Good P S ω L x b) (u : Unsp P S ω (fullChain P L) x)
    (r : ∀ a ∈ shown P (fullChain P L), a.e ≤ ep P (fullChain P L).length) :
    Accept P (Hω ω) ((ER).K x.a) (fullChain P L) x.k (x.N.map EV) := by
  refine ⟨g.pk, ?_, fun a m e => u a.e (List.mem_range.2 (Nat.lt_succ_of_le (r a m))) (.tail _ (e ▸ (shows_of m).1))⟩
  have : born (fullChain P L) ((x.full S ω).cm (Hω ω)) < (fullChain P L).length := by rw [g.bn, fullChain_len]; have := g.le; omega
  simpa [born] using List.findIdx_lt_length.1 this
theorem ep_r (r) : ep P (P.L + 1 + r) = r / P.E := by rw [ep]; congr 1; omega
theorem Good.found {L b r} {x : NT U} (g : Good P S ω L x b) (u : Unsp P S ω (fullChain P L) x) (l : b ≤ r) (l' : r ≤ L.length) :
    Found P (Hω ω) ((fullChain P L).take (P.L + 1 + r)) (x.full S ω) ∧
    born ((fullChain P L).take (P.L + 1 + r)) ((x.full S ω).cm (Hω ω)) = P.L + b := by
  have e : born ((fullChain P L).take (P.L + 1 + r)) ((x.full S ω).cm (Hω ω)) = P.L + b := by
    have := g.bn; rw [PrunedLedger.born] at this ⊢; rw [List.findIdx_take, this]; omega
  refine ⟨⟨by rw [e, List.length_take, fullChain_len]; omega, fun f m c => u f ?_ ?_⟩, e⟩
  · have := ep_mono (P := P) (List.length_take_le' (P.L + 1 + r) (fullChain P L))
    simp only [List.mem_range'_1, List.mem_range] at m ⊢; omega
  · refine (List.mem_cons.1 c).elim (fun c => c ▸ .head _) fun c => .tail _ ?_
    obtain ⟨a, m, q⟩ := mem_F.1 c
    have : ((fullChain P L).take (P.L + 1 + r)).flatten.flatMap Form.shows ⊆ (fullChain P L).flatten.flatMap Form.shows :=
      fun v m => by
        simp only [List.mem_flatMap, List.mem_flatten] at m ⊢
        obtain ⟨Y, ⟨b, h1, h2⟩, h3⟩ := m; exact ⟨Y, ⟨b, List.mem_of_mem_take h1, h2⟩, h3⟩
    rw [← (Prod.mk.inj q).2]
    split; exacts [this (shows_of m).1, this (shows_of m).2]
theorem cell_sub {H : Hash Nat} {K q z d m c} (a : c ∈ (plan P H K q z d m).cells) :
    c.ins.length ≤ P.C ∧ c.ins.Subperm (q.ins.map fun x => K.full H x.1 x.2) := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 a
  have e : (pcell P H K q z d j).ins = ((chunk P (order H K q z d) j).map (·.1)).filterMap
      fun x => x.getLeft?.map fun x => K.full H x.1 x.2 := by
    simp only [pcell, Cell.ins, items, chunk_map, List.filterMap_map]
    exact List.filterMap_congr fun x _ => by rcases x with ⟨_ | _, _⟩ <;> rfl
  rw [e]
  refine ⟨(List.length_filterMap_le ..).trans (by simpa using chunk_len),
    ((((List.take_sublist ..).trans (List.drop_sublist ..)).map _).filterMap _).subperm.trans
      ((order_fst.filterMap _).trans (.of_eq ?_)).subperm⟩
  simp [List.filterMap_map, Function.comp_def]
def resA (adr : List (Nat × Nat)) (a : Nat ⊕ Nat) : Option Nat := a.elim some (adr.lookup ·)
variable (P S ω) in
/-- the plan e serves p -/
structure Srv (adr : List (Nat × Nat)) (p : Side G) (e : Entry U T) : Prop where
  ok : Ok' P (Hω ω) ((envR S ω).K e.a) (e.q.map (Tm.ev ω))
  q : e.q = ⟨e.q.ins, e.q.outs, (Payee.addr p.w 0).get (envT S (rsOf ω U)), e.q.w, e.q.w,
    p.v, p.info.1, p.info.2, e.q.eb, texts p⟩
  ins : e.q.ins.length = p.ins.length
  outs : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ ∃ a, resA adr o.2.2.1 = some a ∧ pkOf a = y.1.ev ω) p.outs e.q.outs
  rm : Roomy p
section
variable (P S ω)
def formR (e : Entry U Nat) (y : Frm) (ℓ : Nat) : Form :=
  ⟨{ e.eff P ER with memo := srt ((List.range e.q.text.length).map (name U ω 2 y.u)) }, ℓ, y.e, e.pairs P ER y.e, y.f, ((e.change P ER y.f).tri (Hω ω)).cm (Hω ω)⟩
def upR (e : Entry U Nat) (y : Frm) (ℓ an : Nat) : Form × Box :=
  (formR P S ω e y ℓ, boxOf P (formR P S ω e y ℓ) an ((formR P S ω e y ℓ).eff.tx (Hω ω)))
def opsR (u : Nat) (e : Entry U Nat) : List Opn :=
  (List.range e.q.outs.length).filterMap fun k => (e.out ER k).map fun N =>
    if N.pk = 0 then (some (N, 0), 0) else (some (N, e.q.text.getD k 0), name U ω 2 u k)
def madeR (e : Entry U Nat) (y : Ver) (an : Nat) : Made G :=
  ⟨upR P S ω e (y.form P.E) (P.L + 1 + y.r) an, opsR S ω y.u e,
    (List.range e.q.outs.length).map fun k => (none, name U ω 2 y.u k), adr e.q.pks 0, some (e.change P ER y.f, 0), 0⟩
def outN (e : Entry U T) (a : T) (v i : Nat) : Note T :=
  ⟨a, v, .h .pad [rho .h ((ET).K e.a) e.q e.z e.dec, e.co ET 2 i], e.co ET 3 i⟩
end
def openR (u : Nat) (p : Side G) (ops : List Opn) : List (Nat × (Nat × Nat) × Opn) :=
  (p.outs.zip ops).filterMap fun o => (p.opn o.1.1).map (u, ·, o.2)
variable {p : Side (sig U)} {e : Entry U T} {L : Chain} {adr : List (Nat × Nat)}
theorem Srv.len (v : Srv P S ω adr p e) : e.q.n = p.slots.length := by rw [Req.n, v.ins, ← v.outs.length_eq, sl_len]
theorem Srv.tx (v : Srv P S ω adr p e) : e.q.text.length = p.memo.length := by rw [v.q]; exact texts_len
theorem Srv.out (v : Srv P S ω adr p e) {i : Nat} {o} (g : p.outs[i]? = some o) : ∃ a, e.q.outs[i]? = some (a, o.2.2.2) ∧
    (∃ a', resA adr o.2.2.1 = some a' ∧ pkOf a' = a.ev ω) ∧ e.out ET i = some (outN S ω e a o.2.2.2 (e.q.ins.length + i)) := by
  obtain ⟨⟨a, _⟩, b, rfl, c⟩ := (f2_get v.outs).1 g
  exact ⟨a, b, c, by simp only [Entry.out, b]; rfl⟩
theorem zip_ops (v : Srv P S ω adr p e) (eo : EOk P S ω e) {u} : p.outs.zip (opsR S ω u (e.ev ω)) = p.outs.zipIdx.map fun o =>
    let N := ((e.out ET o.2).getD .zero).map EV
    (o.1, if N.pk = 0 then (some (N, 0), 0) else (some (N, e.q.text.getD o.2 0), name U ω 2 u o.2)) := by
  have : opsR S ω u (e.ev ω) = p.outs.zipIdx.map fun o =>
      let N := ((e.out ET o.2).getD .zero).map EV
      if N.pk = 0 then (some (N, 0), 0) else (some (N, e.q.text.getD o.2 0), name U ω 2 u o.2) := by
    rw [opsR, show (e.ev ω).q.outs.length = p.outs.length by simp [Entry.ev, Req.map, v.outs.length_eq], List.range_eq_range',
      ← List.zipIdx_map_snd, List.filterMap_map, ← List.filterMap_eq_map]
    exact List.filterMap_congr fun o m => by
      obtain ⟨a, -, -, c⟩ := v.out (List.mem_zipIdx_iff_getElem?.1 m)
      simp only [Function.comp, ← eo.out, c, Option.map_some, Option.getD_some]; rfl
  conv_lhs => rw [this, ← List.zipIdx_map_fst 0 p.outs, List.zipIdx_map_fst]
  conv_lhs => lhs; rw [← List.zipIdx_map_fst 0 p.outs]
  rw [List.zip_map']
theorem zip_map {α β} (f : α → β) (l : List α) : l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l <;> simp_all
theorem place_perm (v : Srv P S ω adr p e) : ((e.ord ET).map fun z => (sl p).getD z.2 0).Perm (List.range p.slots.length) := by
  refine (List.Perm.of_eq List.map_map.symm).trans
    (((show List.Perm _ (List.range (sl p).length) from ?_).map ((sl p).getD · 0)).trans (by rw [map_getD]; exact sl_perm _))
  rw [(sl_perm _).length_eq, List.length_range, ← v.len]
  exact ((List.perm_insertionSort _ _).map Prod.snd).trans (by simp [List.range_eq_range', Req.n])
theorem den_cells {u} {p : Bool → Side G} (v : Srv P S ω adr (p s) e) (c : (p false).common = (p s).common) :
    ∃ cs, Den ω (cellsT P s ET u p e) cs ∧ srt cs = srt ((List.range e.q.text.length).map (name U ω 2 u)) ∧
      ∀ o ∈ opens ET (p s) e, pkOf o.2.1 ≠ 0 → cs.getD (((opens ET (p s) e).filter (pkOf ·.2.1 ≠ 0)).idxOf o) 0 =
        name U ω 2 u (oi (p s) ((sl (p s)).getD (actAt ET e o.1) 0)) := by
  have pm := ord_perm ((place_perm v).nodup_iff.2 List.nodup_range) v.rm
  refine ⟨(ord (p s) (p s).memo.length ((e.ord ET).map fun z => (sl (p s)).getD z.2 0)).map (name U ω 2 u),
    (Den.each _ _ fun _ _ => .shw _).eq ?_, ?_, fun o m nz => ?_⟩
  · rw [show (p false).memo = (p s).memo from congrArg (·.2.2.2) c]
    conv_rhs => rw [← map_getD (ord ..), pm.length_eq, List.length_range, List.map_map]
    rfl
  · rw [v.tx]
    exact (((List.perm_insertionSort ..).trans (pm.map _)).trans (List.perm_insertionSort ..).symm).eq_of_pairwise'
      (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
  have : ((e.ord ET).map fun z => (sl (p s)).getD z.2 0).filter (full (p s)) =
      ((opens ET (p s) e).filter (pkOf ·.2.1 ≠ 0)).map fun o => (sl (p s)).getD (actAt ET e o.1) 0 := by
    rw [show ((e.ord ET).map fun z => (sl (p s)).getD z.2 0) = ((e.ord ET).map (·.2)).map ((sl (p s)).getD · 0) by rw [List.map_map]; rfl,
      ← map_getD ((e.ord ET).map (·.2)), List.length_map, ord_len, v.len, opens, List.map_map]
    show ((List.range _).map fun q => (sl (p s)).getD (actAt ET e q) 0).filter _ = _
    generalize List.range _ = l
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.filter_cons, ih, List.filterMap_cons, full]
      cases (p s).opn _; rfl
      simp only [Option.map_some, Option.any_some, List.filter_cons]; split <;> rfl
  have g := List.getElem?_idxOf (List.mem_filter.2 ⟨m, decide_eq_true nz⟩ : o ∈ List.filter (pkOf ·.2.1 ≠ 0) _)
  rw [List.getD, List.getElem?_map, ord, this, get_app (by rw [List.getElem?_map, List.getElem?_map, g]; rfl)]; rfl
theorem den_open {H : Hist G} {u p} (a : H.pays.lookup u = some p) (b : h.plans.lookup u = some e)
    (v : Srv P S ω adr (p s) e) (eo : EOk P S ω e) (cm : (p false).common = (p s).common) :
    DenS ω t (openT P s t ET H h u) (·.Perm (openR u (p s) (opsR S ω u (e.ev ω)))) := by
  obtain ⟨cs, dc, -, hc⟩ := den_cells (u := u) v cm
  refine .got a (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.den (Den.each _ _ fun _ _ => .shw _) (.den dc (.of (.pure rfl) ?_))))))
  clear dc cm
  generalize p s = p at *
  let F := fun i => (p.opn ((sl p).getD i 0)).map fun o => (u, o, some ((outN S ω e (.w (pkOf o.1)) o.2 i).map EV,
    if pkOf o.1 = 0 then 0 else p.txt ((sl p).getD i 0)),
    if pkOf o.1 = 0 then 0 else name U ω 2 u (oi p ((sl p).getD i 0)))
  have fin : ∀ i < e.q.ins.length, p.opn ((sl p).getD i 0) = none := fun i l => by
    rw [Side.opn, sl_in (List.getElem?_eq_getElem (v.ins ▸ l))]
  refine (List.Perm.of_eq ?_).trans (((show ((e.ord ET).map (·.2)).Perm (List.range e.q.n) from
    ((List.perm_insertionSort _ _).map Prod.snd).trans (by simp [List.range_eq_range', Req.n])).filterMap F).trans (.of_eq ?_))
  · rw [List.zip_map', zip_map, List.map_map, List.map_congr_left fun o m => by
      rw [Function.comp, ite_congr rfl (fun _ => rfl) (hc o m)], opens, List.map_filterMap, ← map_getD (List.map _ _), List.filterMap_map,
      List.length_map, ord_len, v.len]
    refine List.filterMap_congr fun q m => ?_
    have m := List.mem_range.1 m
    show _ = F (actAt ET e q)
    rcases ord_cases (E := ET) e (v.len ▸ m) with ⟨i, x, d, g⟩ | ⟨i, x, d, g⟩ <;> simp only [F, actAt_eq g]
    · rw [fin i (List.getElem?_eq_some_iff.1 d).1]; rfl
    · simp only [Option.map_map, Function.comp_def, rid_out g, actAt_eq g]; rfl
  · rw [Req.n, List.range_add, List.filterMap_append, List.filterMap_eq_nil_iff.2 fun i m => by
      simp only [F, fin i (List.mem_range.1 m)]; rfl, List.nil_append, ← v.outs.length_eq, List.range_eq_range',
      ← List.zipIdx_map_snd, List.map_map, List.filterMap_map, openR, zip_ops v eo, List.filterMap_map]
    refine List.filterMap_congr fun o m => ?_
    have g := List.mem_zipIdx_iff_getElem?.1 m
    obtain ⟨a, -, ⟨_, c, c'⟩, d⟩ := v.out g
    obtain ⟨-, n1, n2⟩ := out_name (u := u) (List.mem_of_getElem? g)
    simp only [F, Function.comp, v.ins, sl_out g, oi_out g, d, Option.getD_some]
    cases k : o.1.2.1
    · obtain ⟨a', e1, e2⟩ := n2 k
      rw [e1] at c; cases c; rw [e2]; simp only [outN, Note.map, ← c', Option.map_some]
      split; rfl
      have := (v.rm _ m).resolve_right fun c => ‹¬ _› (c.2 _ (by rw [e1]; rfl))
      rw [show e.q.text = texts p from congrArg PrunedLedger.Req.text v.q, show (texts p).getD o.2 0 = p.txt o.1.1 by
        simp [texts, List.getD, this, g]]; rfl
    · rw [n1 k]; rfl
theorem pairs_ev (hP : P.Ok) (eo : EOk P S ω e) (k f) : (e.ev ω).pairs P ER k = (List.range e.q.n).map fun q =>
    ((tm P ET (rid ET e k f (.tg q false))).ev ω, (tm P ET (rid ET e k f (.tg q true))).ev ω) := by
  rw [← eo.pairs, pairs_eq hP e _ f, List.map_map]; rfl
theorem den_show (hP : P.Ok) {H : Hist G} {y : Frm} {p ℓ} (a : H.pays.lookup y.u = some p) (b : h.plans.lookup y.u = some e)
    (v : Srv P S ω adr (p s) e) (eo : EOk P S ω e) (c : (p false).common = (p s).common) :
    DenS ω t (showT P s t ET H L h ℓ y) (· = upR P S ω (e.ev ω) y ℓ (anchor P (Hω ω) ((fullChain P L).take ℓ))) := by
  obtain ⟨cs, dc, hc, -⟩ := den_cells (u := y.u) v c
  refine .got a (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.den dc ?_)))
  simp only [Side.common, Prod.mk.injEq] at c
  generalize hw : (fun κ => (((keysOf P (p false).slots.length).zip _).lookup κ).getD 0) = wd
  have w : ∀ κ : Key, κ.Ok P (p false).slots.length → wd κ = (tm P ET (rid ET e y.e y.f κ)).ev ω := fun κ o => by
    have := zip_look (List.length_map fun κ => (tm P ET (rid ET e y.e y.f κ)).ev ω) (mem_keys.2 o)
    conv at this => lhs; rw [zip_map]
    obtain ⟨_, -, a⟩ := List.mem_map.1 this
    obtain ⟨rfl, a⟩ := Prod.mk.inj a; rw [← hw]; exact a.symm
  have c0 : 0 < e.q.c P := Req.c_map (f := EV) e.q ▸ c_pos hP eo.2
  have f : formOf P { p false with memo := srt cs } y ℓ wd = formR P S ω (e.ev ω) y ℓ := by
    rw [formR, pairs_ev hP eo _ y.f, ← eo.eff, ← eo.change, ← homω.tri, ← homω.cm, formOf, w .cms trivial]
    simp only [Entry.change, eff_a e (show e.q.c P - 1 < e.q.c P by omega)]
    rw [c.1] at w
    simp only [Entry.eff, Entry.plan, plan, Eff.map, Req.c, v.len, List.map_map, c]
    congr 1
    · congr 1 <;> first | exact hc | (rw [v.q]; done) | exact List.map_congr_left fun j m => w (.A j) (List.mem_range.1 m)
    · exact List.map_congr_left fun j m => by rw [w (.tg j _) (List.mem_range.1 m), w (.tg j _) (List.mem_range.1 m)]
    · rw [← v.len]; rfl
  refine .den (.shw _) (.den (.shw _) (.of (.pure rfl) ?_))
  rw [f, ev_anchor, txT, homω.h, ev_w]; rfl
theorem rel_real (hP : P.Ok) (hS : S.Correct) (v : Srv P S ω adr p e) {y : Ver} (c : Rules P (fullChain P L)) (hr : y.r ≤ L.length)
    (hf : y.f ≤ e.q.w) (he : min (y.r / P.E) (2 ^ P.d') ≤ e.q.eb) {b : Hd → Nat}
    (g : List.Forall₂ (fun x z => Good P S ω L ⟨e.a, z.1, z.2⟩ (b x) ∧ b x ≤ y.r) p.ins e.q.ins)
    (age : P.C * 2 ^ P.d' ≤ P.K ∨ ∀ l ∈ p.ins.sublists, l.length ≤ P.C → (l.map fun x => y.r / P.E - (b x + P.L) / P.E).sum ≤ P.K) :
    DenS ω t (freeT P t ET L e) fun _ => release P S ω (e.ev ω) y L =
      some ⟨[], some (madeR P S ω (e.ev ω) y (anchor P (Hω ω) ((fullChain P L).take (P.L + 1 + y.r))))⟩ := by
  refine (DenS.needAll _ fun _ _ => DenOf.unspentT _ _).imp fun _ u => ?_
  have hl : P.L + 1 + y.r ≤ (fullChain P L).length := by rw [fullChain_len]; omega
  have hd : y.r / P.E ≤ 2 ^ P.d' := Nat.le_trans (Nat.div_le_self ..) (by have := c.1; omega)
  replace age : ∀ l ∈ p.ins.sublists, l.length ≤ P.C → (l.map fun x => y.r / P.E - (b x + P.L) / P.E).sum ≤ P.K :=
    age.elim (fun k l _ m => (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun _ _ => (Nat.sub_le ..).trans hd)).trans
      ((Nat.mul_le_mul_right _ (by simpa using m)).trans k)) id
  have gi : ∀ z ∈ e.q.ins, ∃ x, Good P S ω L ⟨e.a, z.1, z.2⟩ (b x) ∧ b x ≤ y.r := fun z m => by
    obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨x, -, a⟩ := (f2_get g).2 m; exact ⟨x, a⟩
  have hv : ∀ m sg, (build P (ER).H (plan P (ER).H ((ER).K e.a) (e.ev ω).q (e.ev ω).z id m) sg ((fullChain P L).take (P.L + 1 + y.r))
      y.f).WitV P (ER).H (anchor P (ER).H ((fullChain P L).take (P.L + 1 + y.r))) := fun _ _ => by
    refine (build_iff hP (c.take _) v.ok).2 ?_
    rw [List.length_take, Nat.min_eq_left hl, ep_r]
    refine ⟨Nat.min_eq_left hd ▸ he, hf.trans_eq (congrArg PrunedLedger.Req.cap v.q).symm, fun x m => ?_⟩
    obtain ⟨l1, l2⟩ := cell_sub m
    refine ⟨fun N a => ?_, ?_⟩
    · obtain ⟨_, a', rfl⟩ := List.mem_map.1 (l2.subset a); obtain ⟨z, a'', rfl⟩ := List.mem_map.1 a'
      obtain ⟨x, g1, g2⟩ := gi z a''
      exact (g1.found (of_decide_eq_true (u z a'')) g2 hr).1
    · obtain ⟨l, l3, l4⟩ := l2
      have l4 := l4.map fun N => y.r / P.E - born ((fullChain P L).take (P.L + 1 + y.r)) (N.cm (Hω ω)) / P.E
      rw [show List.map _ (List.map _ _) = p.ins.map fun x => y.r / P.E - (b x + P.L) / P.E from ?_] at l4
      · obtain ⟨l', l5, l6⟩ := List.sublist_map_iff.1 l4
        rw [← (l3.map _).sum_eq, l6]
        exact age l' (List.mem_sublists.2 l5) (by
          have := congrArg List.length l6; have := l3.length_eq; simp only [List.length_map] at *; omega)
      simp only [Req.map, List.map_map]
      clear gi age; generalize p.ins = l0 at g; generalize e.q.ins = l1 at g u
      induction g with
      | nil => rfl
      | cons a _ ih =>
        rw [List.map_cons, List.map_cons, ih fun z m => u z (.tail _ m), Nat.add_comm (b _),
          ← (a.1.found (of_decide_eq_true (u _ (.head _))) a.2 hr).2]; rfl
  simp only [release, if_pos c, prove]
  rw [if_pos ⟨hl, fun x m => by
    obtain ⟨z, a, rfl⟩ := List.mem_map.1 m
    obtain ⟨x, g1, -⟩ := gi z a
    exact g1.accept (of_decide_eq_true (u z a)) (rules_ep c), hv _ _⟩, Option.map_some]
  generalize hy : build P (ER).H _ _ _ _ = Y
  replace hv : Y.WitV P (ER).H _ := hy ▸ hv _ _
  have hs : Y.WitS P (ER).H S := hy ▸ build_S hS rfl rfl
  have f : Y.toForm = formR P S ω (e.ev ω) (y.form P.E) (P.L + 1 + y.r) := by
    rw [← hy]
    simp only [build, List.length_take, Nat.min_eq_left hl, ep_r, formR]
    have c0 := c_pos hP v.ok
    have l : (e.ev ω).q.c P - 1 + 1 = (e.ev ω).q.c P := by change 0 < (e.ev ω).q.c P at c0; omega
    have l' : (e.ev ω).q.c P - 1 < (e.ev ω).q.c P := by omega
    congr 1
    simp [Entry.plan, Entry.change, Entry.eff, plan, Eff.c, l', pcell, l, Note.tri, Entry.co]; rfl
  rw [List.filter_eq_self.2 fun j hj => decide_eq_true (hv j (List.mem_range.1 hj)),
    List.filter_eq_self.2 fun j hj => decide_eq_true (hs j (List.mem_range.1 hj)), f]
  rfl
theorem pw_ne {α} {r : α → α → Prop} {l : List α} (h : l.Pairwise r) {a b} (ha : a ∈ l) (hb : b ∈ l) (n : a ≠ b) :
    r a b ∨ r b a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rcases Nat.lt_trichotomy i j with c | rfl | c
  exacts [.inl (List.pairwise_iff_getElem.1 h i j hi hj c), absurd rfl n, .inr (List.pairwise_iff_getElem.1 h j i hj hi c)]
/-- a valid block holds a plan at one fee only -/
theorem fee_one (hP : P.Ok) {e : Entry U Nat} {ch : Chain} {b y y' ℓ ℓ'} (r : Rules P (ch ++ [b])) (n : N6 (ch ++ [b]))
    (g : e.q.ins ≠ [] ∨ e.q.id ≠ 0) (a : holds b (formR P S ω e y ℓ)) (a' : holds b (formR P S ω e y' ℓ')) : y.f = y'.f := by
  obtain ⟨Z, z, p1, -, e1, f1, i1, -⟩ := of_decide_eq_true a
  obtain ⟨Z', z', p2, -, e2, f2, i2, -⟩ := of_decide_eq_true a'
  have m : ∀ Z ∈ b, (ch.length, Z) ∈ forms (ch ++ [b]) := fun Z z => by
    rw [forms_concat]; exact List.mem_append_right _ (List.mem_map_of_mem z)
  by_contra c
  have ne : (ch.length, Z) ≠ (ch.length, Z') := fun q => c (f1.symm.trans ((congrArg (·.2.fee) q).trans f2))
  rcases g with g | g
  · obtain ⟨N, hN⟩ : ∃ N : Full Nat, ∀ k, (N.nf (Hω ω) k, N.nf (Hω ω) (k + 1)) ∈ e.pairs P ER k := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ g
      obtain ⟨⟨_, i⟩, o, rfl⟩ := List.mem_map.1 ((order_fst (H := Hω ω) (K := (ER).K e.a) (q := e.q) (z := e.z)
        (dec := e.dec)).symm.subset (List.mem_append_left _ (List.mem_map_of_mem hx)))
      refine ⟨((ER).K e.a).full (Hω ω) x.1 x.2, fun k => ?_⟩
      simp only [Entry.pairs, Entry.plan, plan, List.flatMap_map, pcell, List.map_map]
      rw [flat_items hP]
      exact List.mem_map.2 ⟨_, List.mem_map_of_mem o, rfl⟩
    have key : ∀ Z ∈ b, ∀ Z' ∈ b, Z.pairs = e.pairs P ER Z.e → Z'.pairs = e.pairs P ER Z'.e →
        ¬ ∀ a ∈ Z.pairs.map fun p => (⟨ch.length / P.E, Z.e, p⟩ : Shown), ∀ b ∈ Z'.pairs.map fun p =>
          (⟨ch.length / P.E, Z'.e, p⟩ : Shown), a.filed ≠ (b.e, b.tg.1) ∧ a.filed ≠ (b.e + 1, b.tg.2) := by
      intro Z z Z' z' p1 p2 h
      have := h _ (List.mem_map_of_mem (p1 ▸ hN _)) _ (List.mem_map_of_mem (p2 ▸ hN _))
      have bd : ∀ Z ∈ b, ch.length / P.E = Z.e ∨ ch.length / P.E = Z.e + 1 := fun Z z => by
        obtain ⟨-, ⟨a, b, c⟩, -⟩ := r.2.2.1 _ (m Z z)
        have : ep P Z.ℓ ≤ ch.length / P.E := Nat.div_le_div_right (by simp only at a; omega)
        simp only at b c; omega
      simp only [Shown.filed, ne_eq, Prod.mk.injEq] at this
      rcases bd Z z with u | u <;> rcases bd Z' z' with u' | u'
      · exact this.1 ⟨u', by rw [if_pos u, ← u, u']⟩
      · exact this.2 ⟨u', by rw [if_pos u, ← u, u']⟩
      · exact this.1 ⟨u', by rw [if_neg (by omega), ← u, u']⟩
      · exact this.2 ⟨u', by rw [if_neg (by omega), ← u, u']⟩
    have p1 : Z.pairs = e.pairs P ER Z.e := e1 ▸ p1
    have p2 : Z'.pairs = e.pairs P ER Z'.e := e2 ▸ p2
    exact (pw_ne (List.pairwise_flatMap.1 r.2.2.2).2 (m Z z) (m Z' z') ne).elim (key Z z Z' z' p1 p2) (key Z' z' Z z p2 p1)
  · have i1 : Z.eff.id = e.q.id := i1
    have i2 : Z'.eff.id = e.q.id := i2
    rcases pw_ne n (m Z z) (m Z' z') ne with k | k <;> simp [i1, i2, g] at k
end PrivacyGame.Recursive
