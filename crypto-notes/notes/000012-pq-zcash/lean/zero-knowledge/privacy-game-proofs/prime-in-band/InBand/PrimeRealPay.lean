import InBand.PrimePlay
/-! The play on terms, evaluated, is the real game unless it stops: plans, books, Pay and Redo -/
namespace PrivacyGame.PrimeInBand
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Par} {ω : K Tag Nat → Nat} {s t : Bool} {F : List Frm} {C : Pub (sig U)} {h : Hon U} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "EV" => Tm.ev ω
local notation "SC" => scheme (U := U) P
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
theorem ev_h (g a) : (Tm.h g a).ev ω = Ho ω g (a.map EV) := homω.h ..
variable (ω) in
def pkv (w : Fin U) (k : Nat) : Nat := pk (Ho ω) w (ω (.atom (2 * w))) k
variable (ω) in
def NT.mkv (x : NT U) : Nat := PrimeInBand.mk (Ho ω) (EV x.N.rcm) (nk (Ho ω) (ω (.atom (2 * x.a))) x.k) (EV x.id)
variable (ω) in
def TE.ev0 (e : TE U) : Ent := ⟨ω (.atom (2 * e.t + 1)), e.ins.map fun x => (x.mkv ω, x.b),
  e.outs.map fun o => (EV o.1, o.2), e.eks.map fun o => (EV o.1, o.2), pkv ω e.a 0, (adv ω e.a 0).2, e.w, e.v, e.info, e.memo,
  (List.range (e.ins.length + e.outs.length)).map fun j => EV (tm (e.rk j)), EV (tm e.fw), e.em, e.fm, 0⟩
variable (ω) in
def TE.ev (e : TE U) : Ent := { e.ev0 ω with
  t := txid (Ho ω) ⟨(perm (e.ev0 ω).c).map ((e.ev0 ω).c.getD · 0), (e.ev0 ω).fw, e.v, e.info, (e.ev0 ω).cells (Ho ω)⟩ }
variable (ω) in
/-- the plan with its names -/
def TE.live (e : TE U) : TE U := { e with c := (e.ev ω).c, sg := some (e.ev ω).t }
theorem live_len (e : TE U) : (e.live ω).c.length = (e.ev ω).n := by simp [TE.live, TE.ev, TE.ev0, Ent.n]
variable (ω) in
def Row.ev (x : Row T) : Row Nat := ⟨x.who, x.kind, EV x.avk, EV x.ak, EV x.id, x.N.map EV⟩
theorem row_ev (l j) : row (l.map (Row.ev ω)) j = (row l j).ev ω := by
  simp only [row, List.getD, List.getElem?_map]; cases l[j]? <;> rfl
theorem au_ev (z i l j) : EV (au .h z i l j) = au (Ho ω) (EV z) i (l.map (Row.ev ω)) j := by
  simp only [au, ev_h, row_ev, List.map_cons, List.map_nil, List.map_map, apply_ite (List.map (Tm.ev ω))]; rfl
theorem rk_ev (z i l j) : EV (rkAt .h z i l j) = rkAt (Ho ω) (EV z) i (l.map (Row.ev ω)) j := by
  simp only [rkAt, rk, au_ev, List.any_map, ev_h, row_ev, List.map_cons, List.map_nil, List.map_map, apply_ite (Tm.ev ω),
    apply_ite (List.map (Tm.ev ω))]; rfl
theorem fw_ev (z i l j) : EV (fwAt .h z i l j) = fwAt (Ho ω) (EV z) i (l.map (Row.ev ω)) j := by
  simp only [fwAt, fcw, au_ev, List.any_map, ev_h, row_ev, List.map_cons, List.map_nil, List.map_map]; rfl
theorem pi_ev (e : TE U) : EV e.π = payer (Ho ω) (e.ev ω).z (e.I.map (Row.ev ω)) e.a (ω (.atom (2 * e.a))) e.info := by
  simp only [TE.π, payer, List.find?_map, Function.comp_def, show ∀ x, (Row.ev ω x).who = x.who from fun _ => rfl]
  cases e.I.find? _; swap; rfl
  split; swap; rfl
  cases e.I <;> rfl
theorem fm_ev (l a i w c) : feemax (l.map (Row.ev ω)) a i w c = feemax l a i w c := by
  simp only [feemax, List.find?_map, Function.comp_def, show ∀ x, (Row.ev ω x).who = x.who from fun _ => rfl]
  cases l.find? _; swap; rfl
  by_cases g : funders i = [] <;> simp only [g, if_true, if_false] <;> cases l <;> rfl
theorem fm_ok {W} {l : List (Row W)} {a i w c f} (g : f ≤ w) (k : ∀ m ∈ c, f ≤ m) : f ≤ feemax l a i w c ∧ feemax l a i w c ≤ w := by
  unfold feemax; generalize Option.all _ _ = b; cases b; exact ⟨g, le_rfl⟩
  cases c; exact ⟨g, le_rfl⟩; exact ⟨le_min g (k _ rfl), min_le_left ..⟩
theorem rows_ev (e : TE U) : e.rows.map (Row.ev ω) = rows (Ho ω) (e.ev ω).z (e.I.map (Row.ev ω)) (e.ev ω).outs e.a
    (EV e.π) (pkv ω e.a 0, e.w) e.em e.fm := by
  simp only [TE.rows, rows, TE.ev, TE.ev0, List.map_append, List.map_map, List.zipIdx_map]; rfl
theorem rows_len (e : TE U) : e.rows.length - 1 = e.ins.length + e.outs.length := by simp [TE.rows, rows, TE.I]
theorem pk_ev (w : Fin U) (k) : EV (tm (.pk w k)) = pkv ω w k := rfl
theorem nf_ev (x : NT U) (f) : EV (tm (x.nf f)) = Ho ω .nf [x.mkv ω, f] := by
  simp only [NT.nf, tm, NT.mkv, PrimeInBand.mk]; rfl
theorem out_ev (e : TE U) (k) : (mint .h (zT e.t) (e.live ω).tx (k + 1) (e.out k)).map EV = (e.ev ω).out (Ho ω) k := by
  simp only [Ent.out, TE.out, List.getD, show (e.ev ω).outs = e.outs.map _ from rfl, List.getElem?_map]
  cases e.outs[k]? <;> rfl
theorem psi_ev (e : TE U) (k) : (e.ev ω).c.getD (e.ins.length + k) 0 = EV (e.ψ k) := by
  simp only [TE.ev, TE.ev0, List.getD, List.getElem?_map, TE.ψ]; cases (List.range _)[e.ins.length + k]? <;> rfl
theorem cell_ev (e : TE U) (k) : (e.ev ω).cell (Ho ω) k =
    (EV (tm (e.cell k)), if k < e.outs.length then (plain (e.mint (.w 0) k) (coin .h (zT e.t) 2 (k + 1)) (e.ek k)).map EV else []) := by
  have : (e.ev ω).eks.getD k (0, 0) = (EV (e.ek k).1, (e.ek k).2) := by
    simp only [TE.ev, TE.ev0, TE.ek, List.getD, List.getElem?_map]; cases e.eks[k]? <;> rfl
  simp only [Ent.cell, TE.cell, ← out_ev, this, show (e.ev ω).outs.length = e.outs.length from List.length_map _]
  split <;> rfl
theorem rid_ev (e : TE U) (ep f κ) (o : κ.Ok (e.ev ω).n) : EV (tm (rid (e.live ω) ep f κ)) = (e.ev ω).word (Ho ω) ep f κ := by
  cases κ <;> try rfl
  · have := act_lt (live_len (ω := ω) e ▸ o)
    exact ((getD_lt this).trans (by simp [TE.live, TE.ev, TE.ev0]; rfl)).symm
  rename_i q b
  simp only [rid, Ent.word, show (e.ev ω).act q = (e.live ω).act q from rfl, Ent.tg, ← out_ev,
    show (e.ev ω).ins.length = e.ins.length from List.length_map _, psi_ev]
  simp only [show (e.ev ω).ins = e.ins.map _ from rfl, List.getElem?_map, List.length_map, show (e.live ω).ins = e.ins from rfl]
  cases e.ins[(e.live ω).act q]? <;> cases b <;> first | rfl | exact nf_ev ..
theorem DenOf.unspentT (L) (x : NT U) : Den ω (unspentT P L x) (unspent P (Ho ω) L (x.mkv ω)) :=
  (Den.each _ _ fun _ _ => .memW _ _).bind (.pure (by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.any_eq_false, List.forall_mem_map, id, decide_eq_true_eq, unspent,
      List.all_eq_true, nf_ev]))
variable (P ω) in
structure Good (L : Led) (x : NT U) (b : Nat) : Prop where
  v : x.N.v ≤ P.M
  pk : EV x.N.pk = pkv ω x.a x.k
  cm : x.b ≤ b ∧ x.b ≤ L.length
  bn : born L  (hn (Ho ω) .cm (x.N.map EV)) = x.b
  id : EV x.id = hn (Ho ω) .cm (x.N.map EV)
theorem vals_mono {L L' : Led} (g : L ⊆ L') : vals L.flatten ⊆ vals L'.flatten := fun _ m => by
  simp only [vals, List.mem_flatMap, List.mem_flatten] at m ⊢
  obtain ⟨Y, ⟨b, c, d⟩, e⟩ := m; exact ⟨Y, ⟨b, g c, d⟩, e⟩
def resA (adr : List (Nat × Ad)) (a : Ad ⊕ Nat) : Option Ad := a.elim some (adr.lookup ·)
variable (P ω) in
/-- the plan e serves p -/
structure Srv (adr : List (Nat × Ad)) (p : Side G) (e : TE U) : Prop where
  q : e.a = p.w ∧ e.v = p.v ∧ e.info = p.info ∧ e.memo = p.memo
  ins : e.ins.length = p.ins.length
  outs : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ (resA adr o.2.2.1).map (·.1) = some (y.1.ev ω)) p.outs e.outs
  le : e.w ≤ P.M ∧ ∀ o ∈ p.outs, o.2.2.2 ≤ P.M
  eks : List.Forall₂ (fun o y => (resA adr o.2.2.1).map (·.2) = some (y.1.ev ω)) p.outs e.eks ∧ p.outs.length ≤ p.memo.length
variable (ω) in
def bodyR (e : Ent) (y : Frm) (ℓ : Nat) : Body := body e.n e.v e.info (e.cells (Ho ω)) ℓ y.f (e.word (Ho ω) y.e y.f)
def bare (Y : Body) : Body := { Y with sg := { Y.sg with memo := [] } }
def openR (u : Nat) (p : Side G) (ops : List Op) : List (Nat × (Ad × Nat) × Op) :=
  (p.outs.zip ops).filterMap fun o => (p.opn o.1.1).map (u, ·, o.2)
section
variable {p : Side (sig U)} {e : TE U} {adr : List (Nat × Ad)}
theorem Srv.len (v : Srv P ω adr p e) : (e.ev ω).n = p.slots.length := by
  simp only [Ent.n, TE.ev, TE.ev0, List.length_map, v.ins, ← v.outs.length_eq]; exact sl_len p
theorem Srv.out (v : Srv P ω adr p e) {i : Nat} {o} (g : p.outs[i]? = some o) :
    (e.out i).2 = o.2.2.2 ∧ resA adr o.2.2.1 = some (EV (e.out i).1, EV (e.ek i).1) := by
  obtain ⟨y, b, c⟩ := (f2_get v.outs).1 g; obtain ⟨y', b', c'⟩ := (f2_get v.eks.1).1 g
  rw [TE.out, List.getD, b, TE.ek, List.getD, b']
  cases d : resA adr o.2.2.1 <;> rw [d] at c c'; cases c'
  exact ⟨c.1, congrArg some (Prod.ext (Option.some.inj c.2) (Option.some.inj c'))⟩
theorem zip_ops {α} (v : Srv P ω adr p e) (f : Nat → α) : p.outs.zip ((List.range (e.ev ω).outs.length).map f) =
    p.outs.zipIdx.map fun o => (o.1, f o.2) := by
  rw [show (e.ev ω).outs.length = p.outs.length by simp [TE.ev, TE.ev0, v.outs.length_eq], List.range_eq_range',
    ← List.zipIdx_map_snd, List.map_map]
  conv_lhs => lhs; rw [← List.zipIdx_map_fst 0 p.outs]
  rw [List.zip_map']; rfl
theorem zip_map {α β} (f : α → β) (l : List α) : l.zip (l.map f) = l.map fun a => (a, f a) := by
  induction l <;> simp_all
theorem den_open {H : Hist G} {u p} (a : H.pays.lookup u = some p) (b : h.plans.lookup u = some (e.live ω))
    (v : Srv P ω adr (p s) e) : DenS ω t (openT s t H h u)
      fun r => r.1.Perm (openR u (p s) ((List.range (e.ev ω).outs.length).map fun k =>
          .inl ((e.ev ω).out (Ho ω) k, coin (Ho ω) (e.ev ω).z 2 (k + 1)))) ∧
        (∀ x ∈ r.2.1, x.1 = u ∧ ∀ y ℓ, x.2 ∈ vals [bodyR ω (e.ev ω) y ℓ]) ∧ r.2.2.2 = (u, (e.ev ω).cells (Ho ω)) := by
  refine .got a (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _) (.of (.pure rfl) ?_)))))))))
  generalize p s = p at *
  have lc : (e.live ω).c.length = p.slots.length := (live_len e).trans v.len
  refine ⟨?_, List.forall_mem_map.2 fun w m => ⟨rfl, fun y ℓ => ?_⟩, congrArg (u, ·) (List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..) ((List.perm_insertionSort ..).trans
      (.trans ?_ (List.perm_insertionSort ..).symm)))⟩
  rotate_right
  · have := (cells_perm (e := e.live ω) lc v.ins v.eks.2).map fun k => EV (tm (e.cell k))
    rw [← map_getD (shut p)] at this
    simp only [Ent.tab, List.map_map, Function.comp_def, cell_ev, List.map_append, ← v.q.2.2.2] at this ⊢; exact this
  swap
  · obtain ⟨b, o, m', rfl⟩ : ∃ b, ∃ o ∈ opens p (e.live ω), EV (tm (rid (e.live ω) 0 0 (.tg o.1 b))) = w :=
      (List.mem_append.1 m).elim (fun m => ⟨_, List.mem_map.1 m⟩) fun m => ⟨_, List.mem_map.1 m⟩
    obtain ⟨q, lt, g⟩ := List.mem_filterMap.1 m'
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 g
    have : (e.ev ω).ins[(e.ev ω).act q]? = none := List.getElem?_eq_none (Nat.le_of_not_lt fun l => by
      rw [Side.opn, sl_in (i := (e.live ω).act q) (List.getElem?_eq_getElem (l.trans_eq ((List.length_map _).trans v.ins)))] at g; cases g)
    refine List.mem_append_left _ (.tail _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (v.len ▸ lt), ?_⟩))
    simp only [rid_ev e 0 0 (.tg q b) (v.len ▸ List.mem_range.1 lt), Ent.word, this]; cases b <;> simp
  let F := fun i => (p.opn ((sl p).getD i 0)).map fun o =>
    (u, o, (.inl (mint (Ho ω) (e.ev ω).z (e.ev ω).t (i - e.ins.length + 1) (o.1.1, o.2), coin (Ho ω) (e.ev ω).z 2 (i - e.ins.length + 1)) : Op))
  refine (List.Perm.of_eq ?_).trans (((perm_perm (e.live ω).c).filterMap F).trans (.of_eq ?_))
  · rw [opd, List.zip_map', List.zip_map', zip_map, List.map_map, opens, List.map_filterMap, ← map_getD (perm _), List.filterMap_map,
      perm_len, lc]
    exact List.filterMap_congr fun q _ => by simp only [F, Option.map_map]; rfl
  · rw [lc, ← sl_len, List.range_add, List.filterMap_append, List.filterMap_eq_nil_iff.2 fun i m => by
      simp only [F, Side.opn, sl_in (List.getElem?_eq_getElem (List.mem_range.1 m))]; rfl, List.nil_append,
      List.range_eq_range', ← List.zipIdx_map_snd, List.map_map, List.filterMap_map, openR, zip_ops v, List.filterMap_map]
    refine List.filterMap_congr fun o m => ?_
    have g := List.mem_zipIdx_iff_getElem?.1 m
    obtain ⟨c, d⟩ := v.out g
    obtain ⟨-, n1, n2⟩ := out_name (u := u) (List.mem_of_getElem? g)
    simp only [F, Function.comp, v.ins, sl_out g, Nat.add_sub_cancel_left, ← out_ev]
    cases k : o.1.2.1
    · obtain ⟨a', e1, e2⟩ := n2 k
      rw [e1] at d; cases d; rw [e2, ← c]; rfl
    · rw [n1 k]; rfl
theorem den_cell {H : Hist G} {u p g} (a : H.pays.lookup u = some p) (b : h.plans.lookup u = some { e.live ω with sg := g })
    (v : Srv P ω adr (p s) e) (c : (p false).common = (p s).common) : DenS ω t (cellT s t H h u) (· = (u, (e.ev ω).t)) := by
  refine .got a (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _) (.den (Den.each _ _ fun _ _ => .shw _)
    (.den (x := Ho ω .tx _) (fun _ => rfl) (.of (.pure rfl) (congrArg (u, Ho ω .tx ·) (Eq.trans (congrArg Sg.ser ?_) (List.map_id _).symm))))))))
  simp only [Side.common, Prod.mk.injEq] at c
  have lc : (e.live ω).c.length = (p s).slots.length := (live_len e).trans v.len
  rw [c.1, c.2.1, c.2.2.1, ← v.q.2.1, ← v.q.2.2.1]
  generalize p s = p at *
  congr 1
  · rw [List.map_cons, List.tail_cons, ← map_getD (perm _), perm_len, List.map_map, List.map_map, ← lc]
    exact List.map_congr_left fun q m => rid_ev e 0 0 (.A q) (live_len (ω := ω) e ▸ List.mem_range.1 m)
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
    ((List.perm_insertionSort ..).trans (.trans ?_ (List.perm_insertionSort ..).symm))
  have := (cells_perm (e := e.live ω) lc v.ins v.eks.2).map fun k => EV (tm (e.cell k))
  rw [← map_getD (shut p)] at this
  show List.Perm _ (((e.ev ω).tab (Ho ω)).map _)
  simp only [Ent.tab, List.map_map, Function.comp_def, cell_ev, List.map_append, ← v.q.2.2.2] at this ⊢; exact this
theorem den_show {H : Hist G} {y : Frm} {p ℓ} (a : H.pays.lookup y.u = some p) (b : h.plans.lookup y.u = some (e.live ω))
    (v : Srv P ω adr (p s) e) (c : (p false).common = (p s).common) :
    DenS ω t (showT t H h ℓ y) (· = bare (bodyR ω (e.ev ω) y (ℓ y.e))) := by
  refine .got a (.got b (.den (Den.each _ _ fun _ _ => .shw _) (.of (.pure rfl) ?_)))
  simp only [Side.common, Prod.mk.injEq] at c
  generalize hw : (fun κ => (((keysOf (p false).slots.length).zip _).lookup κ).getD 0) = wd
  have w : ∀ κ : Key, κ.Ok (p false).slots.length → wd κ = (e.ev ω).word (Ho ω) y.e y.f κ := fun κ o => by
    have := zip_look (List.length_map fun κ => EV (tm (rid (e.live ω) y.e y.f κ))) (mem_keys.2 o)
    conv at this => lhs; rw [zip_map]
    obtain ⟨_, -, a⟩ := List.mem_map.1 this
    obtain ⟨rfl, a⟩ := Prod.mk.inj a; rw [← hw, ← rid_ev _ _ _ _ (v.len ▸ c.1 ▸ o)]; exact a.symm
  rw [c.1] at w
  simp only [bare, bodyR, body, v.len, c, ← v.q, w .fw trivial, w .chg trivial]
  congr 1; congr 1
  · exact List.map_congr_left fun j m => w (.A j) (List.mem_range.1 m)
  · exact List.map_congr_left fun j m => by rw [w (.tg j _) (List.mem_range.1 m), w (.tg j _) (List.mem_range.1 m)]
end
/-- what the run reads of C's secret state -/
structure View (U : Nat) where
  (cur : Fin U → Wal U) (box : Multiset Obj × Tab) (adr : List (Nat × Ad)) (took : List (Hd × Fin U × Ad × Op))
  (ups : List (Ver × Made (sig U)))
def view (σ : Priv G) : View U := ⟨fun w => (σ.wal w).getD ⟨w, 0, [], []⟩, σ.box, σ.adr, σ.took, σ.ups⟩
def View.held (V : View U) (w : Fin U) := (V.cur w, (V.took.filter (·.2.1 = w)).map (·.2.2))
theorem run_eq {α} {ws} {m : Alg G α} {x l B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, l, B)) :
    (σ.run SC ω C ws m).1 = x ∧ view (σ.run SC ω C ws m).2 =
      { view σ with cur := fun w => ((ws.zip l).lookup w).getD ((view σ).cur w), box := B } := by
  have e : m ω C.t C.L (ws.map fun w => ((σ.wal w).getD ((SC).new ω C.L w),
    (σ.took.filter (·.2.1 = w)).map (·.2.2))) σ.box = (x, l, B) := e
  simp only [Priv.run, e, view, true_and, View.mk.injEq, and_true]
  funext w; split
  · rfl
  · rename_i c
    rw [look_none.2 fun g => c ?_]; rfl
    obtain ⟨z, a, rfl⟩ := List.mem_map.1 g; exact (List.of_mem_zip a).1
theorem run_ro {α} {ws} {m : Alg G α} {x B} (e : m ω C.t C.L (ws.map (view σ).held) σ.box = (x, [], B)) :
    (σ.run SC ω C ws m).1 = x ∧ view (σ.run SC ω C ws m).2 = { view σ with box := B } := by
  simpa using run_eq (P := P) e
def Old (τ : Nat) (ld : List Nat) : Hd → Prop | .given g => g < τ | .rest u => u ∈ ld | .slot u _ => u ∈ ld
variable (ω) in
def tk (y : Hd × NT U) : Hd × Fin U × Ad × Option (Note Nat) := (y.1, y.2.a, adv ω y.2.a y.2.k, y.2.N.map (Tm.ev ω))
variable (ω) in
def rs (T : Tab) (z : Hd × Fin U × Ad × Op) : Hd × Fin U × Ad × Option (Note Nat) := (z.1, z.2.1, z.2.2.1, note (Ho ω) T z.2.2)
theorem took_app {l : List _} {ns T T'} (e : l.map (rs (U := U) ω T) = List.map (tk ω) ns) : l.map (rs ω (T ++ T')) = ns.map (tk ω) := by
  refine Eq.trans (List.map_congr_left fun z m => ?_) e
  obtain ⟨y, -, g⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem m)
  replace g : note (Ho ω) T z.2.2 = some _ := (congrArg (·.2.2.2) g).symm
  simp only [rs, g]; congr 3
  obtain ⟨_, _, _, _ | _⟩ := z; exact g
  simp only [note, Sum.elim_inr, Option.bind_eq_some_iff] at g ⊢
  exact g.imp fun _ => .imp_left (.imp fun _ => .imp_right look_app)
variable (ω) in
/-- the table, against what A knows of it -/
structure TI (h : Hon U) (a : Aux) (T : Tab) : Prop where
  t1 : ∀ c, a.pt.lookup c ≠ some none → T.lookup c = (a.pt.lookup c).join
  t3 : ∀ c, a.pt.lookup c = some none → ∃ x ∈ ents h a, ∃ l, (x.2.1.ev ω).cell (Ho ω) x.2.2 = (c, l) ∧ T.lookup c = some l
  t2 : ∀ r ∈ a.ups, r.2.sg.memo ⊆ a.pt.map (·.1)
  me : ∀ x ∈ a.me, ∃ e, h.pend.lookup x.1 = some e ∧ x.2 = (e.ev ω).cells (Ho ω)
theorem ents_mono {h' : Hon U} {a a' : Aux} (b : ∀ {u e}, h.plans.lookup u = some e → h'.plans.lookup u = some e)
    (c : a.ups ⊆ a'.ups) : ents h a ⊆ ents h' a' := fun x m => by
  simp only [ents, List.mem_flatMap, Option.mem_toList] at m ⊢
  exact m.imp fun _ g => ⟨c g.1, g.2.imp fun _ => .imp_left b⟩
/-- new entries l, seen by A as l' -/
theorem TI.app {a a' : Aux} {T l l'} (I : TI ω h a T) (e : a'.pt = a.pt ++ l') (c : a.ups ⊆ a'.ups)
    (g1 : ∀ c, l'.lookup c ≠ some none → l.lookup c = (l'.lookup c).join) (g3 : ∀ c, l'.lookup c = some none →
      ∃ x ∈ ents h a', ∃ z, (x.2.1.ev ω).cell (Ho ω) x.2.2 = (c, z) ∧ l.lookup c = some z)
    (g2 : ∀ r ∈ a'.ups, r ∈ a.ups ∨ r.2.sg.memo ⊆ l'.map (·.1))
    (me : ∀ x ∈ a'.me, ∃ e, h.pend.lookup x.1 = some e ∧ x.2 = (e.ev ω).cells (Ho ω)) : TI ω h a' (T ++ l) := by
  refine ⟨fun c n => ?_, fun x n => ?_, fun r m => by
    rw [e, List.map_append]; exact (g2 r m).elim (List.subset_append_of_subset_left _ <| I.t2 r ·) (List.subset_append_of_subset_right _), me⟩
  · have b := I.t1 c
    rw [e, List.lookup_append] at n ⊢; rw [List.lookup_append]
    rcases d : a.pt.lookup c with _ | _ | _ <;> rw [d] at n b
    exacts [by rw [b nofun]; exact g1 c n, absurd rfl n, by rw [b nofun]; rfl]
  · rcases look_cases (e ▸ n) with d | ⟨d, f⟩
    · exact (I.t3 x d).imp fun _ g => ⟨ents_mono id c g.1, g.2.imp fun _ => .imp_right look_app⟩
    · have := I.t1 x (by simp [d])
      simpa only [List.lookup_append, this, d, Option.join_none, Option.none_or] using g3 x f
variable (P ω) in
abbrev NR (K : Book G) (L : Led) (ld : List Nat) (τ : Nat) (y : Hd × NT U) (z : Hd × Rec G) : Prop :=
  y.1 = z.1 ∧ y.2.a = z.2.owner ∧ y.2.N.v = z.2.value ∧ Good P ω L y.2 z.2.birth ∧
    y.2.k ≤ (adrs K y.2.a).length ∧ Old τ ld y.1
/-- requests kept by wallets, for the seen sessions Q.1; none is named Q.2 or later -/
def QI (Q : List (Nat × List (Fin U)) × Nat) (as : List (Nat × List (Nat × Nat))) (rq : Fin U → List (Nat × List (Nat × Nat))) :=
  (∀ x, Q.2 ≤ x → Q.1.lookup x = none ∧ as.lookup x = none ∧ ∀ w, (rq w).lookup x = none) ∧
  ∀ x ws, Q.1.lookup x = some ws → ws.head?.bind (fun w => (rq w).lookup x) = as.lookup x
theorem QI.next {sn sn' ρ as as'} {rq rq' : Fin U → _} (I : QI (sn, ρ) as rq) (g : ∀ x ≠ ρ, sn'.lookup x = sn.lookup x ∧
    as'.lookup x = as.lookup x ∧ ∀ w, (rq' w).lookup x = (rq w).lookup x)
    (g' : ∀ ws, sn'.lookup ρ = some ws → ws.head?.bind (fun w => (rq' w).lookup ρ) = as'.lookup ρ) :
    QI (sn', ρ + 1) as' rq' := by
  refine ⟨fun x l => ?_, fun x ws e => ?_⟩
  · simp only [g x (Nat.ne_of_gt l)]; exact I.1 x (Nat.le_of_lt l)
  · by_cases c : x = ρ
    · subst c; exact g' ws e
    · simp only [g x c] at e ⊢; exact I.2 x ws e
variable (P ω s) in
structure RInv (K : Book G) (ps : List (Nat × (Bool → Side G))) (fs : List Frm × List Frm) (L : Led) (ld : List Nat) (τ : Nat)
    (Q : List (Nat × List (Fin U)) × Nat) (h : Hon U) (a : Aux) (V : View U) : Prop where
  wal : ∀ w, (V.cur w).a = w ∧ (V.cur w).n = (adrs K w).length
  w1 : ∀ u p, K.pays.lookup u = some p → (V.cur p.w).plans.lookup u = (h.pend.lookup u).map (·.ev ω)
  w2 : ∀ u, K.pays.lookup u = none → h.pend.lookup u = none ∧ ∀ w, (V.cur w).plans.lookup u = none
  box : V.box.1 = a.B
  took : V.took.map (rs ω V.box.2) = h.notes.map (tk ω)
  nts : List.Forall₂ (NR P ω K L ld τ) h.notes K.notes
  adr : ∀ r w, K.adr.lookup r = some w → resA V.adr r = some (adv ω w ((adrs K w).idxOf r + 1))
  adr0 : ∀ x, K.adr.lookup (.inr x) = none → V.adr.lookup x = none
  nd : ∀ w, ((List.range ((adrs K w).length + 1)).map (pkv ω w)).Nodup
  pend : ∀ u p, K.pays.lookup u = some p → (Shape P K p ↔ (h.pend.lookup u).isSome) ∧
    (∀ x ∈ p.ins, (K.notes.lookup x).isSome) ∧ ∀ e, h.pend.lookup u = some e → Srv P ω V.adr p e ∧
      List.Forall₂ (fun x y => h.notes.lookup x = some y) p.ins e.ins ∧ e.w = (p.rest K 0).toNat ∧
      ((P.last p.info = none → e.em = none) ∧ (Dial.cap p.info = none → e.fc = none)) ∧ ∀ y ∈ K.vers.find? fun y : Ver => y.u = u, e.em = P.em p.info y.r ∧ e.fc = room p.info y.f
  live : ∀ u p, ps.lookup u = some p → K.pays.lookup u = some (p s) ∧ (p false).common = (p s).common ∧ ∃ e,
    h.pend.lookup u = some e ∧ h.plans.lookup u = some (e.live ω)
  live0 : ∀ u, ps.lookup u = none → h.plans.lookup u = none
  u1 : ∀ x ∈ V.ups, x.1 ∈ K.vers ∧ ∃ e, h.pend.lookup x.1.u = some e ∧ x.2 = made P (Ho ω) (e.ev ω) x.1.r x.1.f
  u2 : ∀ y ∈ K.vers, y.s < τ ∧ (K.pays.lookup y.u).isSome ∧ ((h.pend.lookup y.u).isSome → ∃ m, (y, m) ∈ V.ups)
  u3 : ∀ y ∈ K.vers, ∀ y' ∈ K.vers, y.s = y'.s → y = y'
  a1 : ∀ r ∈ a.ups, r.1 ∈ fs.1 ∧ ∃ e ℓ, h.pend.lookup r.1.u = some e ∧ r.2 = bodyR ω (e.ev ω) r.1 ℓ ∧ P.ix ℓ = r.1.e
  a2 : ∀ y ∈ fs.1, (∃ Y, (y, Y) ∈ a.ups) ∧ ∃ x ∈ V.ups, form P x.1 = y ∧ x.1.form P.E ∈ fs.2
  gvn : ∀ y ∈ a.gv, ∃ w g b, K.adr.lookup (.inl (y.2.1.pk, y.1.2)) = some w ∧
    (g, ⟨w, (adrs K w).idxOf (.inl (y.2.1.pk, y.1.2)) + 1, y.2.1.map .w, .w y.2.2, 0, b⟩) ∈ h.notes
  q : QI Q a.asked fun w => (V.cur w).reqs
  ow : ∀ x ∈ a.ow, ∃ e, h.pend.lookup x.1 = some e ∧ ∀ y ℓ, x.2 ∈ vals [bodyR ω (e.ev ω) y ℓ]
  ti : TI ω h a V.box.2
variable {K : Book (sig U)} {ps : List (Nat × (Bool → Side (sig U)))} {fs : List Frm × List Frm} {L : Led} {ld : List Nat} {τ : Nat}
  {Q : List (Nat × List (Fin U)) × Nat} {a : Aux} {V : View U}
local notation "RI" => RInv P ω s
theorem Old.mono {τ' ld' x} (o : Old τ ld x) (g : τ ≤ τ') (l : ld ⊆ ld') : Old τ' ld' x := by
  cases x; exacts [Nat.lt_of_lt_of_le o g, l o, l o]
theorem RInv.tick (I : RI K ps fs L ld τ Q h a V) {K'} (e1 : K'.adr = K.adr) (e2 : K'.notes = K.notes)
    (e3 : K'.pays = K.pays) (e4 : K'.vers = K.vers) {τ'} (g : τ ≤ τ') : RI K' ps fs L ld τ' Q h a V := by
  obtain ⟨⟩ := K; obtain ⟨⟩ := K'; simp only at e1 e2 e3 e4; subst e1 e2 e3 e4
  exact ⟨I.wal, I.w1, I.w2, I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f.mono g fun _ => id⟩,
    I.adr, I.adr0, I.nd, I.pend, I.live, I.live0, I.u1, fun y m => (I.u2 y m).imp_left (·.trans_le g), I.u3, I.a1, I.a2,
    I.gvn, I.q, I.ow, I.ti⟩
theorem f2_lookup {α β γ : Type} [BEq α] [LawfulBEq α] {R : α × β → α × γ → Prop} {l l' x z}
    (f : List.Forall₂ (fun y z => y.1 = z.1 ∧ R y z) l l') (e : l'.lookup x = some z) :
    ∃ y, l.lookup x = some y ∧ R (x, y) (x, z) := by
  induction f with
  | nil => cases e
  | @cons a b _ _ g _ ih =>
    obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b; obtain ⟨rfl, g⟩ := g
    by_cases c : x = a
    · subst c; simp at e; subst e; exact ⟨a', by simp, g⟩
    · have : (x == a) = false := by simpa using c
      simp only [List.lookup, this] at e ⊢; exact ih e
theorem look_ne {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x y z} (c : x ≠ y) :
    (l ++ [(y, z)]).lookup x = l.lookup x := by
  have : (x == y) = false := by simpa using c
  simp [List.lookup_append, List.lookup, this]
theorem mapM_f2 {α β} {f : α → Option β} {l l'} (g : List.Forall₂ (fun a b => f a = some b) l l') : l.mapM f = some l' := by
  induction g with
  | nil => rfl
  | cons a _ ih => simp [List.mapM_cons, a, ih]
theorem RInv.look (I : RI K ps fs L ld τ Q h a V) {x z} (e : K.notes.lookup x = some z) : ∃ y, h.notes.lookup x = some y ∧
    y.a = z.owner ∧ y.N.v = z.value ∧ Good P ω L y z.birth ∧ y.k ≤ (adrs K y.a).length :=
  (f2_lookup I.nts e).imp fun _ g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1⟩
theorem RInv.tlook (I : RI K ps fs L ld τ Q h a V) {x y} (e : h.notes.lookup x = some y) :
    ∃ o, V.took.lookup x = some (y.a, adv ω y.a y.k, o) ∧ note (Ho ω) V.box.2 (adv ω y.a y.k, o) = some (y.N.map EV) := by
  have := (look_map (fun z : Fin U × Ad × Op => (z.1, z.2.1, note (Ho ω) V.box.2 z.2)) x V.took).symm.trans ((congrArg _ I.took).trans
    (look_map (fun y : NT U => (y.a, adv ω y.a y.k, some (y.N.map EV))) x _))
  obtain ⟨⟨_, _, o⟩, b, c⟩ := Option.map_eq_some_iff.1 (e ▸ this)
  simp only [Prod.mk.injEq] at c; obtain ⟨rfl, rfl, c⟩ := c; exact ⟨o, b, c⟩
theorem RInv.idx (I : RI K ps fs L ld τ Q h a V) {w k} (l : k ≤ (adrs K w).length) :
    (V.cur w).idx ω (adv ω w k) = k := by
  have := (List.Nodup.of_map (·.1) (l := (List.range ((adrs K w).length + 1)).map (adv ω w))
    (by rw [List.map_map]; exact I.nd w)).idxOf_getElem (i := k) (by simp; omega)
  rw [Wal.idx, (I.wal w).1, (I.wal w).2]
  exact (by simpa using this : List.idxOf _ (List.map (adv ω w) _) = k)
theorem idx_le {r w} (e : K.adr.lookup r = some w) : (adrs K w).idxOf r + 1 ≤ (adrs K w).length :=
  (List.getElem?_eq_some_iff.1 (adr_idx e)).1
theorem Srv.mono {adr adr' p} {e : TE U} (v : Srv P ω adr p e) (g : ∀ r x, resA adr r = some x → resA adr' r = some x) :
    Srv P ω adr' p e :=
  have m : ∀ {r} {f : Ad → Nat} {y}, (resA adr r).map f = some y → (resA adr' r).map f = some y := fun b =>
    let ⟨x, c, d⟩ := Option.map_eq_some_iff.1 b; Option.map_eq_some_iff.2 ⟨x, g _ _ c, d⟩
  ⟨v.q, v.ins, v.outs.imp fun _ _ b => ⟨b.1, m b.2⟩, v.le, v.eks.1.imp fun _ _ => m, v.eks.2⟩
theorem RInv.addAdr (I : RI K ps fs L ld τ Q h a V) {w r adr' τ'}
    (g : ∀ k ∈ List.range ((adrs K w).length + 1), pkv ω w k ≠ pkv ω w ((adrs K w).length + 1))
    (m : ∀ r x, resA V.adr r = some x → resA adr' r = some x)
    (n : K.adr.lookup r = none → resA adr' r = some (adv ω w ((adrs K w).length + 1)))
    (o : ∀ x, .inr x ≠ r → V.adr.lookup x = none → adr'.lookup x = none) : RI (K.add τ' r (.addr w)) ps fs L ld τ Q h a
      { V with cur := fun w' => ([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w'), adr := adr' } := by
  have pl : ∀ w', (([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w')).plans = (V.cur w').plans :=
    fun w' => by
      by_cases c : w' = w
      · simp [c]
      · rw [look_none.2 (by simpa using c)]; rfl
  have rq : (fun w' => (([(w, { V.cur w with n := (V.cur w).n + 1 })].lookup w').getD (V.cur w')).reqs) =
      fun w' => (V.cur w').reqs := funext fun w' => by
    by_cases c : w' = w
    · simp [c]
    · rw [look_none.2 (by simpa using c)]; rfl
  have ix : ∀ {r' w'}, K.adr.lookup r' = some w' → (adrs (K.add τ' r (.addr w)) w').idxOf r' = (adrs K w').idxOf r' :=
    fun e => by rw [adrs_add, List.idxOf_append_of_mem (List.mem_of_getElem? (adr_idx e))]
  have e3 : (K.add τ' r (.addr w)).pays = K.pays := List.append_nil _
  have e4 : (K.add τ' r (.addr w)).vers = K.vers := List.append_nil _
  refine ⟨fun w' => ?_, e3 ▸ fun u p e => (pl _).symm ▸ I.w1 u p e, e3 ▸ fun u e => ⟨(I.w2 u e).1, fun w' => (pl _).symm ▸ (I.w2 u e).2 w'⟩,
    I.box, I.took, I.nts.imp fun _ _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e.trans (by rw [adrs_add]; simp), f⟩,
    fun r' w' e => ?_, fun x e => ?_, fun w' => ?_, e3 ▸ fun u p e => (I.pend u p e).imp_right (.imp_right fun b e c =>
      e4 ▸ (b e c).imp_left (·.mono m)), e3 ▸ I.live, I.live0, e4 ▸ I.u1, e3 ▸ e4 ▸ I.u2, e4 ▸ I.u3, I.a1, I.a2,
    fun y b => ?_, rq ▸ I.q, I.ow, I.ti⟩
  · rw [adrs_add]
    by_cases c : w' = w
    · simp [c, I.wal w]
    · simp only []; rw [look_none.2 (by simpa using c), if_neg (Ne.symm c)]; simpa using I.wal w'
  · rcases look_cases e with b | ⟨b, c⟩
    · rw [ix b]; exact m _ _ (I.adr _ _ b)
    · obtain ⟨rfl, rfl⟩ := look_one c
      rw [adrs_add, if_pos rfl, List.idxOf_append_of_notMem fun c => look_none.1 b (by
        obtain ⟨z, d, e⟩ := List.mem_map.1 c; exact List.mem_map.2 ⟨z, (List.mem_filter.1 d).1, e⟩)]
      simpa using n b
  · have := look_none.1 e
    simp only [Book.add, List.map_append, List.mem_append, not_or] at this
    exact o x (by simpa using this.2) (I.adr0 x (look_none.2 this.1))
  · rw [adrs_add]; split
    · subst w'
      rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, List.nodup_append]
      exact ⟨I.nd w, by simp, List.forall_mem_map.2 fun k b => by simpa using g k b⟩
    · simpa using I.nd w'
  · obtain ⟨w', z, _, c, d⟩ := I.gvn y b
    exact ⟨w', z, _, look_app c, (ix c).symm ▸ d⟩
theorem RInv.addVer (I : RI K ps fs L ld τ Q h a V) {y : Ver} (e : y.s = τ) (b : (K.pays.lookup y.u).isSome)
    (em : ∀ p e, K.pays.lookup y.u = some p → h.pend.lookup y.u = some e → (K.vers.find? fun z : Ver => z.u = y.u) = none → e.em = P.em p.info y.r ∧ e.fc = room p.info y.f) :
    RI { K with vers := K.vers ++ [y] } ps fs L ld (τ + 1) Q h a
      { V with ups := V.ups ++ (h.pend.lookup y.u).toList.map fun e => (y, made P (Ho ω) (e.ev ω) y.r y.f) } := by
  have J := I.tick rfl rfl rfl rfl (Nat.le_succ τ)
  refine ⟨J.wal, J.w1, J.w2, J.box, J.took, J.nts, J.adr, J.adr0, J.nd, fun u p c => (J.pend u p c).imp_right (.imp_right fun g e d =>
      (g e d).imp_right (.imp_right (.imp_right (.imp_right fun f z m => by
        rcases Option.or_eq_some_iff.1 (List.find?_append ▸ m :) with m | ⟨n, m⟩; exact f z m
        cases List.mem_singleton.1 (List.mem_of_find?_eq_some m); have q := List.find?_some m; cases of_decide_eq_true q; exact em p e c d n)))), J.live, J.live0,
    List.forall_mem_append.2 ⟨fun x m => (I.u1 x m).imp_left (List.mem_append_left _), List.forall_mem_map.2 fun z m =>
      ⟨by simp, z, by simpa using m, rfl⟩⟩,
    List.forall_mem_append.2 ⟨fun z m => (J.u2 z m).imp_right (.imp_right fun g c => (g c).imp fun _ => List.mem_append_left _),
      List.forall_mem_singleton.2 ⟨by omega, b, fun c => ?_⟩⟩, fun z m z' m' c => ?_, J.a1,
    fun z m => (J.a2 z m).imp_right fun ⟨x, c, d⟩ => ⟨x, List.mem_append_left _ c, d⟩, J.gvn, J.q, J.ow, J.ti⟩
  · obtain ⟨z, c⟩ := Option.isSome_iff_exists.1 c; exact ⟨_, List.mem_append_right _ (by rw [c]; exact .head _)⟩
  · simp only [List.mem_append, List.mem_singleton] at m m'
    rcases m with m | rfl <;> rcases m' with m' | rfl
    exacts [I.u3 z m z' m' c, by have := (I.u2 z m).1; omega, by have := (I.u2 z' m').1; omega, rfl]
theorem RInv.addPay (I : RI K ps fs L ld τ Q h a V) {u p} {x : Option (TE U)} {cur' : Fin U → Wal U}
    (n : K.pays.lookup u = none) (sh : Shape P K p ↔ x.isSome) (i : ∀ x ∈ p.ins, (K.notes.lookup x).isSome)
    (v : ∀ e, x = some e → Srv P ω V.adr p e ∧
      List.Forall₂ (fun x y => h.notes.lookup x = some y) p.ins e.ins ∧ e.w = (p.rest K 0).toNat ∧ ((P.last p.info = none → e.em = none) ∧ (Dial.cap p.info = none → e.fc = none)))
    (c1 : ∀ w, (cur' w).a = (V.cur w).a ∧ (cur' w).n = (V.cur w).n ∧
      ∀ u' ≠ u, (cur' w).plans.lookup u' = (V.cur w).plans.lookup u') (c2 : (cur' p.w).plans.lookup u = x.map (·.ev ω))
    (c3 : ∀ w, (cur' w).reqs = (V.cur w).reqs) :
    RI { K with pays := K.pays ++ [(u, p)] } ps fs L ld τ Q { h with pend := h.pend ++ x.toList.map (u, ·) } a
      { V with cur := cur' } := by
  have pe : ∀ u' ≠ u, (h.pend ++ x.toList.map (u, ·)).lookup u' = h.pend.lookup u' := fun u' c => by
    cases x; simp; exact look_ne c
  have pu : (h.pend ++ x.toList.map (u, ·)).lookup u = x := by
    cases x; simpa using (I.w2 u n).1; exact look_new (I.w2 u n).1
  have ne : ∀ {u' p'}, K.pays.lookup u' = some p' → u' ≠ u := fun e c => by rw [c, n] at e; cases e
  refine ⟨fun w => by rw [(c1 w).1, (c1 w).2.1]; exact I.wal w, fun u' p' e => ?_, fun u' e => ?_, I.box, I.took, I.nts,
    I.adr, I.adr0, I.nd, fun u' p' e => ?_, fun u' p' e => ?_, I.live0,
    fun z m => (I.u1 z m).imp_right fun ⟨e, b, c⟩ => ⟨e, look_app b, c⟩, fun z m => ?_, I.u3,
    fun z m => (I.a1 z m).imp_right fun ⟨e, an, b, c⟩ => ⟨e, an, look_app b, c⟩, I.a2, I.gvn, by simp only [c3]; exact I.q,
    fun z m => (I.ow z m).imp fun _ => .imp_left look_app, I.ti.1, I.ti.2, I.ti.3, fun z m => (I.ti.me z m).imp fun _ => .imp_left look_app⟩
  · rcases look_cases e with e | ⟨-, e⟩
    · simp only [(c1 _).2.2 _ (ne e), pe _ (ne e)]; exact I.w1 _ _ e
    · obtain ⟨rfl, rfl⟩ := look_one e; simp only [pu, c2]
  · have c : u' ≠ u := fun c => by rw [c, look_new n] at e; cases e
    rw [look_ne c] at e
    simp only [(c1 _).2.2 _ c, pe _ c]; exact I.w2 _ e
  · rcases look_cases e with e | ⟨-, e⟩
    · simp only [pe _ (ne e)]; exact I.pend _ _ e
    · obtain ⟨rfl, rfl⟩ := look_one e; simp only [pu]; exact ⟨sh, i, fun e c => (v e c).imp_right (.imp_right (.imp_right fun g => ⟨g, fun y m => by
        have := (I.u2 y (List.mem_of_find?_eq_some m)).2.1; have q := List.find?_some (Option.mem_def.1 m); rw [of_decide_eq_true q, n] at this; cases this⟩))⟩
  · obtain ⟨b, c, e, f, g⟩ := I.live _ _ e; exact ⟨look_app b, c, e, look_app f, g⟩
  · obtain ⟨b, c, d⟩ := I.u2 z m
    obtain ⟨p', c⟩ := Option.isSome_iff_exists.1 c
    exact ⟨b, by simp only [look_app c]; rfl, by simp only [pe _ (ne c)]; exact d⟩
theorem outs_le {p : Side G} {m} (w : ∀ o ∈ p.outs, o.2.1 → o.2.2.2 ≤ m) :
    (∀ o ∈ p.outs, o.2.2.2 ≤ m) ↔ ∀ j < p.slots.length, ∀ o ∈ p.opn j, o.2 ≤ m := by
  constructor
  · intro g j _ o e
    unfold Side.opn at e; split at e <;> cases e
    exact g (j, false, .inl _, _) (mem_outs.2 ⟨_, ‹_›, rfl⟩)
  · intro g o b
    cases c : o.2.1
    · obtain ⟨z, -, e⟩ := (out_name (u := 0) b).2.2 c
      obtain ⟨x, d, -⟩ := mem_outs.1 b
      exact g o.1 (List.getElem?_eq_some_iff.1 d).1 _ e
    · exact w o b c
theorem RInv.free (I : RI K ps fs L ld τ Q h a V) {p} {e : TE U} {y : Ver}
    (i : List.Forall₂ (fun x y => h.notes.lookup x = some y) p.ins e.ins) (w : e.w = (p.rest K 0).toNat)
    (w1 : W1 K p L.length y.r) (w2 : W2 P.M K p y.f) (em : ∀ m ∈ e.em, P.ix y.r ≤ m) (fc : ∀ m ∈ e.fc, y.f ≤ m) : DenS ω t (freeT P t L e.ins) fun _ =>
      release (U := U) P (Ho ω) (e.ev ω) y L = some ⟨[], some (made P (Ho ω) (e.ev ω) y.r y.f)⟩ := by
  refine (DenS.needAll _ fun _ _ => DenOf.unspentT _ _).bind fun _ u => (DenS.needAll (fun x : (NT U × Nat) × NT U × Nat =>
    x.1.2 = x.2.2 || !decide (EV (tm (x.1.1.nf 0)) = EV (tm (x.2.1.nf 0)))) fun _ _ => ?_).imp fun _ d => if_pos ⟨w1.1, ⟨fm_ok ?_ fc, em⟩, ?_,
    List.forall_mem_map.2 fun x m => ⟨?_, u x m⟩⟩
  · exact (Den.eqT _ _).bind (.pure rfl)
  · have := w2.2.1; simp only [TE.ev, TE.ev0, w, Side.rest] at this ⊢; omega
  · simp only [TE.ev, TE.ev0, List.map_map, List.Nodup, List.pairwise_map]; rw [List.pairwise_iff_getElem]
    intro i j a b l g
    have := d ((_, i), (_, j)) (List.mem_product.2 ⟨mem_zi (List.getElem?_eq_getElem a), mem_zi (List.getElem?_eq_getElem b)⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, nf_ev] at this
    exact this.resolve_left l.ne (congrArg (fun m => Ho ω .nf [m, 0]) g)
  · obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨z, b, c⟩ := (f2_get i).2 m
    obtain ⟨-, r, d, f⟩ := w1.2.2 z (List.mem_of_getElem? b)
    obtain ⟨y', g', -, -, g, -⟩ := I.look d
    cases c.symm.trans g'; exact g.cm.1.trans f
variable (ω) in
/-- the real word of a label -/
def valR (K : Book G) (h : Hon U) : Sym U → Nat
  | .chg y => (h.pend.lookup y.u).elim 0 fun e => EV (tm (U := U) (.ch e.t y.e (tm (.pk e.a 0), e.w - y.f) (e.live ω).tx))
  | .A u q => (h.pend.lookup u).elim 0 fun e => (e.ev ω).word (Ho ω) 0 0 (.A q)
  | .lab (.note x, f) => (h.notes.lookup x).elim 0 fun y => Ho ω .nf [y.mkv ω, f]
  | .lab (.out u j, b) => (h.pend.lookup u).elim 0 fun e => (K.pays.lookup u).elim 0 fun p =>
      (e.ev ω).tg (Ho ω) (b = 1) ((sl p).idxOf j - e.ins.length)
  | _ => 0
theorem RInv.words (I : RI K ps fs L ld τ Q h a V) {H : Hist G} {y : Frm} {p e} (b : H.pays.lookup y.u = some p)
    (k : K.pays.lookup y.u = some (p s)) (c : (p false).common = (p s).common) (d : h.pend.lookup y.u = some e) (ℓ) :
    ((bodyR ω (e.ev ω) y ℓ).sg.names ++ vals [bodyR ω (e.ev ω) y ℓ]).Perm ((syms s H y).map (valR ω K h)) := by
  obtain ⟨v, i, -⟩ := (I.pend _ _ k).2.2 e d
  simp only [PrimeInBand.vals, bodyR, body, syms, b, (Prod.mk.inj c).1, Option.toList_some, List.flatMap_singleton, List.map_cons,
    List.flatMap_map, List.map_flatMap, valR, ny, d, Option.elim, List.map_nil, List.map_append, List.map_map, Function.comp_def]
  have p1 := perm_perm (e.live ω).c
  have lc : (e.live ω).c.length = (e.ev ω).n := live_len e
  rw [← map_getD (perm _), perm_len, lc] at p1
  have p2 := sl_perm (p s)
  rw [← map_getD (sl _), (sl_perm _).length_eq, List.length_range] at p2
  refine .append (.of_eq (by rw [v.len]; rfl)) ?_
  refine .cons _ (.trans (.trans (.of_eq ?_) (p1.flatMap_right fun j => [false, true].map fun g => (e.ev ω).ins[j]?.elim
    ((e.ev ω).tg (Ho ω) g (j - (e.ev ω).ins.length)) fun x => Ho ω .nf [x.1, y.e + g.toNat]))
    (.trans (.of_eq ?_) (p2.flatMap_right _)))
  · rw [List.flatMap_map]; rfl
  rw [List.flatMap_map, v.len]
  refine List.flatMap_congr fun j m => ?_
  have m := List.mem_range.1 m
  simp only [show (e.ev ω).ins = e.ins.map _ from rfl, List.getElem?_map, List.length_map]
  cases g : e.ins[j]? with
  | some x =>
    obtain ⟨z, d1, d2⟩ := (f2_get i).2 g
    simp [Side.name, show (p s).slots[(sl (p s))[j]?.getD 0]? = _ from sl_in d1, lab, Thing.isOut, d2]
  | none =>
    have := List.getElem?_eq_none_iff.1 g
    obtain ⟨o, d1⟩ : ∃ o, (p s).outs[j - e.ins.length]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by rw [← sl_len, ← v.ins] at m; omega)⟩
    have e1 := sl_out d1
    rw [← v.ins, Nat.add_sub_cancel' this] at e1
    have e2 : (sl (p s)).idxOf o.1 = j := by
      have l : j < (sl (p s)).length := by rwa [(sl_perm _).length_eq, List.length_range]
      rw [← e1, getD_lt l, (sl_nd _).idxOf_getElem]
    simp only [e1, (out_name (List.mem_of_getElem? d1)).1, lab, Thing.isOut, if_true, d, k, e2]; rfl
variable (P ω s F C σ a) in
/-- the outcome of a Pay or Redo -/
def Ran (i : Ins G) (y : Ver) (h' : Hon U) : Prop :=
  let r := σ.exec (scheme P) ω s C i
  let m := fun e : TE U => made P (Ho ω) (e.ev ω) y.r y.f
  r.1 = (h'.pend.lookup y.u).map (fun e => ⟨[], some (m e)⟩) ∧ r.2.ups = σ.ups ∧
  RInv P ω s ((C.K s).add C.t (.inr C.t) i) C.pays (F, C.forms) C.L C.landed (C.t + 1) ((C.K s).seen, C.t) h' a
    { view r.2 with ups := σ.ups ++ (h'.pend.lookup y.u).toList.map fun e => (y, m e) } ∧
  (h'.pend.lookup y.u = none → RInv P ω s (C.K s) C.pays (F, C.forms) C.L C.landed C.t ((C.K s).seen, C.t) h' a (view r.2))
variable (P ω s F) in
abbrev RC (C : Pub G) := RInv P ω s (C.K s) C.pays (F, C.forms) C.L C.landed C.t ((C.K s).seen, C.t)
theorem exec_redo (I : RC P ω s F C h a (view σ)) {u r f} (ok : (C.K s).ok P.M C.L.length (.redo u r f))
    (li : inTime P (C.K s) (.redo u r f)) (lc : capped (C.K s) (.redo u r f)) :
    DenS ω t (execT P s t C h (.redo u r f)) (Ran P ω s F C σ a (.redo u r f) ⟨C.t, u, r, f⟩) := by
  obtain ⟨p, b, w1, w2⟩ := of_decide_eq_true ok
  replace b : (C.K s).pays.lookup u = some p := b
  replace li := of_decide_eq_true li p b
  replace lc := of_decide_eq_true lc p b
  obtain ⟨e1, e2⟩ := run_ro (P := P) (ω := ω) (C := C) (σ := σ) (ws := (C.K s).who (.redo u r f))
    (m := (SC).redo ⟨C.t, u, r, f⟩) (B := σ.box)
    (x := (h.pend.lookup u).bind fun e => release P (Ho ω) (e.ev ω) ⟨C.t, u, r, f⟩ C.L) (by
      simp only [scheme, Book.who, b, Option.toList_some, List.flatMap_singleton, List.map_cons, List.head?_cons,
        Option.bind_some, View.held, I.w1 u p b, Option.bind_map]; rfl)
  have fin : (h.pend.lookup u).bind (fun e => release P (Ho ω) (e.ev ω) ⟨C.t, u, r, f⟩ C.L) = _ →
      Ran P ω s F C σ a (.redo u r f) ⟨C.t, u, r, f⟩ h := fun e => ⟨e1.trans e, rfl, by
    erw [e2]; exact (I.addVer (y := ⟨C.t, u, r, f⟩) rfl (by simp [b]) fun p' e c d n => by
      cases b.symm.trans c
      constructor; swap
      · cases l : Dial.cap p.info; rw [room, l]; exact ((I.pend u p b).2.2 e d).2.2.2.1.2 l
        obtain ⟨_, g, -⟩ := lc _ l; cases n.symm.trans g
      cases l : P.last p.info; rw [Par.em, l]; exact ((I.pend u p b).2.2 e d).2.2.2.1.1 l
      obtain ⟨_, g, -⟩ := li _ l; cases n.symm.trans g).tick (by exact List.append_nil _) (by rfl)
      (by exact List.append_nil _) (by rfl) le_rfl,
    fun _ => by erw [e2]; exact I⟩
  simp only [execT]
  cases c : h.pend.lookup u with
  | none => exact .of (.pure rfl) (fin (by simp [c]))
  | some e =>
    obtain ⟨v, i, w, m0, m1⟩ := (I.pend u p b).2.2 e c
    exact (I.free (y := ⟨C.t, u, r, f⟩) i w w1 w2 (fun m g => by
      cases l : P.last p.info; rw [m0.1 l] at g; cases g
      obtain ⟨z, a, d⟩ := li _ l; rw [(m1 z a).1, Par.em, l] at g; cases g; exact d) fun m g => by
      cases l : Dial.cap p.info; rw [m0.2 l] at g; cases g
      obtain ⟨z, a, d⟩ := lc _ l; rw [(m1 z a).2, room, l] at g; cases g; exact d).bind fun _ g => .of (.pure rfl) (fin (by simp [c, g]))
end PrivacyGame.PrimeInBand
