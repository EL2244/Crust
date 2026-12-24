import InBand.CheckedSymbolicPlay
/-! The invariant of the ideal side: shown words W by public location, and the nodes they stand for on side s. -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial]
variable {U : Nat} (P : Par)
local notation "G" => sig U
inductive Loc (U : Nat) | pos (a : Pos (sig U)) | rc (i : Nat) (p : Pay (sig U)) (u q : Nat) (o : (Ad × Nat) × Nat) (b : Bool)
  | A (u q : Nat) | chg (y : Frm) | fw (u : Nat) | cel (i : Nat) (p : Pay (sig U)) (u q : Nat) | fil (u m : Nat) | X (u : Nat) (c : Option Bool)
def Loc.sym (s : Bool) (π : List (List Nat)) : Loc U → Sym U
  | .pos a => .lab (a.label s π) | .rc i p u q o b => .rc ((Pos.opn i p u q false).label s π) o b q
  | .A u q => .A u q | .chg y => .chg (ny y) | .fw u => .fw u | .X u c => .X u c
  | .cel i p u q => .cel ((Pos.opn i p u q false).label s π) | .fil u m => .fil u m
def Loc.Ok (H : Hist G) : Loc U → Prop
  | .pos a => a.Ok H | .rc i p u q .. | .cel i p u q => (Pos.opn i p u q false).Ok H | .chg y => y ∈ H.forms | _ => True
def loc (i : Nat) (p : Pay G) (y : Frm) : Key → Loc U
  | .A q => .A y.u q | .chg => .chg y | .fw => .fw y.u | .X c => .X y.u c | .tg q b => .pos (.ver i p y q b)
def rl : Bool → Nat | true => 1 | false => 2
section
variable (ps : List (Nat × Pay (sig U))) (s : Bool) (h : Hon U)
def OutAt (u : Nat) (e : TE U) (i : Nat) (o : Nat × Bool × (Ad ⊕ Nat) × Nat) : Prop :=
  h.plans.lookup u = some e ∧ ∃ p, ps.lookup u = some p ∧ (p s).outs[i]? = some o
def ShutAt (u m i : Nat) : Prop := ∃ p, ps.lookup u = some p ∧ (shut (p s))[m]? = some i
inductive Int : Sym U → Id U → Prop
  | nf {x y f} : h.key x = some y → Int (.lab (x, f)) (y.nf f)
  | cm {u e i j o} : OutAt ps s h u e i (j, o) → e.sg.isSome → Int (.lab (.out u j, 0)) (.nt false e.t (i + 1) (e.out i) e.tx (e.ek i).2)
  | pad {u e i j o} : OutAt ps s h u e i (j, o) → Int (.lab (.out u j, 1)) (.nt true e.t (i + 1) (e.out i) (e.ψ i) (e.ek i).2)
  | rc {u e i j a v z b q} : z = (e.ek i).2 → OutAt ps s h u e i (j, false, .inl a, v) → q < e.c.length ∧ e.act q = e.ins.length + i ∧
      e.ψ i = tm (e.rk (e.act q)) → Int (.rc (.out u j, 0) ((a, v), z) b q) (.co e.t (rl b) (i + 1))
  | cel {u e i j o} : OutAt ps s h u e i (j, false, o) → Int (.cel (.out u j, 0)) (.ce e.t (i + 1) (e.out i) (e.ek i) (e.ψ i))
  | sea {u m e i j o} : ShutAt ps s u m i → OutAt ps s h u e i (j, true, o) → Int (.fil u m) (.ce e.t (i + 1) (e.out i) (e.ek i) (e.ψ i))
  | fil {u m e i} : ShutAt ps s u m i → (∃ p, ps.lookup u = some p ∧ (p s).outs[i]? = none) → h.plans.lookup u = some e →
      i + 4 ≠ e.memo.length → Int (.fil u m) (.co e.t (i + 4) (worth e.memo.length (e.w - e.fm) e.fm i))
  | zp {u m e i} : ShutAt ps s u m i → (∃ p, ps.lookup u = some p ∧ (p s).outs[i]? = none) → h.plans.lookup u = some e →
      i + 4 = e.memo.length → Int (.fil u m) (.co (e.t.1, none) 3 0)
  | A {u e q} : h.plans.lookup u = some e → q < e.c.length → Int (.A u q) (e.rk (e.act q))
  | chg {u e ep} : h.plans.lookup u = some e → e.sg.isSome → Int (.chg ⟨u, ep, 0⟩) (.ch e.t ep (tm (.pk e.a 0), 0) e.tx)
  | X {u e} : h.plans.lookup u = some e → Int (.X u none) e.rx
  | xc {u e} : h.plans.lookup u = some e → e.sg.isSome → Int (.X u false) (.nt false e.t 0 e.xo e.tx 0)
  | xp {u e} : h.plans.lookup u = some e → Int (.X u true) (.nt true e.t 0 e.xo (tm e.rx) 0)
  | fw {u e} : h.plans.lookup u = some e → Int (.fw u) e.fw
structure Fit (K : Book G) (p : Side G) (e : TE U) : Prop where
  ins : List.Forall₂ (fun x y => h.notes.lookup x = some y) p.ins e.ins
  outs : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ ∀ a, o.2.2.1 = .inl a → y.1 = .w a.1) p.outs e.outs ∧
    List.Forall₂ (fun o y => y.2 = p.txt o.1 ∧ ∀ a, o.2.2.1 = .inl a → y.1 = .w a.2) p.outs e.eks ∧ e.memo = p.memo
  w : e.w = (p.rest K 0).toNat
structure Link (K : Book G) (t : Nat) (π : List (List Nat)) : Prop where
  keys : h.plans.map (·.1) = ps.map (·.1)
  lenπ : π.length = ps.length
  ent : ∀ u p e, ps.lookup u = some p → h.plans.lookup u = some e → Fit h K (p s) e ∧ e.c.length = (p s).slots.length ∧
    (perm e.c).map ((sl (p s)).getD · 0) = perm (π.getD ((ps.map (·.1)).idxOf u) [])
  src : ∀ x ∈ h.plans, ∃ e, (x.1, e) ∈ h.pend ∧ x.2.t = e.t
  has : ∀ u p, K.pays.lookup u = some p → Shape P K p → (h.pend.lookup u).isSome
  pend : ∀ u p e, K.pays.lookup u = some p → h.pend.lookup u = some e → Fit h K p e
  z : ∀ x ∈ h.pend, (K.pays.lookup x.1).isSome ∧ x.2.t.1 < t
  zi : ∀ x ∈ h.pend, ∀ y ∈ h.pend, x.2.t.1 = y.2.t.1 → x.1 = y.1
def Kind (gv : List ((Nat × Nat) × Note Nat × Nat)) (D : List (Id U × Nat)) (y : Hd × NT U) : Prop := match y.1 with
  | .given g => ∃ x, (∃ k, ((g, k), x) ∈ gv ∧ (.ek y.2.a (Dial.kx y.2.k), k) ∈ D) ∧ (y.2.N = x.1.map .w ∧ y.2.id = .w x.2) ∧
      (.pk y.2.a y.2.k, x.1.pk) ∈ D ∧ y.2.k ≠ 0
  | .rest u => ∃ e, h.plans.lookup u = some e ∧ ∃ l, y.2.N.rcm = .h .wf (coin .h (zT e.t) 1 0 :: l)
  | .slot u j => ∃ e i o, OutAt ps s h u e i (j, true, o) ∧ y.2.N = e.note e.tx i ∧ e.sg.isSome
/-- the open cells of a payment whose memo is drawn are listed -/
def Opn (ot : Tab) (D : List (Id U × Nat)) (u : Nat) : Prop := ∃ e p, h.plans.lookup u = some e ∧ ps.lookup u = some p ∧
  ∀ i j o, (p s).outs[i]? = some (j, false, o) → ∃ c ∈ ot.map (·.1), (.ce e.t (i + 1) (e.out i) (e.ek i) (e.ψ i), c) ∈ D
end
structure Inv (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) (σ : Hid (Hon U) (Id U)) : Prop where
  link : Link P C.pays σ.s σ.h (C.K σ.s) C.t σ.π
  nts : ∀ y ∈ σ.h.notes, Kind C.pays σ.s σ.h a.gv σ.D y
  dom : σ.h.notes.map (·.1) = (C.K σ.s).notes.map (·.1)
  adr : ∀ w (i : Nat) v, (adrs (C.K σ.s) w)[i]? = some (.inl v) → (.pk w (i + 1), v.1) ∈ σ.D ∧ (.ek w (Dial.kx (i + 1)), v.2) ∈ σ.D
  src : ∀ z ∈ σ.D, (∃ w k, (z.1 = .pk w (k + 1) ∨ z.1 = .ek w (Dial.kx (k + 1))) ∧ ∃ v, (adrs (C.K σ.s) w)[k]? = some (.inl v)) ∨
    ∃ l, (l, z.2) ∈ W ∧ Int C.pays σ.s σ.h (l.sym σ.s σ.π) z.1
  val : ∀ l ∈ W, ∃ x, Int C.pays σ.s σ.h (l.1.sym σ.s σ.π) x ∧ (x, l.2) ∈ σ.D
  box : ∀ o ∈ a.B, ∀ x ∈ o.A, (o.ty = .wd ∧ ∃ r ∈ a.ups, P.ix o.r = r.1.e ∧ x ∈ recs P r.2) ∨ x.words ⊆ σ.ans
  chain : ∀ v ∈ vals C.L.flatten, v ∈ σ.ans ∨ ∃ i p y κ, (y.u ∈ C.landed ∨ κ = .chg) ∧ (loc i p y κ, v) ∈ W
  ex : (∀ x ∈ a.me, Opn C.pays σ.s σ.h a.ot σ.D x.1) ∧ (∀ x ∈ a.pt, x.2.isSome → x.1 ∈ σ.ans) ∧
    ∀ u, (σ.h.plans.lookup u).bind (·.sg) = a.sg.lookup u
def Shown (H : Hist G) (W : List (Loc U × Nat)) (y : Frm) (Y : Body) : Prop := ∃ i p ℓ wd, H.At i y.u p ∧
  Y = body p.n (p false).v (p false).info Y.sg.memo ℓ y.f wd ∧ ∀ κ : Key, κ.Ok p.n → (loc i p y κ, wd κ) ∈ W
def RcOk (ow : List (Nat × Nat)) (W : List (Loc U × Nat)) : Loc U → Prop
  | .rc i p u q o true => (∀ b, ∃ m, (.pos (.opn i p u q b), m) ∈ W ∧ (u, m) ∈ ow) ∧
    (∃ m : Nat × Nat, (.A u q, m.1) ∈ W ∧ (.rc i p u q o false, m.2) ∈ W) ∧
    ∃ m, (.cel i p u q, m) ∈ W
  | _ => True
structure Extra (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) : Prop where
  hon : ∀ d u p, (C.K d).pays.lookup u = some p → (∀ o ∈ p.outs, o.2.1 → ((C.K d).adr.lookup o.2.2.1).isSome) ∧
    p.outs.length ≤ p.memo.length
  mem : ∀ u p, C.pays.lookup u = some p → ∀ d, (p d).memo = (p false).memo
  lan : ∀ u ∈ C.landed, ∀ p, C.pays.lookup u = some p → ∀ d, ∀ o ∈ (p d).outs, o.2.1 → .slot u o.1 ∈ (C.K d).notes.map (·.1)
  ot : ∀ z ∈ a.ot, ∃ i p u q o ψ, ∃ r : Nat × Nat, (.cel i p u q, z.1) ∈ W ∧ (.rc i p u q o true, ψ) ∈ W ∧
    ((.A u q, r.1) ∈ W ∧ (.rc i p u q o false, r.2) ∈ W) ∧ z.2 = [ψ, r.2, o.1.1.1, o.1.2, o.1.1.2, o.2]
  um : ∀ r ∈ a.ups, a.me.lookup r.1.u = some r.2.sg.memo
/-- what holds of the public record -/
structure PubOk (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) : Prop where
  adm : ∃ σ, Adm C.toHist σ
  pays : ∀ u (p : Pay G), C.pays.lookup u = some p → ∀ d, (p d).slots.length = p.n ∧ (C.K d).pays.lookup u = some (p d)
  bk : ∀ d u p, (C.K d).pays.lookup u = some p → ∀ x ∈ p.ins, ((C.K d).notes.lookup x).isSome
  vr : ∀ d, ∀ y ∈ (C.K d).vers, ∃ p, (C.K d).pays.lookup y.u = some p ∧ 0 ≤ p.rest (C.K d) y.f
  dom : ∀ d, ∀ y ∈ (C.K d).notes, y.1.Old C
  spent : ∀ u ∈ C.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C.K d).spent
  gn : (a.gv.map fun x => (x.2.1.pk, x.1.2, x.2.1.rcm, x.2.2)).Nodup
  ups : ∀ r ∈ a.ups, Shown C.toHist W r.1 r.2
  ok : ∀ l ∈ W, l.1.Ok C.toHist ∧ RcOk a.ow W l.1
  ex : Extra C a W

variable {P} {ps ps' : List (Nat × Pay (sig U))} {s : Bool} {h h' : Hon U} {π : List (List Nat)}
theorem RcOk.mono {W W' ow ow'} (w : W ⊆ W') {l : Loc U} (a : RcOk ow W l) (o : ow ⊆ ow' := by exact fun _ => id) :
    RcOk ow' W' l := by
  rcases l with _ | ⟨_, _, _, _, _, _ | _⟩ | _ | _ | _ | _ | _ <;>
    first | trivial | exact ⟨fun b => (a.1 b).imp fun _ m => ⟨w m.1, o m.2⟩, a.2.1.imp fun _ m => ⟨w m.1, w m.2⟩, a.2.2.imp fun _ m => w m⟩
theorem Extra.mono {C : Pub G} {a W W'} (k : Extra C a W) (w : W ⊆ W') : Extra C a W' := ⟨k.1, k.2, k.3, fun z m =>
  let ⟨i, p, u, q, o, ψ, r, a, b, c, d⟩ := k.ot z m; ⟨i, p, u, q, o, ψ, r, w a, w b, ⟨w c.1, w c.2⟩, d⟩, k.5⟩
theorem Shown.mono {H H' : Hist G} {W W' y Y} (l : H.Le H') (w : W ⊆ W') (a : Shown H W y Y) : Shown H' W' y Y :=
  let ⟨i, p, ℓ, wd, a, b, c⟩ := a; ⟨i, p, ℓ, wd, a.mono l, b, fun κ o => w (c κ o)⟩
theorem le_rfl' {H : Hist G} : H.Le H := ⟨List.prefix_rfl, fun _ => id, fun _ => id⟩
theorem Matched.sym {H : Hist G} {τ N} (a : Adm H τ) (f : Fits N H.sh π) {l l' : Loc U} (o : l.Ok H) (o' : l'.Ok H) :
    l.sym false π = l'.sym false π ↔ l.sym true (act τ π) = l'.sym true (act τ π) := by
  cases l <;> cases l' <;> simp only [Loc.sym, reduceCtorEq, Sym.lab.injEq, Sym.rc.injEq, Sym.cel.injEq]
  · exact a.label f o o'
  all_goals rw [a.label f (a := .opn ..) (b := .opn ..) o o']
theorem Loc.Ok.mono {H H' : Hist G} (l : H.Le H') : ∀ {a : Loc U}, a.Ok H → a.Ok H'
  | .pos _, h => Pos.Ok.mono l h | .rc .., h | .cel .., h => Pos.Ok.mono (a := .opn _ _ _ _ false) l h
  | .A .., h => h | .chg .., h => l.forms h | .fw .., h => h | .X .., h => h | .fil .., h => h
theorem sym_app {H : Hist G} {l : Loc U} (o : l.Ok H) (e : π.length = H.pays.length) (c) :
    l.sym s (π ++ [c]) = l.sym s π := by
  have : ∀ {i u p q}, H.At i u p → slotAt (π ++ [c]) i q = slotAt π i q := fun o => by
    have := (List.getElem?_eq_some_iff.1 o.get).1
    simp [slotAt, List.getD, List.getElem?_append_left (e ▸ this)]
  rcases l with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> simp only [Loc.sym, Pos.label] <;> first | rw [this o.2.1] | rw [this o.1]
structure Grow (ps ps' : List (Nat × Pay G)) (h h' : Hon U) : Prop where
  pays : ∀ {u p}, ps.lookup u = some p → ps'.lookup u = some p
  plans : ∀ {u e}, h.plans.lookup u = some e → h'.plans.lookup u = some e
  notes : ∀ {x y}, h.notes.lookup x = some y → h'.notes.lookup x = some y
theorem OutAt.mono (g : Grow ps ps' h h') {u e i o} (a : OutAt ps s h u e i o) : OutAt ps' s h' u e i o :=
  ⟨g.plans a.1, a.2.imp fun _ b => ⟨g.pays b.1, b.2⟩⟩
theorem Int.mono (g : Grow ps ps' h h') {a x} (i : Int ps s h a x) : Int ps' s h' a x := by
  cases i with
  | @nf x _ _ k => exact .nf (by cases x; exacts [g.notes k, k, k])
  | cm k c => exact .cm (k.mono g) c
  | X k => exact .X (g.plans k)
  | xc k c => exact .xc (g.plans k) c
  | xp k => exact .xp (g.plans k)
  | pad k => exact .pad (k.mono g)
  | rc e k l => exact .rc e (k.mono g) l
  | cel k => exact .cel (k.mono g)
  | sea e k => exact .sea (e.imp fun _ => .imp_left g.pays) (k.mono g)
  | fil e d k c => exact .fil (e.imp fun _ => .imp_left g.pays) (d.imp fun _ => .imp_left g.pays) (g.plans k) c
  | zp e d k c => exact .zp (e.imp fun _ => .imp_left g.pays) (d.imp fun _ => .imp_left g.pays) (g.plans k) c
  | A k l => exact .A (g.plans k) l
  | chg k c => exact .chg (g.plans k) c
  | fw k => exact .fw (g.plans k)
theorem Kind.mono (g : Grow ps ps' h h') {gv gv' D D' y} (v : gv ⊆ gv')
    (d : D ⊆ D') (a : Kind ps s h gv D y) : Kind ps' s h' gv' D' y := by
  obtain ⟨_ | _ | _, y⟩ := y
  · exact a.imp fun _ b => ⟨b.1.imp fun _ c => ⟨v c.1, d c.2⟩, b.2.1, d b.2.2.1, b.2.2.2⟩
  · exact a.imp fun _ b => ⟨g.plans b.1, b.2⟩
  · obtain ⟨e, i, a, b⟩ := a; exact ⟨e, i, a, b.1.mono g, b.2⟩
theorem Opn.mono (g : Grow ps ps' h h') {ot ot' D D' u} (d : D ⊆ D') (a : Opn ps s h ot D u) (o : ot ⊆ ot' := by exact fun _ => id) :
    Opn ps' s h' ot' D' u := let ⟨e, p, a, b, c⟩ := a
  ⟨e, p, g.plans a, g.pays b, fun i j x m => (c i j x m).imp fun _ f => ⟨List.map_subset _ o f.1, d f.2⟩⟩
theorem ShutAt.fn {u m i m' i'} (a : ShutAt ps s u m i) (b : ShutAt ps s u m' i') : m = m' ↔ i = i' := by
  obtain ⟨p, a, c⟩ := a; obtain ⟨_, b, d⟩ := b; cases a.symm.trans b
  rw [← List.getElem?_inj (List.getElem?_eq_some_iff.1 c).1 (List.nodup_range.filter _), c, d, Option.some.injEq]
theorem Grow.rfl : Grow ps ps h h := ⟨id, id, id⟩
theorem OutAt.fn {u e i o e' i' o'} (a : OutAt ps s h u e i o) (b : OutAt ps s h u e' i' o') :
    e = e' ∧ (o.1 = o'.1 → i = i') ∧ (i = i' → o = o') := by
  obtain ⟨a1, p, a2, a3⟩ := a; obtain ⟨b1, p', b2, b3⟩ := b
  cases a1.symm.trans b1; cases a2.symm.trans b2
  exact ⟨rfl, outs_idx a3 b3, fun e => by subst e; exact Option.some.inj (a3.symm.trans b3)⟩
theorem Int.fn {a x y} (i : Int ps s h a x) (j : Int ps s h a y) : x = y := by
  cases i with
  | nf k => cases j with
    | nf k' => cases k.symm.trans k'; rfl
    | cm => cases k
    | pad => cases k
  | cm k => cases j with
    | nf k' => cases k'
    | cm k' => obtain ⟨rfl, c, -⟩ := k.fn k'; cases c rfl; rfl
  | pad k => cases j with
    | nf k' => cases k'
    | pad k' => obtain ⟨rfl, c, -⟩ := k.fn k'; cases c rfl; rfl
  | rc _ k => cases j with | rc _ k' => obtain ⟨rfl, c, -⟩ := k.fn k'; cases c rfl; rfl
  | cel k => cases j with | cel k' => obtain ⟨rfl, c, -⟩ := k.fn k'; cases c rfl; rfl
  | sea e k => cases j with
    | sea e' k' => cases (e.fn e').1 rfl; cases (k.fn k').1; rfl
    | fil e' d | zp e' d => cases (e.fn e').1 rfl; obtain ⟨_, a, b⟩ := d; obtain ⟨-, _, c, d⟩ := k; cases a.symm.trans c; cases b.symm.trans d
  | fil e d k c => cases j with
    | sea e' k => cases (e.fn e').1 rfl; obtain ⟨_, a, b⟩ := d; obtain ⟨-, _, c, d⟩ := k; cases a.symm.trans c; cases b.symm.trans d
    | fil e' _ k' => cases (e.fn e').1 rfl; cases k.symm.trans k'; rfl
    | zp e' _ k' c' => cases (e.fn e').1 rfl; cases k.symm.trans k'; exact absurd c' c
  | zp e d k c => cases j with
    | sea e' k => cases (e.fn e').1 rfl; obtain ⟨_, a, b⟩ := d; obtain ⟨-, _, c, d⟩ := k; cases a.symm.trans c; cases b.symm.trans d
    | zp e' _ k' => cases (e.fn e').1 rfl; cases k.symm.trans k'; rfl
    | fil e' _ k' c' => cases (e.fn e').1 rfl; cases k.symm.trans k'; exact absurd c c'
  | A k => cases j with | A k' => cases k.symm.trans k'; rfl
  | chg k => cases j with | chg k' => cases k.symm.trans k'; rfl
  | X k => cases j with | X k' => cases k.symm.trans k'; rfl
  | xc k => cases j with | xc k' => cases k.symm.trans k'; rfl
  | xp k => cases j with | xp k' => cases k.symm.trans k'; rfl
  | fw k => cases j with | fw k' => cases k.symm.trans k'; rfl
variable {K : Book (sig U)} {t : Nat}
theorem Link.ex (l : Link P ps s h K t π) {u p} (m : ps.lookup u = some p) : ∃ e, h.plans.lookup u = some e :=
  look_some (l.keys ▸ List.mem_map.2 ⟨_, look_mem m, rfl⟩)
theorem Link.idx' (l : Link P ps s h K t π) {u u' e e'} (m : h.plans.lookup u = some e)
    (m' : h.plans.lookup u' = some e') (g : e.t.1 = e'.t.1) : u = u' :=
  let ⟨_, a, b⟩ := l.src _ (look_mem m); let ⟨_, c, d⟩ := l.src _ (look_mem m'); l.zi _ a _ c (by rw [← b, ← d]; exact g)
theorem Link.idx (l : Link P ps s h K t π) {u u' e e'} (m : h.plans.lookup u = some e)
    (m' : h.plans.lookup u' = some e') (g : e.t = e'.t) : u = u' :=
  l.idx' m m' (congrArg _ g)
theorem Link.lt (l : Link P ps s h K t π) {u e q} (m : h.plans.lookup u = some e) (c : q < e.c.length) : e.act q ≠ e.rows.length := by
  obtain ⟨p, a⟩ := look_some (l.keys ▸ List.mem_map.2 ⟨_, look_mem m, rfl⟩)
  obtain ⟨en, lc, -⟩ := l.ent u p e a m
  have : e.act q < _ := act_lt c
  rw [lc, ← sl_len, en.ins.length_eq, en.outs.1.length_eq] at this
  simp [TE.rows, rows, TE.I]; omega
theorem Link.out (l : Link P ps s h K t π) {u e i j b a v} (o : OutAt ps s h u e i (j, b, .inl a, v)) :
    e.out i = (.w a.1, v) := by
  obtain ⟨a1, p, a2, a3⟩ := o
  obtain ⟨y, b, c, d⟩ := (f2_get (l.ent u p e a2 a1).1.outs.1).1 a3
  rw [TE.out, List.getD, b, ← d _ rfl, ← show y.2 = v from c]; rfl
theorem Link.ek (l : Link P ps s h K t π) {u e i j b a v} (o : OutAt ps s h u e i (j, b, .inl a, v)) :
    (e.ek i).1 = .w a.2 ∧ ∀ p, ps.lookup u = some p → (e.ek i).2 = (p s).txt j := by
  obtain ⟨a1, p, a2, a3⟩ := o
  obtain ⟨y, b, c, d⟩ := (f2_get (l.ent u p e a2 a1).1.outs.2.1).1 a3
  rw [TE.ek, List.getD, b]; exact ⟨d _ rfl, fun _ g => by cases a2.symm.trans g; exact c⟩
theorem Link.cell (l : Link P ps s h K t π) {u e i o} (a : OutAt ps s h u e i o) : e.cell i = .ce e.t (i + 1) (e.out i) (e.ek i) (e.ψ i) :=
  let ⟨a1, p, a2, a3⟩ := a; if_pos ((l.ent u p e a2 a1).1.outs.1.length_eq ▸ (List.getElem?_eq_some_iff.1 a3).1)
theorem Link.fil (l : Link P ps s h K t π) {u p e m i} (a : ps.lookup u = some p) (b : h.plans.lookup u = some e)
    (c : (shut (p s))[m]? = some i) : Int ps s h (.fil u m) (e.cell i) := by
  have d := (List.mem_filter.1 (List.mem_of_getElem? c)).2
  cases g : (p s).outs[i]? with
  | none =>
    rw [TE.cell, if_neg (by rw [← (l.ent u p e a b).1.outs.1.length_eq]; simpa using g)]; split; exacts [.zp ⟨p, a, c⟩ ⟨p, a, g⟩ b ‹_›, .fil ⟨p, a, c⟩ ⟨p, a, g⟩ b ‹_›]
  | some o => obtain ⟨_, _, _⟩ := o; rw [g] at d; cases d; rw [l.cell ⟨b, p, a, g⟩]; exact .sea ⟨p, a, c⟩ ⟨b, p, a, g⟩
/-- the action at place q: an input, or an output, in the slot that the order names -/
theorem Link.place {H : Hist G} (l : Link P H.pays s h K t π) {i u p e q} (a : H.At i u p)
    (b : h.plans.lookup u = some e) (lt : q < (p s).slots.length) : slotAt π i q = (sl (p s)).getD (e.act q) 0 ∧
    ((∃ x z, e.ins[e.act q]? = some x ∧ (p s).slots[slotAt π i q]? = some (.inp z) ∧ h.notes.lookup z = some x) ∨
      e.ins[e.act q]? = none ∧ ∃ o, (p s).outs[e.act q - e.ins.length]? = some (slotAt π i q, o)) := by
  obtain ⟨en, lc, o⟩ := l.ent _ p e a.1 b
  have sl' : slotAt π i q = (sl (p s)).getD (e.act q) 0 := by
    rw [slotAt, a.2, ← o, TE.act, getD_lt (l := perm e.c) (by rwa [perm_len, lc]), getD_lt (by simpa [perm_len, lc])]; simp
  refine ⟨sl', ?_⟩
  cases d : e.ins[e.act q]? with
  | some x =>
    obtain ⟨z, d1, d2⟩ := (f2_get en.ins).2 d
    exact .inl ⟨x, z, rfl, sl' ▸ sl_in d1, d2⟩
  | none =>
    have := List.getElem?_eq_none_iff.1 d
    have l2 : e.act q < _ := act_lt (lc ▸ lt)
    obtain ⟨o, d1⟩ : ∃ o, (p s).outs[e.act q - e.ins.length]? = some o :=
      ⟨_, List.getElem?_eq_getElem (by rw [lc, ← sl_len, en.ins.length_eq] at l2; omega)⟩
    have := sl_out d1
    rw [en.ins.length_eq, Nat.add_sub_cancel' ‹_›, ← sl'] at this
    exact .inr ⟨rfl, _, by rw [this]; exact d1⟩
theorem Link.rid {H : Hist G} (l : Link P H.pays s h K t π) {i p y e} (a : H.At i y.u p)
    (b : h.plans.lookup y.u = some e) {κ : Key} (ok : κ.Ok (p s).slots.length) (sg : e.sg.isSome) :
    Int H.pays s h ((loc i p y κ).sym s π) (rid e y.e y.f κ) := by
  cases κ with
  | A j => exact .A b ((l.ent _ p e a.1 b).2.1 ▸ ok)
  | fw => exact .fw b
  | chg => exact .chg b sg
  | X c => rcases c with _ | _ | _; exacts [.X b, .xc b sg, .xp b]
  | tg q c =>
    simp only [loc, Loc.sym, Pos.label, PrimeChecked.rid]
    rcases (l.place a b ok).2 with ⟨x, z, g, d1, d2⟩ | ⟨g, o, d1⟩ <;> rw [g]
    · rw [Side.name, d1]; exact .nf (x := .note z) d2
    · rw [show _ = _ from (out_name (List.mem_of_getElem? d1)).1]
      cases c; exacts [.cm ⟨b, p, a.1, d1⟩ sg, .pad ⟨b, p, a.1, d1⟩]
theorem Link.opn {H : Hist G} (l : Link P H.pays s h K t π) {i u p e q o} (a : H.At i u p)
    (b : h.plans.lookup u = some e) (lt : q < (p s).slots.length) (op : (p s).opn (slotAt π i q) = some o) :
    (e.sg.isSome → ∀ c, Int H.pays s h ((Loc.pos (.opn i p u q c)).sym s π) (PrimeChecked.rid e 0 0 (.tg q c))) ∧
    (∀ c, Int H.pays s h ((Loc.rc i p u q (o, (p s).txt (slotAt π i q)) c).sym s π) (.co e.t (rl c) (e.act q - e.ins.length + 1))) ∧
    Int H.pays s h ((Loc.cel i p u q).sym s π) (e.cell (e.act q - e.ins.length)) := by
  simp only [Loc.sym, Pos.label, op, Option.isSome_some, if_true, PrimeChecked.rid]
  rcases (l.place a b lt).2 with ⟨x, z, g, d1, d2⟩ | ⟨g, ⟨c, o'⟩, d1⟩
  · rw [Side.opn, d1] at op; cases op
  obtain ⟨-, o1, o2⟩ := out_name (u := u) (List.mem_of_getElem? d1)
  refine ⟨fun sg c => by rw [g]; cases c; exacts [.cm ⟨b, p, a.1, d1⟩ sg, .pad ⟨b, p, a.1, d1⟩], ?_⟩
  cases c
  · obtain ⟨v, e1, e2⟩ := o2 rfl
    cases op.symm.trans e2; obtain ⟨_, _⟩ := o'; cases e1
    obtain ⟨en, lc, -⟩ := l.ent _ p e a.1 b
    have := List.getElem?_eq_none_iff.1 g
    have l2 : e.act q < _ := act_lt (lc ▸ lt)
    rw [lc, ← sl_len, en.ins.length_eq, en.outs.1.length_eq] at l2
    exact ⟨fun _ => .rc ((l.ek ⟨b, p, a.1, d1⟩).2 p a.1).symm ⟨b, p, a.1, d1⟩ ⟨lc ▸ lt, by omega, by simp [TE.ψ, Nat.add_sub_cancel' this, l2]⟩,
      l.cell ⟨b, p, a.1, d1⟩ ▸ .cel ⟨b, p, a.1, d1⟩⟩
  · cases op.symm.trans (o1 rfl)
/-- the locations of the values of a form -/
def locs (H : Hist G) (y : Frm) : List (Loc U) := (H.pays.lookup y.u).toList.flatMap fun p =>
  (.X y.u none :: (List.range (Pay.n p)).map (.A y.u)) ++ .chg y :: .X y.u false :: .X y.u true :: (List.range (Pay.n p)).flatMap fun q =>
    [false, true].map fun b => .pos (.ver ((H.pays.map (·.1)).idxOf y.u) p y q b)
theorem locs_perm {H : Hist G} (l : ∀ i u p, H.At i u p → (π.getD i []).length = p.n) (y) :
    ((locs H y).map (·.sym s π)).Perm (syms s H y) := by
  unfold locs syms
  cases e : H.pays.lookup y.u; rfl
  simp only [Option.toList_some, List.flatMap_singleton, List.map_cons, List.map_flatMap, List.map_append, List.map_map]
  have := perm_perm (π.getD ((H.pays.map (·.1)).idxOf y.u) [])
  rw [← map_getD (perm _), perm_len, l _ _ _ ⟨e, rfl⟩] at this
  refine .append_left _ (.cons _ (.cons _ (.cons _ (.trans (.of_eq ?_) (this.flatMap_right _)))))
  rw [List.flatMap_map]; rfl
theorem Link.len {H : Hist G} (l : Link P H.pays s h K t π) (w : ∀ u p, H.pays.lookup u = some p → (p s).slots.length = Pay.n p)
    (i u p) (a : H.At i u p) : (π.getD i []).length = p.n := by
  obtain ⟨e, b⟩ := l.ex a.1
  obtain ⟨-, c, d⟩ := l.ent _ _ _ a.1 b
  rw [← perm_len, a.2, ← d, List.length_map, perm_len, c, w _ _ a.1]
theorem Shown.locs {H : Hist G} {W y Y} (a : Shown H W y Y) :
    ∃ l, (Y.sg.names ++ vals [Y]).Perm l ∧ List.Forall₂ (fun v l => (l, v) ∈ W) l (locs H y) := by
  obtain ⟨i, p, ℓ, wd, a, e, c⟩ := a
  rw [e]
  refine ⟨_, body_perm .., ?_⟩
  simp only [PrimeChecked.locs, a.1, ← a.2, Option.toList_some, List.flatMap_singleton, List.flatMap_map]
  refine List.rel_append (.cons (by exact c (.X none) trivial) <| List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q m =>
    ?_))) ?_
  · exact c (.A q) (List.mem_range.1 m)
  exact .cons (c .chg trivial) <| .cons (c (.X false) trivial) <| .cons (c (.X true) trivial) (f2_flat _ fun q m => .cons (c (.tg q _) (List.mem_range.1 m))
    (.cons (c (.tg q _) (List.mem_range.1 m)) .nil))
/-- whether Build meets a repeat is the same on both sides -/
theorem builds_iff {H : Hist G} {τ L a k xs vs} (ad : Adm H τ) (o : ∀ y ∈ vs ++ a.ups.map (·.1), ∀ l ∈ locs H y, l.Ok H) (s) :
    Builds P s H L a k xs vs ↔ Builds P false H L a k xs vs := by
  cases s; rfl
  obtain ⟨π, N, f⟩ : ∃ π N, Fits N H.sh π := ⟨H.sh.map fun x => List.range x.1, (H.sh.map (·.1)).sum, by
    simp [Function.comp_def], List.forall_mem_map.2 fun x m => ⟨List.nodup_range, fun i l =>
      (List.mem_range.1 l).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m))⟩⟩
  have l0 : ∀ i u p, H.At i u p → (π.getD i []).length = p.n ∧ ((act τ π).getD i []).length = p.n := fun i u p b => by
    obtain ⟨c, e, l⟩ := f.get (show H.sh[i]? = some (p.n, fun _ => 0) by simp [Hist.sh, b.get])
    simp [List.getD, act, e, relabel, l]
  have p0 := locs_perm (s := false) fun i u p b => (l0 i u p b).1
  have p1 := locs_perm (s := true) fun i u p b => (l0 i u p b).2
  have ov : ∀ l ∈ vs.flatMap (locs H), l.Ok H := fun l m =>
    let ⟨y, b, c⟩ := List.mem_flatMap.1 m; o y (List.mem_append_left _ b) l c
  have q0 := List.Perm.flatMap_left vs fun y _ => p0 y
  have q1 := List.Perm.flatMap_left vs fun y _ => p1 y
  rw [← List.map_flatMap] at q0 q1
  refine and_congr_right' (and_congr ?_ (forall₂_congr fun r m => imp_congr_right fun _ => ?_))
  · rw [← q0.nodup_iff, ← q1.nodup_iff]; simp only [List.Nodup, List.pairwise_map]
    exact List.Pairwise.iff_of_mem fun b c => (Matched.sym ad f (ov _ b) (ov _ c)).symm.not
  · simp only [← (p0 _).mem_iff, ← (p1 _).mem_iff, ← q0.mem_iff, ← q1.mem_iff, List.forall_mem_map]
    simp only [List.mem_map]
    exact forall₂_congr fun l b => not_congr (exists_congr fun l' => and_congr_right fun c =>
      (Matched.sym ad f (ov _ c) (o _ (List.mem_append_right _ (List.mem_map_of_mem m)) l b)).symm)
end PrivacyGame.PrimeChecked
