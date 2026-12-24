import InBand.LoggedOrderMatching
/-! The invariant of the ideal side -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U : Nat} (P : Par) (E : Nat)
local notation "G" => sig U
inductive Loc (U : Nat) | key (i : Nat) (p : Pay (sig U)) (y : Ver) (κ : Key)
  | rcm (u q : Nat) (o : (Ad × Nat) × Nat) (c m : Nat) (bs : List Nat)
inductive Sym (U : Nat) | lab (x : Thing (sig U) × Nat) | B (u g : Nat) | out (u q : Nat) | rk (u g : Nat) | chg (u f : Nat)
  | fr (u r f i : Nat) | rc (u q : Nat) | pt (u q : Nat) deriving DecidableEq
def Loc.sym (s : Bool) (π : List (List Nat)) : Loc U → Sym U
  | .key _ _ y (.B g) => .B y.u g | .key _ _ y (.out q) => .out y.u q | .key _ _ y (.rk g) => .rk y.u g
  | .key _ _ y .chg => .chg y.u y.f | .key _ _ y (.fr j) => .fr y.u y.r y.f j | .key _ _ y (.pt q) => .pt y.u q
  | .key i p y (.nf q x) => .lab (Pos.label s π ⟨i, p, y.form E, q, x⟩) | .rcm u q .. => .rc u q
def Loc.Ok (H : Hist G) : Loc U → Prop | .key i p y (.nf q x) => Pos.Ok P H ⟨i, p, tri y, q, x⟩ | _ => True
inductive Int (h : Hon U) : Sym U → Id U → Prop
  | nf {x y f} : h.notes.lookup x = some y → Int h (.lab (.note x, f)) (.nf y.a y.x f)
  | dm {u e q f} : h.plans.lookup u = some e → Int h (.lab (.out u q, f)) (.dm e.t q f)
  | B {u e g} : h.plans.lookup u = some e → Int h (.B u g) (rid e 0 0 (.B g))
  | out {u e q} : h.plans.lookup u = some e → Int h (.out u q) (rid e 0 0 (.out q))
  | rk {u e g} : h.plans.lookup u = some e → Int h (.rk u g) (.co e.t 4 g)
  | chg {u e f} : h.plans.lookup u = some e → f ≤ e.e.w → Int h (.chg u f) (rid e 0 f .chg)
  | fr {u e r f i} : h.plans.lookup u = some e → Int h (.fr u r f i) (.fr e.t r f i)
  | rc {u e q} : h.plans.lookup u = some e → Int h (.rc u q) (.co e.t 3 (q + 1))
  | pt {u e q} : h.plans.lookup u = some e → Int h (.pt u q) (rid e 0 0 (.pt q))
def Loc.Val (ps : List (Nat × Pay G)) (s : Bool) (h : Hon U) (D : List (Id U × Nat)) : Loc U → Prop
  | .rcm u q o c m bs => ∃ e p, h.plans.lookup u = some e ∧ ps.lookup u = some p ∧
      (opnItem (p s) ((perm e.e.co).getD q 0)).isSome ∧ e.e.outAt q = ⟨.w o.1.1.1, .w o.1.1.2, o.1.2, o.2⟩ ∧
      ((rid e 0 0 (.out q), m) ∈ D ∧ (rid e 0 0 (.pt q), c) ∈ D) ∧
      List.Forall₂ (fun g b => (rid e 0 0 (.B g), b) ∈ D) (List.range ((e.e.N + 1) / 2)) bs
  | _ => True
structure Ent0 (h : Hon U) (K : Book G) (p : Side G) (e : Pl U) : Prop where
  ins : List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = e.a ∧ z.x = y) p.ins e.e.ins
  outs : List.Forall₂ (fun o y => (∀ a, o.2.2.1 = .inl a → y = ⟨.w a.1, .w a.2, o.2.2.2, p.txt o.1⟩) ∧
    ∀ x, o.2.2.1 = .inr x → ∃ w k, K.adr.lookup (.inr x) = some w ∧ y.pk = tm (.pk w k)) p.outs e.e.outs
  w : e.e.w = (p.rest K 0).toNat
  N : e.e.N = sizeOf P p
structure Link (H : Hist G) (K : Book G) (t : Nat) (π : List (List Nat)) (h : Hon U) : Prop where
  keys : h.plans.map (·.1) = H.pays.map (·.1)
  len : π.length = 2 * H.pays.length
  ent : ∀ i u p, H.At i u p → ((π.getD (2 * i) []).length = sz P p ∧ (π.getD (2 * i + 1) []).length = sz P p - 1) ∧
    ∃ e, h.pend.lookup u = some e ∧
    h.plans.lookup u = some (e.ord (π.getD (2 * i) []) (π.getD (2 * i + 1) []))
  pend : ∀ u p, K.pays.lookup u = some p → (Planned P K p → (h.pend.lookup u).isSome) ∧
    ∀ e, h.pend.lookup u = some e → Ent0 P h K p e
  pk : ∀ u, K.pays.lookup u = none → h.pend.lookup u = none
  z : ∀ x ∈ h.pend, x.2.t < t ∧ ∀ y ∈ h.pend, x.2.t = y.2.t → x.1 = y.1
def Shape (ps : List (Nat × Pay G)) (s : Bool) (h : Hon U) (gv : List (Nat × Ad × Nat)) (D : List (Id U × Nat))
    (ans : List Nat) (y : Hd × NT U) : Prop := match y.1 with
  | .given g => ∃ v c, (g, v, c) ∈ gv ∧ y.2.x.c = .w c ∧ c ∈ ans ∧ (.pk y.2.a y.2.x.k, v.1) ∈ D
  | .rest u => ∃ e f, h.plans.lookup u = some e ∧ y.2.x.c = tm (rid e 0 f .chg)
  | .slot u j => ∃ e p q o, h.plans.lookup u = some e ∧ ps.lookup u = some p ∧
      (p s).outs[(perm e.e.co).getD q 0]? = some (j, true, o) ∧ y.2.x.c = tm (rid e 0 0 (.out q))
def Coin (h : Hon U) (K : Book G) (x : Id U) : Prop :=
  (∃ u e r i, h.plans.lookup u = some e ∧ r ≤ 1 ∧ x = .co e.t r i) ∨
    ∃ w k, (x = .pk w k ∨ x = .sel w k ∨ ∃ i, x = .ek w i) ∧ k ≤ (adrs K w).length
/-- A's parts are answers; the keys drawn are those shown; the sealed outputs of landed payments are held -/
structure More (ps : List (Nat × Pay G)) (ld : List Nat) (sw : List (Fin U)) (s : Bool) (h : Hon U) (D : List (Id U × Nat))
    (ans : List Nat) (tab : List (Nat × Option (List Nat))) (ks : List (Nat × Nat)) : Prop where
  tab : ∀ x ∈ tab, x.2.isSome → x.1 ∈ ans
  eks : ∀ w i e, (.ek w i, e) ∈ D ↔ (w, i, e) ∈ sw.zip ks
  lnd : ∀ u ∈ ld, ∃ e p, h.plans.lookup u = some e ∧ ps.lookup u = some p ∧ ∀ q < e.e.co.length, ∀ j o,
    (p s).outs[(perm e.e.co).getD q 0]? = some (j, true, o) → ∃ y ∈ h.notes, y.2.x.c = tm (rid e 0 0 (.out q)) ∧
    y.2.N.pk = (e.e.outAt q).pk ∧ ∃ k, y.2.N.pk = tm (.pk y.2.a k) ∨ ∃ v, y.2.N.pk = .w v ∧ (.pk y.2.a k, v) ∈ D
def Bun.words (Y : Bun) : List Nat := Y.bs ++ (Y.chg :: Y.cms) ++ Y.nfs.flatten
structure Inv (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) (σ : Hid (Hon U) (Id U)) : Prop where
  link : Link P C.toHist (C.K σ.s) C.t σ.π σ.h
  nts : ∀ y ∈ σ.h.notes, Shape C.pays σ.s σ.h a.gv σ.D σ.ans y
  dom : σ.h.notes.map (fun y => (y.1, y.2.a)) = (C.K σ.s).notes.map fun y => (y.1, y.2.owner)
  adr : ∀ w (i : Nat) v, (adrs (C.K σ.s) w)[i]? = some (.inl v) → (.pk w (i + 1), v.1) ∈ σ.D
  src : ∀ z ∈ σ.D, Coin σ.h (C.K σ.s) z.1 ∨ ∃ l, (l, z.2) ∈ W ∧ Int σ.h (l.sym E σ.s σ.π) z.1
  val : ∀ l ∈ W, l.1.Val C.pays σ.s σ.h σ.D ∧ ∃ x, Int σ.h (l.1.sym E σ.s σ.π) x ∧ (x, l.2) ∈ σ.D
  box : ∀ x ∈ a.B, (∃ r ∈ a.ups, r.2 = x.1) ∨ x.1.group x.2 ⊆ σ.ans
  chain : ∀ Y ∈ C.L.flatten, ∀ v ∈ Y.words, v ∈ σ.ans ∨ ∃ y, (y, Y) ∈ a.ups ∧ y.u ∈ C.landed
  more : More C.pays C.landed (seenW (C.K σ.s)) σ.s σ.h σ.D σ.ans a.tab a.ks
abbrev hist (C : Pub G) (a : Aux) : Hist G := { C.toHist with forms := a.tr }
structure PubOk (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) : Prop where
  adm : ∃ σ, Adm P (hist C a) σ
  pays : ∀ x ∈ C.pays, ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ sizeOf P (x.2 d) = sz P x.2
  bk : ∀ d, ∀ x ∈ (C.K d).pays, (x.2.ins.Nodup ∧ x.2.ins.length ≤ sizeOf P x.2 ∧ x.2.outs.length < sizeOf P x.2) ∧
    (∀ y ∈ x.2.ins, ((C.K d).notes.lookup y).isSome) ∧ ∀ o ∈ x.2.outs, o.2.1 → ((C.K d).adr.lookup o.2.2.1).isSome
  vers : ∀ d, ∀ y ∈ (C.K d).vers, ∃ p, (C.K d).pays.lookup y.u = some p ∧ 0 ≤ p.rest (C.K d) y.f
  spent : ∀ u ∈ C.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C.K d).spent
  gn : (a.gv.map (·.2)).Nodup ∧ ∀ d, (∀ y ∈ a.gv, ((C.K d).adr.lookup (.inl y.2.1)).isSome) ∧
    (seenW (C.K d)).length = a.ks.length
  ups : ∀ r ∈ a.ups, ∃ i p wd, C.toHist.At i r.1.u p ∧ r.2 = bunOf P (p false) r.1 wd ∧
    ∀ κ ∈ keysOf P (sz P p) r.1.r, (.key i p r.1 κ, wd κ) ∈ W
  ok : ∀ l ∈ W, l.1.Ok P (hist C a)
  tr : ∀ y ∈ a.tr, (⟨y.u, y.e / E, y.f⟩ : Frm) ∈ C.forms ∧ ∀ d, y ∈ (C.K d).vers.map tri

variable {P E} {N : Nat} {ω : K Tag Nat → Nat} {n : T → T} {C : Pub (sig U)} {a : Aux} {W : List (Loc U × Nat)}
  {σ : Hid (Hon U) (Id U)} {h h' : Hon U} {H : Hist (sig U)} {π : List (List Nat)} {s : Bool}
theorem Adm.sym {τ} (b : Adm P H τ) (f : Fits N (sh P H.pays) π) {l l' : Loc U} (o : l.Ok P H) (o' : l'.Ok P H) :
    l.sym E false π = l'.sym E false π ↔ l.sym E true (act τ π) = l'.sym E true (act τ π) := by
  rcases l with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ | _ <;> rcases l' with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ | _ <;>
    simp only [Loc.sym, reduceCtorEq, Sym.lab.injEq]
  exact b.label f (a := ⟨_, _, tri _, _, _⟩) (b := ⟨_, _, tri _, _, _⟩) o o'
theorem Loc.Ok.mono {H'} (g : H.Le H') {l : Loc U} (o : l.Ok P H) : l.Ok P H' := by
  rcases l with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ | _ <;> first | trivial | exact ⟨g.forms o.1, o.2.1.mono g, o.2.2⟩
theorem sym_app {l : Loc U} (o : l.Ok P H) (e : π.length = 2 * H.pays.length) (c) : l.sym E s (π ++ c) = l.sym E s π := by
  rcases l with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ | _ <;> try rfl
  have := lt_of o.2.1.get
  simp only [Loc.sym, Pos.label, slotAt, List.getD] at this ⊢
  rw [List.getElem?_append_left (by omega)]
structure Grow (h h' : Hon U) : Prop where
  plans : ∀ {u e}, h.plans.lookup u = some e → h'.plans.lookup u = some e
  notes : ∀ {x y}, h.notes.lookup x = some y → h'.notes.lookup x = some y
theorem Int.mono (g : Grow h h') {b x} (i : Int h b x) : Int h' b x := by
  cases i <;> constructor <;> first | assumption | exact g.plans ‹_› | exact g.notes ‹_›
theorem Int.fn {b x y} (i : Int h b x) (j : Int h b y) : x = y := by
  cases i <;> cases j <;> simp_all
theorem Loc.Val.mono {ps ps' D D'} (g : Grow h h') (p : ∀ {u p}, List.lookup u ps = some p → List.lookup u ps' = some p)
    (d : D ⊆ D') {l : Loc U} (v : l.Val ps s h D) : l.Val ps' s h' D' := by
  cases l; trivial
  obtain ⟨e, q, a, b, c, f, i, j⟩ := v; exact ⟨e, q, g.plans a, p b, c, f, ⟨d i.1, d i.2⟩, j.imp fun _ _ m => d m⟩
theorem More.mono {ps ps' ld sw D D' l l' tab ks} (m : More ps ld sw s h D l tab ks) (g : Grow h h') (o : h.notes ⊆ h'.notes)
    (p : ∀ {u p}, List.lookup u ps = some p → List.lookup u ps' = some p) (d : D ⊆ D')
    (d' : ∀ w i e, (.ek w i, e) ∈ D' → (.ek w i, e) ∈ D) (c : l ⊆ l') : More ps' ld sw s h' D' l' tab ks :=
  ⟨fun x a b => c (m.tab x a b), fun w i e => (Iff.intro (d' w i e) (@d _)).trans (m.eks w i e), fun u a =>
    let ⟨e, q, a, b, c⟩ := m.lnd u a; ⟨e, q, g.plans a, p b, fun q l j x y => let ⟨y, a, b, c, k, f⟩ := c q l j x y
      ⟨y, o a, b, c, k, f.imp_right (.imp fun _ f => ⟨f.1, d f.2⟩)⟩⟩⟩
theorem Ent0.mono {K K' p e} (g : Ent0 P h K p e) (o : ∀ {x y}, h.notes.lookup x = some y → h'.notes.lookup x = some y)
    (r : p.rest K' 0 = p.rest K 0) (b : ∀ {x y}, K.adr.lookup x = some y → K'.adr.lookup x = some y) : Ent0 P h' K' p e :=
  ⟨g.1.imp fun _ _ ⟨z, d, f⟩ => ⟨z, o d, f⟩, g.2.imp fun _ _ c => ⟨c.1, fun x d => let ⟨w, k, d, f⟩ := c.2 x d; ⟨w, k, b d, f⟩⟩,
    r ▸ g.3, g.4⟩
theorem Shape.mono {ps ps' D D' gv gv' l l' y} (g : Grow h h') (p : ∀ {u p}, List.lookup u ps = some p → List.lookup u ps' = some p)
    (v : gv ⊆ gv') (d : D ⊆ D') (c : l ⊆ l') (b : Shape ps s h gv D l y) : Shape ps' s h' gv' D' l' y := by
  obtain ⟨_ | _ | _, y⟩ := y
  · obtain ⟨_, _, b⟩ := b; exact ⟨_, _, v b.1, b.2.1, c b.2.2.1, d b.2.2.2⟩
  · obtain ⟨_, _, b⟩ := b; exact ⟨_, _, g.plans b.1, b.2⟩
  · obtain ⟨_, _, _, _, b⟩ := b; exact ⟨_, _, _, _, g.plans b.1, p b.2.1, b.2.2⟩
theorem Int.coin {K b x y} (i : Int h b x) (c : Coin h' K y) : ¬ Eqv n x y := by
  rcases c with ⟨_, _, r, _, -, l, rfl⟩ | ⟨_, _, rfl | rfl | ⟨_, rfl⟩, -⟩ <;> cases i <;> simp [rid, Eqv] <;> omega
variable {K : Book (sig U)} {t : Nat}
theorem Link.of (l : Link P H K t π h) {u e} (b : h.plans.lookup u = some e) : ∃ e', (u, e') ∈ h.pend ∧ e.t = e'.t := by
  obtain ⟨p, g⟩ := look_some (l.keys ▸ List.mem_map_of_mem (look_mem b) : u ∈ H.pays.map (·.1))
  obtain ⟨-, e', c, d⟩ := l.ent _ u p ⟨g, rfl⟩
  cases b.symm.trans d; exact ⟨e', look_mem c, rfl⟩
theorem Link.idx (l : Link P H K t π h) {u u' e e'} (b : h.plans.lookup u = some e) (b' : h.plans.lookup u' = some e')
    (c : e.t = e'.t) : u = u' ∧ e = e' := by
  obtain ⟨x, m, d⟩ := l.of b; obtain ⟨x', m', d'⟩ := l.of b'
  obtain rfl := (l.z _ m).2 _ m' (d ▸ d' ▸ c); exact ⟨rfl, Option.some.inj (b.symm.trans b')⟩
theorem Inv.wf (I : Inv P E C a W σ) (t r i v) (m : (.co t r i, v) ∈ σ.D) : r ≠ 2 ∧ r ≠ 5 := by
  rcases I.src _ m with (⟨_, _, r, _, -, l, e⟩ | ⟨_, _, e, -⟩) | ⟨l, -, g⟩
  · cases e; omega
  · simp at e
  · generalize l.sym E _ _ = b at g; generalize hx : (Id.co t r i, v).1 = x at g
    cases g <;> cases hx <;> simp
theorem Inv.ctx (I : Inv P E C a W σ) (F : σ.Fix ω tm n) : Ctx ω σ.D σ.ans n := ⟨F, I.wf⟩
theorem Inv.rcD (I : Inv P E C a W σ) {u e q c} (b : σ.h.plans.lookup u = some e) (m : (.co e.t 3 q, c) ∈ σ.D) :
    ∃ q' x v k bs, q = q' + 1 ∧ (.rcm u q' x v k bs, c) ∈ W := by
  rcases I.src _ m with (⟨_, _, r, _, -, l, e⟩ | ⟨_, _, e, -⟩) | ⟨l, w, g⟩
  · simp only [Id.co.injEq] at e; omega
  · simp at e
  · generalize hb : l.sym E _ _ = z at g; generalize hx : (Id.co e.t 3 q, c).1 = x at g
    cases g <;> simp only [rid, reduceCtorEq, Id.co.injEq] at hx
    · omega
    obtain ⟨rfl, -⟩ := I.link.idx b ‹_› hx.1
    rcases l with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ | _ <;> cases hb
    exact ⟨_, _, _, _, _, hx.2.2, w⟩
/-- the cm of a made note is closed -/
theorem Inv.made (I : Inv P E C a W σ) (F : σ.Fix ω tm n) {gv y} (b : Shape C.pays σ.s σ.h gv σ.D σ.ans y) :
    (∃ g, y.1 = .given g) ∨ ∃ u e q k ψ v, σ.h.plans.lookup u = some e ∧ y.2.x.c = tm (U := U) (.cm e.t q k ψ v) ∧
      Cl (U := U) n (.cm e.t q k ψ v) ∧ (y.1 = .rest u ∧ q = 0 ∨ ∃ p q' o, q = q' + 1 ∧ C.pays.lookup u = some p ∧
        (p σ.s).outs[(perm e.e.co).getD q' 0]? = some o ∧ y.1 = .slot u o.1) := by
  obtain ⟨g | u | ⟨u, j⟩, y⟩ := y
  · exact .inl ⟨g, rfl⟩
  · obtain ⟨e, f, b, c⟩ := b
    exact .inr ⟨u, e, _, _, _, _, b, c, (I.ctx F).co fun v m => by simpa using I.rcD b m, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨e, p, q, o, b, c, d, f⟩ := b
    refine .inr ⟨u, e, _, _, _, _, b, f, (I.ctx F).co fun v m => ?_, .inr ⟨p, q, _, rfl, c, d, rfl⟩⟩
    obtain ⟨_, _, _, _, _, g, w⟩ := I.rcD b m; cases g
    obtain ⟨e', p', b', c', g, -⟩ := (I.val _ w).1
    cases b.symm.trans b'; cases c.symm.trans c'
    rw [opnItem, d, Option.bind_some, opnT, (out_name (u := 0) (List.mem_of_getElem? d)).2.1 rfl] at g; cases g
theorem adr_idx {K : Book G} {b w} (e : K.adr.lookup b = some w) : (adrs K w)[(adrs K w).idxOf b]? = some b :=
  List.getElem?_idxOf (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨look_mem e, by simp⟩, rfl⟩)
theorem Inv.key_inj (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {y y'} (m : y ∈ σ.h.notes)
    (m' : y' ∈ σ.h.notes) (b : y.2.a = y'.2.a) (c : y.2.x.k = y'.2.x.k) (d : n y.2.x.c = n y'.2.x.c) : y.1 = y'.1 := by
  have s := I.nts y m; have s' := I.nts y' m'; have X := I.ctx F
  rcases I.made F s with ⟨g, e⟩ | ⟨u, e, q, _, _, _, e1, e2, e3, e4⟩ <;>
  rcases I.made F s' with ⟨g', e'⟩ | ⟨u', e', q', _, _, _, f1, f2, f3, f4⟩
  · simp only [Shape, e, e'] at s s' ⊢
    obtain ⟨v, x, s1, s2, -, s3⟩ := s; obtain ⟨v', x', t1, t2, -, t3⟩ := s'
    obtain ⟨w, r⟩ := Option.isSome_iff_exists.1 ((k.gn.2 σ.s).1 _ s1)
    obtain ⟨w', r'⟩ := Option.isSome_iff_exists.1 ((k.gn.2 σ.s).1 _ t1)
    obtain ⟨rfl, z⟩ := Id.pk.inj (X.uniq (I.adr _ _ _ (adr_idx r)) (X.val s3 (b ▸ c ▸ t3) ▸ I.adr _ _ _ (adr_idx r')))
    cases (adr_idx r).symm.trans (Nat.succ.inj z ▸ adr_idx r'); rw [s2, t2, X.w, X.w] at d; cases d
    cases List.inj_on_of_nodup_map k.gn.1 s1 t1 rfl; rfl
  · simp only [Shape, e] at s; obtain ⟨v, x, -, s2, s3, -⟩ := s
    exact absurd s3 (X.entry f3 (by rw [← f2, ← d, s2, X.w])).1
  · simp only [Shape, e'] at s'; obtain ⟨v, x, -, s2, s3, -⟩ := s'
    exact absurd s3 (X.entry e3 (by rw [← e2, d, s2, X.w])).1
  · obtain ⟨g1, rfl, -⟩ := X.eqv e3 f3 (e2 ▸ f2 ▸ d)
    obtain ⟨rfl, rfl⟩ := I.link.idx e1 f1 g1
    rcases e4 with ⟨a1, a2⟩ | ⟨_, _, _, a1, a2, a3, a4⟩ <;> rcases f4 with ⟨b1, b2⟩ | ⟨_, _, _, b1, b2, b3, b4⟩ <;> simp_all
theorem Inv.inj (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {b x b' x'}
    (i : Int σ.h b x) (j : Int σ.h b' x') (q : Eqv n x x') : b = b' := by
  cases i <;> cases j <;> simp only [rid, Eqv] at q <;> try omega
  · rename_i c _ _ _ d; cases I.key_inj k F (look_mem c) (look_mem d) q.1 q.2.1 q.2.2.1; rw [q.2.2.2]
  all_goals (obtain ⟨rfl, rfl⟩ := I.link.idx (by assumption) (by assumption) q.1; simp; omega)
theorem Inv.cl (I : Inv P E C a W σ) (F : σ.Fix ω tm n) {b x} (i : Int σ.h b x) : Cl n x ∨ ∃ u e q y v m bs c,
    σ.h.plans.lookup u = some e ∧ (x = rid e 0 0 (.out q) ∨ x = rid e 0 0 (.pt q)) ∧ (.rcm u q y v m bs, c) ∈ W := by
  cases i <;> try exact .inl trivial
  · rename_i u e q b
    refine or_iff_not_imp_right.2 fun c => (I.ctx F).co fun v m => c ?_
    obtain ⟨_, _, _, _, _, g, w⟩ := I.rcD b m; cases g; exact ⟨_, _, _, _, _, _, _, _, b, .inl rfl, w⟩
  · exact .inl ((I.ctx F).co fun v m => by simpa using I.rcD ‹_› m)
  · rename_i u e q b
    refine or_iff_not_imp_right.2 fun c => (I.ctx F).co fun v m => c ?_
    obtain ⟨_, _, _, _, _, g, w⟩ := I.rcD b m; cases g; exact ⟨_, _, _, _, _, _, _, _, b, .inr rfl, w⟩
theorem Inv.hear (I : Inv P E C a W σ) (v) : Inv P E C a W (σ.hear v) :=
  ⟨I.link, fun y m => (I.nts y m).mono ⟨id, id⟩ id (fun _ => id) (fun _ => id) fun _ => .tail _, I.dom, I.adr, I.src, I.val,
    fun x m => (I.box x m).imp_right fun g _ b => .tail _ (g b), fun Y b v c => (I.chain Y b v c).imp_left (.tail _),
    I.more.mono ⟨id, id⟩ (fun _ => id) id (fun _ => id) (fun _ _ _ => id) fun _ => .tail _⟩
theorem Inv.cons (I : Inv P E C a W σ) {l : Loc U} {x v D} (i : Int σ.h (l.sym E σ.s σ.π) x) (o : l.Val C.pays σ.s σ.h σ.D)
    (m : (x, v) ∈ D) (d : σ.D ⊆ D) (d' : D ⊆ (x, v) :: σ.D) : Inv P E C a ((l, v) :: W) { σ with D := D } :=
  ⟨I.link, fun y b => (I.nts y b).mono ⟨id, id⟩ id (fun _ => id) d fun _ => id, I.dom, fun w j b e => d (I.adr w j b e),
    fun z b => (List.mem_cons.1 (d' b)).elim (fun e => .inr ⟨l, by simp [e], e ▸ i⟩)
      fun b => (I.src z b).imp_right fun ⟨l, b, c⟩ => ⟨l, .tail _ b, c⟩,
    List.forall_mem_cons.2 ⟨⟨o.mono ⟨id, id⟩ id d, x, i, m⟩, fun l b =>
      (I.val l b).imp (.mono ⟨id, id⟩ id d) (.imp fun _ b => ⟨b.1, d b.2⟩)⟩, I.box, I.chain,
    I.more.mono ⟨id, id⟩ (fun _ => id) id d (fun _ _ _ b => (List.mem_cons.1 (d' b)).resolve_left fun e => by
      cases e; generalize l.sym E _ _ = z at i; generalize hx : Id.ek _ _ = x at i; cases i <;> cases hx) fun _ => id⟩
variable (N ω P C a) in
abbrev SimAt := Sim (η := Hon U) N ω (tm (U := U)) (sh P C.pays) (Adm P (hist C a))
variable (P E C a W) in
abbrev InvJ (J : Bool → List (List Nat) → Hon U → Prop) (σ : Hid (Hon U) (Id U)) : Prop := Inv P E C a W σ ∧ J σ.s σ.π σ.h
variable {J : Bool → List (List Nat) → Hon U → Prop}
theorem show1 (k : PubOk P E C a W) {l : Loc U} (o : l.Ok P (hist C a)) {x : Bool → Hon U → Id U}
    {K : Bool → Hon U → Nat → Play Tag}
    (hx : ∀ σ, InvJ P E C a W J σ → Int σ.h (l.sym E σ.s σ.π) (x σ.s σ.h) ∧ l.Val C.pays σ.s σ.h σ.D)
    (h : ∀ v, SimAt P N ω C a (fun s h => K s h v) (InvJ P E C a ((l, v) :: W) J)) :
    SimAt P N ω C a (fun s h => shw (tm (x s h)) (K s h)) (InvJ P E C a W J) := by
  refine Sim.obs (fun s π => W.find? fun z => z.1.sym E s π = l.sym E s π) (fun τ b π f => ?_) fun v => ?_
  · have := k.ok; clear hx h k
    induction W with
    | nil => rfl
    | cons z W ih => simp only [List.find?_cons, b.sym f (this z (.head _)) o, ih fun l m => this l (.tail _ m)]
  cases v with
  | some z =>
    have : ∀ σ, InvJ P E C a W J σ → (W.find? fun z => z.1.sym E σ.s σ.π = l.sym E σ.s σ.π) = some z →
        (x σ.s σ.h, z.2) ∈ σ.D := fun σ i e => by
      obtain ⟨-, y, b, c⟩ := i.1.val z (List.mem_of_find?_eq_some e)
      have := List.find?_some e
      rw [of_decide_eq_true this] at b
      rwa [(hx _ i).1.fn b]
    exact Sim.det (fun σ n i F => DetOf.shw ((i.1.1.ctx F).hit (this σ i.1 i.2))) ((h z.2).weak fun σ n i _ =>
      ⟨i.1.1.cons (hx _ i.1).1 (hx _ i.1).2 (this σ i.1 i.2) (fun _ a => a) fun _ a => .tail _ a, i.1.2⟩)
  | none =>
    refine Sim.new (fun σ n ⟨⟨I, j⟩, e⟩ F => ?_) h
    obtain ⟨i, vl⟩ := hx _ ⟨I, j⟩
    have no : ∀ z ∈ σ.D, ¬ Eqv n (x σ.s σ.h) z.1 := fun z m q => by
      rcases I.src z m with c | ⟨l', w, i'⟩
      · exact i.coin c q
      · simpa [(I.inj k F i i' q)] using List.find?_eq_none.1 e _ w
    refine ⟨(I.ctx F).fresh ((I.cl F i).resolve_right ?_) no,
      fun v => ⟨I.cons i vl (.head _) (fun _ a => .tail _ a) fun _ a => a, j⟩⟩
    rintro ⟨u, e, q, y, v, m, bs, c, b, g, w⟩
    obtain ⟨e', _, b', -, -, -, d, -⟩ := (I.val _ w).1
    cases b.symm.trans b'; exact g.elim (fun g => no _ d.1 (g ▸ .rfl' _)) fun g => no _ d.2 (g ▸ .rfl' _)
theorem PubOk.cons (k : PubOk P E C a W) {l : Loc U} {v} (o : l.Ok P (hist C a)) : PubOk P E C a ((l, v) :: W) :=
  ⟨k.adm, k.pays, k.bk, k.vers, k.spent, k.gn, fun r m => let ⟨i, p, wd, b, c, d⟩ := k.ups r m
    ⟨i, p, wd, b, c, fun κ o => .tail _ (d κ o)⟩, List.forall_mem_cons.2 ⟨o, k.ok⟩, k.tr⟩
/-- a loop whose rounds only show words -/
theorem simEach {α β} {f : Bool → Hon U → α → M β} {Q : List (Loc U × Nat) → α → β → Prop}
    (mono : ∀ W W' x y, W ⊆ W' → Q W x y → Q W' x y) : ∀ (l : List α) {W} {K : Bool → Hon U → List β → Play Tag},
    PubOk P E C a W → (∀ x ∈ l, ∀ W1 (K : Bool → Hon U → β → Play Tag), W ⊆ W1 → PubOk P E C a W1 →
      (∀ y W2, W1 ⊆ W2 → Q W2 x y → PubOk P E C a W2 → SimAt P N ω C a (fun s h => K s h y) (InvJ P E C a W2 J)) →
      SimAt P N ω C a (fun s h => f s h x (K s h)) (InvJ P E C a W1 J)) →
    (∀ ys W', W ⊆ W' → List.Forall₂ (Q W') l ys → PubOk P E C a W' →
      SimAt P N ω C a (fun s h => K s h ys) (InvJ P E C a W' J)) →
    SimAt P N ω C a (fun s h => each (f s h) l (K s h)) (InvJ P E C a W J)
  | [], W, _, k, _, h => h [] W (fun _ => id) .nil k
  | x :: l, W, K, k, g, h => g x (.head _) W _ (fun _ => id) k fun y W2 s q k2 =>
    simEach mono l (K := fun s h ys => K s h (y :: ys)) k2 (fun x m W1 K s' => g x (.tail _ m) W1 K (List.Subset.trans s s'))
      fun ys W' s' r k' => h (y :: ys) W' (List.Subset.trans s s') (.cons (mono _ _ _ _ s' q) r) k'
theorem showAll {κ} {l : κ → Loc U} {x : Bool → Hon U → κ → Id U} (ks : List κ) {K : Bool → Hon U → List Nat → Play Tag}
    (k : PubOk P E C a W) (g : ∀ b ∈ ks, (l b).Ok P (hist C a) ∧ ∀ W' σ, W ⊆ W' → InvJ P E C a W' J σ →
      Int σ.h ((l b).sym E σ.s σ.π) (x σ.s σ.h b) ∧ (l b).Val C.pays σ.s σ.h σ.D)
    (h : ∀ vs W', W ⊆ W' → List.Forall₂ (fun b v => (l b, v) ∈ W') ks vs → PubOk P E C a W' →
      SimAt P N ω C a (fun s h => K s h vs) (InvJ P E C a W' J)) :
    SimAt P N ω C a (fun s h => each (fun b => shw (tm (x s h b))) ks (K s h)) (InvJ P E C a W J) :=
  simEach (Q := fun W b v => (l b, v) ∈ W) (fun _ _ _ _ s m => s m) ks k (fun b m W1 _ s k1 h =>
    show1 k1 (g b m).1 (fun σ => (g b m).2 W1 σ s) fun v => h v _ (fun _ => .tail _) (.head _) (k1.cons (g b m).1)) h
theorem Ctx.psi {D ans} (X : Ctx ω D ans n) {e : Pl U} {bs} (q)
    (f : List.Forall₂ (fun g b => (rid e 0 0 (.B g), b) ∈ D) (List.range ((e.e.N + 1) / 2)) bs) :
    n (e.ent.ψ .h q) = .w (ω (.call .pad (q :: bs))) := by
  refine X.pub (by simp) (List.cons_eq_cons.2 ⟨X.w _, ?_⟩)
  change List.map n (List.map _ (List.range ((e.e.N + 1) / 2))) = _
  generalize List.range _ = l at f
  induction f with
  | nil => rfl
  | cons b _ ih => exact List.cons_eq_cons.2 ⟨X.hit b, ih⟩
variable (ω) in
/-- the calls that an opened output programs -/
def prog (q : Nat) (o : (Ad × Nat) × Nat) (c m : Nat) (bs : List Nat) (r : Nat) : List (Key × Call × Nat) :=
  [(.out q, (.cm, [ω (.call .own [r, o.1.1.1]), ω (.call .pad ((q + 1) :: bs)), o.1.2]), m),
    (.pt q, (.msg, [r, o.1.1.2, o.1.2, o.2, o.1.1.1]), c)]
theorem Inv.args (I : Inv P E C a W σ) (F : σ.Fix ω tm n) {u q o c m bs r} (w : (.rcm u q o c m bs, r) ∈ W) :
    ∃ e, σ.h.plans.lookup u = some e ∧ ∀ z ∈ prog ω q o c m bs r, ∃ l, tm (rid e 0 0 z.1) = .h z.2.1.1 l ∧
      n (.h z.2.1.1 l) = .w z.2.2 ∧ l.map n = z.2.1.2.map .w := by
  have X := I.ctx F
  obtain ⟨⟨e, _, b, -, -, g, d, f⟩, x, i, d'⟩ := I.val _ w
  cases i.fn (.rc b)
  refine ⟨e, b, List.forall_mem_cons.2 ⟨⟨_, rfl, X.hit d.1, ?_⟩, List.forall_mem_singleton.2 ⟨_, rfl, X.hit d.2, ?_⟩⟩⟩
  · simp [g, X.psi _ f, cast_w, X.w]
    exact X.pub (by simp) (List.cons_eq_cons.2 ⟨X.hit d', by simp [X.w]⟩)
  · simp [g, cast_w, X.w]; exact X.hit d'
theorem ask_det (t) (b : List Nat) : ∃ v, ∀ σ n, Inv P E C a W σ → σ.Fix ω tm n → n (.h t (b.map .w)) = .w v := by
  by_cases c : ∃ u q o c m bs r, (Loc.rcm u q o c m bs, r) ∈ W ∧ ∃ z ∈ prog ω q o c m bs r, z.2.1 = (t, b)
  · obtain ⟨u, q, o, c, m, bs, r, w, z, mz, e⟩ := c
    obtain ⟨rfl, rfl⟩ : z.2.1.1 = t ∧ z.2.1.2 = b := by rw [e]; exact ⟨rfl, rfl⟩
    refine ⟨z.2.2, fun σ n I F => ?_⟩
    obtain ⟨e, -, g⟩ := I.args F w
    obtain ⟨l, -, d, g⟩ := g z mz
    exact d ▸ (I.ctx F).F.congr (x := .h _ _) (y := .h _ _) ⟨rfl, ((I.ctx F).F.ws _).trans g.symm⟩
  refine ⟨ω (.call t b), fun σ n I F => ?_⟩
  have X := I.ctx F
  refine X.F.opn _ _ b (Ctx.miss fun z mz _ s => c ?_) (X.F.ws b)
  have op : Opened n (tm z.1) := s.opened (by
    rw [opened_map, X.F.ws]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial)
  rcases I.src z mz with (⟨_, _, _, _, -, -, e⟩ | ⟨w, k, e | e | ⟨_, e⟩, -⟩) | ⟨l, -, i⟩ <;>
    try exact absurd op (X.closed (e ▸ trivial))
  obtain ⟨u, e, q, y, v, m, bs, c, d, g, w⟩ := (I.cl F i).resolve_left fun c => X.closed c op
  obtain ⟨e', d', f⟩ := I.args F w
  cases d.symm.trans d'
  obtain ⟨x, mx, g⟩ : ∃ x ∈ prog ω q y v m bs c, z.1 = rid e 0 0 x.1 :=
    g.elim (⟨_, .head _, ·⟩) (⟨_, .tail _ (.head _), ·⟩)
  obtain ⟨l, f, -, j⟩ := f x mx
  rw [g, f] at s
  exact ⟨u, q, y, v, m, bs, c, w, x, mx, Prod.ext s.1.symm
    (List.map_injective_iff.2 (fun _ _ => Tm.w.inj) (((X.F.ws _).symm.trans s.2).trans j)).symm⟩
end PrivacyGame.Logged
