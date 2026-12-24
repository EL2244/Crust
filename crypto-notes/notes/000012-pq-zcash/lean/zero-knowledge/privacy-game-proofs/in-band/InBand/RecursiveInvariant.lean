import InBand.RecursiveServedShape
/-! The invariant of the ideal side: shown words W by public location, and the nodes they stand for on side s. -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
variable {U : Nat} (P : Params) (R : Pubr) (E : Env U T)
local notation "G" => sig U
inductive Loc (U : Nat) | pos (a : Pos (sig U)) | rcm (i : Nat) (p : Pay (sig U)) (u q a v : Nat) | A (u j : Nat) | chg (u f : Nat)
  | cell (i : Nat) (p : Pay (sig U)) (u j : Nat) | ek (w : Bool → Fin U) (j : Nat) | ix (t : Nat)
def Loc.sym (s : Bool) (π : List (List Nat)) : Loc U → Sym U
  | .pos a => .lab (a.label s π) | .rcm i p u q a v => .rc ((Pos.opn i p u q false).label s π) a v
  | .A u j => .A u j | .chg u f => .chg u f | .ek w j => .nm 1 (w s) j | .ix t => .nm 0 t 0
  | .cell i p u j => .nm 2 u ((ord (p s) (p false).memo.length (perm (π.getD i []))).getD j 0)
def Two : Loc U → Loc U → Prop | .ek w _, .ek w' _ => w false = w' false ↔ w true = w' true | _, _ => True
def Loc.Ok (H : Hist G) : Loc U → Prop
  | .pos a => a.Ok H | .rcm i p u q .. => (Pos.opn i p u q false).Ok H
  | .cell i p u j => H.At i u p ∧ j < (p false).memo.length | _ => True
def loc (i : Nat) (p : Pay G) (y : Frm) : Key → Loc U
  | .A j => .A y.u j | .cms => .chg y.u y.f | .tg q b => .pos (.ver i p y q b)
def Hon.Has (h : Hon U) (e : Entry U T) : Prop := ∃ u, (u, e) ∈ h.plans
section
variable (ps : List (Nat × Pay (sig U))) (s : Bool) (h : Hon U)
def OutAt (u : Nat) (e : Entry U T) (i : Nat) (o : Nat × Bool × (Nat ⊕ Nat) × Nat) : Prop :=
  h.plans.lookup u = some e ∧ ∃ p, ps.lookup u = some p ∧ (p s).outs[i]? = some o
inductive Int : Sym U → Id U → Prop
  | nf {x y f} : h.key x = some y → Int (.lab (x, f)) (y.nf f)
  | cm {u e i j o y v} : OutAt ps s h u e i (j, o) → e.q.outs[i]? = some (y, v) → Int (.lab (.out u j, 0)) (.cm e (some i) y v)
  | pad {u e i j o} : OutAt ps s h u e i (j, o) → Int (.lab (.out u j, 1)) (.pad e i)
  | rc {u e i j a v} : OutAt ps s h u e i (j, false, .inl a, v) → Int (.rc (.out u j, 0) a v) (rcId e (some i))
  | A {u e j} : h.plans.lookup u = some e → Int (.A u j) (.A e j)
  | chg {u e f} : h.plans.lookup u = some e → f ≤ e.q.w → Int (.chg u f) (.cm e none e.q.pks (e.q.w - f))
  | nm {k i j} : Int (.nm k i j) (.r (seed U k i j))
structure Ent (K : Book G) (p : Side G) (e : Entry U T) : Prop where
  ins : List.Forall₂ (fun x y => h.notes.lookup x = some ⟨e.a, y.1, y.2⟩) p.ins e.q.ins
  outs : List.Forall₂ (fun o y => y.2 = o.2.2.2 ∧ ∀ a, o.2.2.1 = .inl a → y.1 = .w (pkOf a)) p.outs e.q.outs
  w : e.q.w = (p.rest K 0).toNat
structure Link (K : Book G) (t : Nat) (π : List (List Nat)) : Prop where
  keys : h.plans.map (·.1) = ps.map (·.1)
  lenπ : π.length = ps.length
  ent : ∀ u p e, ps.lookup u = some p → h.plans.lookup u = some e → Ent h K (p s) e ∧
    (e.ord E).map (fun z => (sl (p s)).getD z.2 0) = perm (π.getD ((ps.map (·.1)).idxOf u) [])
  src : ∀ x ∈ h.plans, ∃ e, (x.1, e) ∈ h.pend ∧ x.2.z = e.z
  has : ∀ u p, K.pays.lookup u = some p → Shape P R p → (h.pend.lookup u).isSome
  pend : ∀ u p e, K.pays.lookup u = some p → h.pend.lookup u = some e → Ent h K p e
  z : ∀ x ∈ h.pend, (K.pays.lookup x.1).isSome ∧ ∃ i < t, x.2.z = .atom (2 * i + 1)
  zi : ∀ x ∈ h.pend, ∀ y ∈ h.pend, x.2.z = y.2.z → x.1 = y.1
  eb : ∀ u p e, K.pays.lookup u = some p → h.pend.lookup u = some e →
    ∃ y τ, K.vers.find? (·.u = u) = some y ∧ y.r ≤ τ ∧ e.q.eb = lastEp P R p.info τ
def Kind (gv : List (Nat × Note Nat)) (D : List (Id U × Nat)) (y : Hd × NT U) : Prop := match y.1 with
  | .given g => ∃ x, (g, x) ∈ gv ∧ y.2.N = x.map .w ∧ (.pk y.2.a y.2.k, x.pk) ∈ D ∧ y.2.k ≠ 0
  | .rest u => ∃ e, h.plans.lookup u = some e ∧ y.2.N.rcm = tm P E (rcId e none)
  | .slot u j => ∃ e i o, OutAt ps s h u e i (j, true, o) ∧ y.2.N.rcm = tm P E (rcId e (some i))
structure Xtra (K : Book G) (ld : List Nat) (a : Aux) (ans : List Nat) : Prop where
  sb : ∀ x ∈ a.B.s, (∃ r ∈ a.ups, ∃ tx, x ∈ (boxOf P r.2 0 tx).s) ∨ x.1 ∈ 0 :: ans
  en : ∀ z ∈ a.enc, z.c ∈ ans
  pk : ∀ x ∈ h.pend ++ h.plans, ∃ p, K.pays.lookup x.1 = some p ∧ List.Forall₂ (fun o y => o.2.1 → ∃ w,
    K.adr.lookup o.2.2.1 = some w ∧ (o.2.2.1.isLeft ∨ ∃ k, y.1 = tm P E (.pk w k))) p.outs x.2.q.outs
  lnd : ∀ u ∈ ld, ∃ p e, ps.lookup u = some p ∧ h.plans.lookup u = some e ∧ ∀ (i : Nat) o, (p s).outs[i]? = some o → o.2.1 →
    ∃ y ∈ h.notes, K.adr.lookup o.2.2.1 = some y.2.a ∧ e.out E i = some y.2.N
end
def Coin (h : Hon U) (K : Book G) (x : Id U) : Prop := (∃ a : Fin U, x = .r a) ∨
  (∃ e, h.Has e ∧ (x = .co e 7 0 ∨ ∃ i, x = .co e 0 i)) ∨ ∃ w k, x = .pk w k ∧ k ≤ (adrs K w).length
structure Inv (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) (σ : Hid (Hon U) (Id U)) : Prop where
  link : Link P R E C.pays σ.s σ.h (C.K σ.s) C.t σ.π
  nts : ∀ y ∈ σ.h.notes, Kind P E C.pays σ.s σ.h a.gv σ.D y
  dom : σ.h.notes.map (fun y => (y.1, y.2.a)) = (C.K σ.s).notes.map fun y => (y.1, y.2.owner)
  adr : ∀ w (i : Nat) v, (adrs (C.K σ.s) w)[i]? = some (.inl v) → (.pk w (i + 1), pkOf v) ∈ σ.D
  src : ∀ z ∈ σ.D, Coin σ.h (C.K σ.s) z.1 ∨ ∃ l, (l, z.2) ∈ W ∧ Int C.pays σ.s σ.h (l.sym σ.s σ.π) z.1
  val : ∀ l ∈ W, ∃ x, Int C.pays σ.s σ.h (l.1.sym σ.s σ.π) x ∧ (x, l.2) ∈ σ.D
  msk : ∀ e, σ.h.Has e → ∃ v, (.co e 7 0, v) ∈ σ.D
  box : ∀ x ∈ a.B.v, (∃ r ∈ a.ups, ∃ j < r.2.eff.c, x = r.2.inst P x.an j) ∨ ∀ w ∈ x.outs, w ∈ 0 :: σ.ans
  chain : ∀ Y ∈ C.L.flatten, ∀ v ∈ Y.shows ++ [Y.cms], v ∈ 0 :: σ.ans ∨
    ∃ i p y κ, y.u ∈ C.landed ∧ (loc i p y κ, v) ∈ W
  x : Xtra P E C.pays σ.s σ.h (C.K σ.s) C.landed a σ.ans
def Cells (W : List (Loc U × Nat)) (i : Nat) (p : Pay G) (u : Nat) (vs : List Nat) : Prop :=
  List.Forall₂ (fun j v => (.cell i p u j, v) ∈ W) (List.range (p false).memo.length) vs
def Shown (H : Hist G) (W : List (Loc U × Nat)) (y : Frm) (Y : Form) : Prop := ∃ i p, ∃ ℓ : Nat × List Nat, ∃ wd, H.At i y.u p ∧
  Y = formOf P { p false with memo := srt ℓ.2 } y ℓ.1 wd ∧ (∀ κ : Key, κ.Ok P p.n → (loc i p y κ, wd κ) ∈ W) ∧ Cells W i p y.u ℓ.2
/-- what holds of the public record -/
structure PubOk (C : Pub G) (a : Aux) (W : List (Loc U × Nat)) : Prop where
  adm : ∃ σ, Adm C.toHist σ
  pays : ∀ u (p : Pay G), C.pays.lookup u = some p → (1 ≤ p.n ∧ p.n ≤ P.nmax ∧ (p false).v.natAbs ≤ P.M) ∧
    ∀ d, (p d).slots.length = p.n ∧ (C.K d).pays.lookup u = some (p d)
  bk : ∀ d u p, (C.K d).pays.lookup u = some p → ∀ x ∈ p.ins, ((C.K d).notes.lookup x).isSome
  vr : ∀ d, ∀ y ∈ (C.K d).vers, ∃ p, (C.K d).pays.lookup y.u = some p ∧ 0 ≤ p.rest (C.K d) y.f
  dom : ∀ d, ∀ y ∈ (C.K d).notes, y.1.Old C
  spent : ∀ u ∈ C.landed, ∃ p, C.pays.lookup u = some p ∧ ∀ d, (p d).ins ⊆ (C.K d).spent
  gn : (a.gv.map fun x => (x.2.pk, x.2.rcm, x.2.ψ)).Nodup
  ups : ∀ r ∈ a.ups, Shown P C.toHist W r.1 r.2
  ok : ∀ l ∈ W, l.1.Ok C.toHist
  rc : ∀ i p u q a v c, (.rcm i p u q a v, c) ∈ W → ∀ b, ∃ m, (.pos (.opn i p u q b), m) ∈ W
  ek : ∀ w j v, (.ek w j, v) ∈ W → ∃ a, ∀ d, (.inl a, w d) ∈ (C.K d).adr

variable {P R E} {ps ps' : List (Nat × Pay (sig U))} {s : Bool} {h h' : Hon U} {π : List (List Nat)}
theorem Shown.mono {H H' : Hist G} {W W' y Y} (l : H.Le H') (w : W ⊆ W') (a : Shown P H W y Y) : Shown P H' W' y Y :=
  let ⟨i, p, ℓ, wd, a, b, c⟩ := a; ⟨i, p, ℓ, wd, a.mono l, b, fun κ o => w (c.1 κ o), c.2.imp fun _ _ m => w m⟩
theorem le_rfl' {H : Hist G} : H.Le H := ⟨List.prefix_rfl, fun _ => id, fun _ => id⟩
theorem ord_inj {p : Side G} {c l j j'} (a : j < c) (b : j' < c) : (ord p c (perm l)).getD j 0 = (ord p c (perm l)).getD j' 0 ↔ j = j' := by
  have := ord_nd (p := p) (c := c) ((perm_perm l).nodup_iff.2 List.nodup_range)
  rw [getD_lt (by omega), getD_lt (by omega), this.1.getElem_inj_iff]
theorem Matched.sym {H : Hist G} {τ N} (a : Adm H τ) (f : Fits N H.sh π) {l l' : Loc U} (o : l.Ok H) (o' : l'.Ok H) (tw : Two l l') :
    l.sym false π = l'.sym false π ↔ l.sym true (act τ π) = l'.sym true (act τ π) := by
  cases l <;> cases l' <;> simp only [Loc.sym, reduceCtorEq, Sym.lab.injEq, Sym.rc.injEq, Sym.nm.injEq, true_and,
    OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, one_ne_zero, zero_ne_one, false_and]
  · exact a.label f o o'
  · rw [a.label f (a := .opn ..) (b := .opn ..) o o']
  · refine and_congr_right fun e => ?_
    subst e; cases o.1.1.symm.trans o'.1.1; cases o.1.2.trans o'.1.2.symm
    rw [ord_inj o.2 o'.2, ord_inj o.2 o'.2]
  · rw [Fin.val_inj, Fin.val_inj, show _ ↔ _ from tw]
theorem Loc.Ok.mono {H H' : Hist G} (l : H.Le H') : ∀ {a : Loc U}, a.Ok H → a.Ok H'
  | .pos _, h => Pos.Ok.mono l h | .rcm .., h => Pos.Ok.mono (a := .opn _ _ _ _ false) l h | .A .., h => h | .chg .., h => h
  | .cell .., h => ⟨h.1.mono l, h.2⟩ | .ek .., h => h | .ix .., h => h
theorem sym_app {H : Hist G} {l : Loc U} (o : l.Ok H) (e : π.length = H.pays.length) (c) :
    l.sym s (π ++ [c]) = l.sym s π := by
  have : ∀ {i u p}, H.At i u p → (π ++ [c]).getD i [] = π.getD i [] := fun o => by
    have := (List.getElem?_eq_some_iff.1 o.get).1
    simp [List.getD, List.getElem?_append_left (e ▸ this)]
  have s' : ∀ {i u p q}, H.At i u p → slotAt (π ++ [c]) i q = slotAt π i q := fun o => by rw [slotAt, this o, slotAt]
  rcases l with (_ | _ | _) | _ | _ | _ | _ | _ | _ <;> simp only [Loc.sym, Pos.label] <;>
    first | rw [s' o.2.1] | rw [s' o.1] | rw [this o.1]
structure Grow (ps ps' : List (Nat × Pay G)) (h h' : Hon U) : Prop where
  pays : ∀ {u p}, ps.lookup u = some p → ps'.lookup u = some p
  plans : ∀ {u e}, h.plans.lookup u = some e → h'.plans.lookup u = some e
  notes : ∀ {x y}, h.notes.lookup x = some y → h'.notes.lookup x = some y
theorem OutAt.mono (g : Grow ps ps' h h') {u e i o} (a : OutAt ps s h u e i o) : OutAt ps' s h' u e i o :=
  ⟨g.plans a.1, a.2.imp fun _ b => ⟨g.pays b.1, b.2⟩⟩
theorem Int.mono (g : Grow ps ps' h h') {a x} (i : Int ps s h a x) : Int ps' s h' a x := by
  cases i with
  | @nf x _ _ k => exact .nf (by cases x; exacts [g.notes k, k, k])
  | cm k l => exact .cm (k.mono g) l
  | pad k => exact .pad (k.mono g)
  | rc k => exact .rc (k.mono g)
  | A k => exact .A (g.plans k)
  | chg k l => exact .chg (g.plans k) l
  | nm => exact .nm
theorem Xtra.mono {K K' : Book G} {ld a a' ans ans'} (x : Xtra P E ps s h K ld a ans) (g : Grow ps ps' h h')
    (k1 : ∀ {r w}, K.adr.lookup r = some w → K'.adr.lookup r = some w)
    (k2 : ∀ {u p}, K.pays.lookup u = some p → K'.pays.lookup u = some p) (n : h.notes ⊆ h'.notes) (an : ans ⊆ ans')
    (pl : ∀ y ∈ h'.pend ++ h'.plans, ∃ z ∈ h.pend ++ h.plans, y.1 = z.1 ∧ y.2.q = z.2.q := by exact fun y m => ⟨y, m, rfl, rfl⟩)
    (e : a'.B.s = a.B.s ∧ a'.ups = a.ups ∧ a'.enc = a.enc := by exact ⟨rfl, rfl, rfl⟩) : Xtra P E ps' s h' K' ld a' ans' :=
  ⟨e.1 ▸ e.2.1 ▸ fun y m => (x.sb y m).imp_right (List.cons_subset_cons 0 an ·), e.2.2 ▸ fun z m => an (x.en z m), fun y m => by
    obtain ⟨z, a, b, c⟩ := pl y m; obtain ⟨p, d, f⟩ := x.pk z a
    exact ⟨p, b ▸ k2 d, c ▸ f.imp fun _ _ g o => (g o).imp fun _ g => ⟨k1 g.1, g.2⟩⟩, fun u m =>
    let ⟨p, e, a, b, c⟩ := x.lnd u m; ⟨p, e, g.pays a, g.plans b, fun i o d f => let ⟨y, m, c⟩ := c i o d f; ⟨y, n m, k1 c.1, c.2⟩⟩⟩
theorem Kind.mono (g : Grow ps ps' h h') {gv gv' D D' y} (v : gv ⊆ gv')
    (d : D ⊆ D') (a : Kind P E ps s h gv D y) : Kind P E ps' s h' gv' D' y := by
  obtain ⟨_ | _ | _, y⟩ := y
  · exact a.imp fun _ b => ⟨v b.1, b.2.1, d b.2.2.1, b.2.2.2⟩
  · exact a.imp fun _ b => ⟨g.plans b.1, b.2⟩
  · obtain ⟨e, i, a, b⟩ := a; exact ⟨e, i, a, b.1.mono g, b.2⟩
theorem Grow.rfl : Grow ps ps h h := ⟨id, id, id⟩
theorem OutAt.fn {u e i o e' i' o'} (a : OutAt ps s h u e i o) (b : OutAt ps s h u e' i' o') :
    e = e' ∧ (o.1 = o'.1 → i = i') ∧ (i = i' → o = o') := by
  obtain ⟨a1, p, a2, a3⟩ := a; obtain ⟨b1, p', b2, b3⟩ := b
  cases a1.symm.trans b1; cases a2.symm.trans b2
  exact ⟨rfl, outs_idx a3 b3, fun e => by subst e; exact Option.some.inj (a3.symm.trans b3)⟩
theorem Int.fn {a x y} (i : Int ps s h a x) (j : Int ps s h a y) : x = y := by
  cases i <;> cases j <;> rename_i a b <;> try (cases ‹h.key (.out ..) = _›)
  · rename_i k; cases k.symm.trans b; rfl
  · rename_i k l _ _ _ _ _; obtain ⟨rfl, c, d⟩ := k.fn b; cases c rfl; cases l.symm.trans a; rfl
  · rename_i k _ _; obtain ⟨rfl, c, d⟩ := k.fn b; cases c rfl; rfl
  · rename_i k _; obtain ⟨rfl, c, d⟩ := k.fn b; cases c rfl; rfl
  · rename_i k; cases k.symm.trans b; rfl
  · rename_i k _ _; cases k.symm.trans a; rfl
  · rfl
variable {K : Book (sig U)} {t : Nat}
theorem has_of {u e} (m : h.plans.lookup u = some e) : h.Has e := ⟨u, look_mem m⟩
theorem Link.ex (l : Link P R E ps s h K t π) {u p} (m : ps.lookup u = some p) : ∃ e, h.plans.lookup u = some e :=
  look_some (l.keys ▸ List.mem_map.2 ⟨_, look_mem m, rfl⟩)
theorem Link.idx (l : Link P R E ps s h K t π) {u u' e} (m : h.plans.lookup u = some e)
    (m' : h.plans.lookup u' = some e) : u = u' :=
  let ⟨_, a, b⟩ := l.src _ (look_mem m); let ⟨_, c, d⟩ := l.src _ (look_mem m'); l.zi _ a _ c (b.symm.trans d)
theorem Link.out (l : Link P R E ps s h K t π) {u e i o} (a : OutAt ps s h u e i o) :
    ∃ y, e.q.outs[i]? = some (y, o.2.2.2) ∧ ∀ a, o.2.2.1 = .inl a → y = .w (pkOf a) := by
  obtain ⟨a1, p, a2, a3⟩ := a
  obtain ⟨y, b, c, d⟩ := (f2_get (l.ent u p e a2 a1).1.outs).1 a3; exact ⟨y.1, c ▸ b, d⟩
theorem Int.wf {a x} (i : Int ps s h a x) : x.Wf h.Has := by
  cases i with
  | nf => trivial
  | cm k l => exact ⟨has_of k.1, l⟩
  | pad k => exact has_of k.1
  | rc k => exact (rc_wf (has_of k.1)).1
  | A k => exact has_of k
  | chg k => exact ⟨has_of k, rfl⟩
  | nm => trivial
theorem Int.coin {a x} (i : Int ps s h a x) : ¬ Coin h' K x := by
  cases i <;> simp [Coin, NT.nf, rcId, seed]; omega
theorem Ent.len {p e} (a : Ent h K p e) : e.q.n = p.slots.length := by
  rw [Req.n, ← a.ins.length_eq, ← a.outs.length_eq, sl_len]
/-- the action at place q: an input, or an output, in the slot that the order names -/
theorem Link.place {H : Hist G} (l : Link P R E H.pays s h K t π) {i u p e q} (a : H.At i u p)
    (b : h.plans.lookup u = some e) (lt : q < (p s).slots.length) : slotAt π i q = (sl (p s)).getD (actAt E e q) 0 ∧
    ((∃ k x z, (e.ord E)[q]? = some (.inl x, k) ∧ (p s).slots[slotAt π i q]? = some (.inp z) ∧
      h.notes.lookup z = some ⟨e.a, x.1, x.2⟩) ∨ ∃ k y o, (e.ord E)[q]? = some (.inr y, e.q.ins.length + k) ∧
      e.q.outs[k]? = some y ∧ (p s).outs[k]? = some (slotAt π i q, o)) := by
  obtain ⟨en, o⟩ := l.ent _ p e a.1 b
  have sl' : ∀ {z}, (e.ord E)[q]? = some z → slotAt π i q = (sl (p s)).getD z.2 0 := fun g => by
    rw [slotAt, a.2, ← o, List.getD, List.getElem?_map, g]; rfl
  rcases ord_cases (E := E) e (en.len ▸ lt) with ⟨k, x, d, g⟩ | ⟨k, x, d, g⟩ <;> refine ⟨actAt_eq g ▸ sl' g, ?_⟩
  · obtain ⟨z, d1, d2⟩ := (f2_get en.ins).2 d
    exact .inl ⟨k, x, z, g, sl' g ▸ sl_in d1, d2⟩
  · obtain ⟨o, d1, -⟩ := (f2_get en.outs).2 d
    exact .inr ⟨k, x, o.2, g, d, by rw [sl' g, ← en.ins.length_eq, sl_out d1]; exact d1⟩
/-- the node that a release shows under a key is the one that its location names -/
theorem Link.rid {H : Hist G} (l : Link P R E H.pays s h K t π) {i p y e} (a : H.At i y.u p)
    (b : h.plans.lookup y.u = some e) (f : 0 ≤ (p s).rest K y.f) {κ : Key} (ok : κ.Ok P (p s).slots.length) :
    Int H.pays s h ((loc i p y κ).sym s π) (rid E e y.e y.f κ) := by
  cases κ with
  | A j => exact .A b
  | cms => exact .chg b (by rw [(l.ent _ p e a.1 b).1.w]; simp only [Side.rest] at f ⊢; omega)
  | tg q c =>
    simp only [loc, Loc.sym, Pos.label]
    rcases (l.place a b ok).2 with ⟨k, x, z, g, d1, d2⟩ | ⟨k, x, o, g, d, d1⟩
    · rw [rid_in g, Side.name, d1]; exact .nf (x := .note z) d2
    · rw [rid_out g, show _ = _ from (out_name (List.mem_of_getElem? d1)).1]
      cases c; exacts [.cm ⟨b, p, a.1, d1⟩ d, .pad ⟨b, p, a.1, d1⟩]
theorem Link.opn {H : Hist G} (l : Link P R E H.pays s h K t π) {i u p e q o} (a : H.At i u p)
    (b : h.plans.lookup u = some e) (lt : q < (p s).slots.length) (op : (p s).opn (slotAt π i q) = some o) :
    (∀ c, Int H.pays s h ((Loc.pos (.opn i p u q c)).sym s π) (PrunedLedger.rid E e 0 0 (.tg q c))) ∧
    Int H.pays s h ((Loc.rcm i p u q o.1 o.2).sym s π) (.co e 3 (actAt E e q)) := by
  simp only [Loc.sym, Pos.label, op, Option.isSome_some, if_true]
  rcases (l.place a b lt).2 with ⟨k, x, z, g, d1, d2⟩ | ⟨k, x, ⟨c, o'⟩, g, d, d1⟩
  · rw [Side.opn, d1] at op; cases op
  obtain ⟨-, o1, o2⟩ := out_name (u := u) (List.mem_of_getElem? d1)
  refine ⟨fun c => by rw [rid_out g]; cases c; exacts [.cm ⟨b, p, a.1, d1⟩ d, .pad ⟨b, p, a.1, d1⟩], ?_⟩
  cases c
  · obtain ⟨v, e1, e2⟩ := o2 rfl
    cases op.symm.trans e2; obtain ⟨_, _⟩ := o'; cases e1
    rw [actAt_eq g]; exact .rc ⟨b, p, a.1, d1⟩
  · cases op.symm.trans (o1 rfl)
end PrivacyGame.Recursive
