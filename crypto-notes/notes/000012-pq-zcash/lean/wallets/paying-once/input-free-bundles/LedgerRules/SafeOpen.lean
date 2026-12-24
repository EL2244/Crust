import LedgerRules.HistoryLaw
/-! Calls of the facts V and S; what an accepted witness says; openings are unique under NC. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
abbrev Po (W : Type) := Pos W U Bool
abbrev Lk (W : Type) := ChainCircuits.Link W U Bool

abbrev Ro (W : Type) := Row W U Bool
/-- y is the output of a listed call with tag t -/
def Tag (D : List (Call W)) (t : Nat) (y : W) : Prop := ∃ xs, (t, xs) ∈ D ∧ y = o.H t xs
def VT (D : List (Call W)) (y : W) : Prop := ∃ t, 128 ≤ t ∧ Tag o D t y
/-- The duties of the slots that integrity uses: history (Sound) and virtual actions (own tags, from 128). -/
structure Slot extends Sound o P Hs where
  aC : W → Ro W → List (Call W)
  gC : W → U → Ro W → List (Call W)
  va : P.vt.on = true → ∀ h r, VT o (aC h r) (P.vt.a (val o) h r)
  vg : P.vt.on = true → ∀ h e r, if (P.vt.key (val o) h e r).1 then VT o (gC h e r) (P.vt.key (val o) h e r).2.1
    else VT o (gC h e r) (P.vt.g (val o) h e r).1 ∧ VT o (gC h e r) (P.vt.g (val o) h e r).2
/-- the slots' call lists, as data -/
structure SC (o : Ops W) (P : Par) (Hs : Hist) where
  nfC : W → U → List (Call W)
  chkC : W → U → Ps W → Rows W → List (Call W)
  fileC : List (View W) → List (Call W)
  aC : W → Ro W → List (Call W) := fun _ _ => []
  gC : W → U → Ro W → List (Call W) := fun _ _ _ => []
variable {o P Hs} in
@[reducible] def Slot.sc (N : Slot o P Hs) : SC o P Hs := ⟨N.nfC, N.chkC, N.fileC, N.aC, N.gC⟩
variable {o P Hs} in
def Slot.plain (N : Sound o P Hs) (h : P.vt.on = false) : Slot o P Hs :=
  ⟨N, fun _ _ => [], fun _ _ _ => [], by simp [h], by simp [h]⟩

def cmC (k psi : W) (v : U) : Call W := (DomainTagNumber.cm, [k, psi, (val o).n v])
def posC (rho : W) (p : Po W) : List (Call W) :=
  cmC o (p.k (val o) P rho) (p.psi (val o) P rho) p.v ::
  if p.sp then [(DomainTagNumber.nk, [p.x]), (DomainTagNumber.pk, [p.o, o.H DomainTagNumber.nk [p.x]]), (DomainTagNumber.k, [p.t, p.y (val o) P rho]),
      (DomainTagNumber.mk, [p.x, p.o, p.t, p.f]), (DomainTagNumber.as, [p.z, p.cm (val o) P rho])]
  else [(DomainTagNumber.pad, [rho, p.x]), (DomainTagNumber.ao, [p.z, p.cm (val o) P rho])]
def linkC (l : Lk W) : List (Call W) :=
  [(DomainTagNumber.L, [l.b, l.rho, (val o).pk l.s ((val o).bits [l.owed]) l.x1 0]), (DomainTagNumber.A, [l.rk, l.rest (val o) P])]
def ancC (e : U) (rt hr sp : W) : Call W := (DomainTagNumber.an, [(val o).n e, rt, hr, sp])
def feeC (k : W) (w cap : U) : Call W := (DomainTagNumber.f, [k, (val o).n2 w cap])
/-- the words under B -/
def descs (x : VPub W U Bool) (w : VWit W U Bool) : List W :=
  (x.on.zip w.pos).map (fun q => if q.1 then q.2.a (val o) P w.rho else zero o) ++
    [if x.last then feeDesc (val o) P w.kF w.w w.cap else zero o]
def hin (x : VPub W U Bool) (w : VWit W U Bool) : List (Bool × W × U) :=
  w.lend (val o) P (w.keys (val o) P x)
def dkIn (w : VWit W U Bool) : List W := [rkOf (val o) P w.al (w.pos.map (·.o)), (val o).n w.db]
variable {o P Hs} in
def dkC (N : SC o P Hs) (w : VWit W U Bool) : List (Call W) :=
  (DomainTagNumber.dk, dkIn o P w) :: (N.nfC (w.dk (val o) P) w.e ++ N.nfC (w.dk (val o) P) (w.e + 1))
variable {o P Hs} in
def callsV (N : SC o P Hs) (x : VPub W U Bool) (w : VWit W U Bool) : List (Call W) :=
  [ancC o w.e w.rt w.hr w.sp, (DomainTagNumber.rk, w.al :: w.pos.map (·.o)), (DomainTagNumber.B, descs o P x w), feeC o w.kF w.w w.cap,
   (DomainTagNumber.r, [w.tr, w.gr]), cmC o w.kF x.A (w.w - x.fee)] ++ dkC N w ++ linkC o P w.prev ++ linkC o P (w.link (val o) P x) ++
  w.pos.flatMap (fun p => posC o P w.rho p ++ N.nfC (p.key (val o) P w.e).2.1 w.e ++ N.nfC (p.key (val o) P w.e).2.1 (w.e + 1) ++
    climbC o DomainTagNumber.nd (p.leaf (val o) P w.rho w.e).2 p.path ++ if p.isV (val o) P then N.aC p.o p.row ++ N.gC p.o w.e p.row else []) ++
  N.chkC w.hr w.e (hin o P x w) w.hist
def callsS (x : SPub W U) (w : SWit W U Bool) : List (Call W) :=
  [(DomainTagNumber.rk, w.al :: w.blinds.map (owOf (val o) w.au)), (DomainTagNumber.A, [rkOf (val o) P w.al (w.blinds.map (owOf (val o) w.au)), w.rest]),
   (DomainTagNumber.msg, [x.m, (val o).n2 w.lo w.hi])] ++ w.blinds.map fun b => (DomainTagNumber.ow, [w.au, b])

structure PosOk (w : VWit W U Bool) (g : W × W) (p : Po W) : Prop where
  g0 : g.1 = p.g0 (val o) P Hs w.rho w.e
  g1 : g.2 = p.g1 (val o) P Hs w.rho w.e
  path : (p.leaf (val o) P w.rho w.e).1 = true → AppendTrees.climb (nd o DomainTagNumber.nd) (p.leaf (val o) P w.rho w.e).2 p.path = w.rt
  clr : p.sp = true → p.r = true → w.gr = p.cm (val o) P w.rho
  rng : p.v ≤ P.MAX
  kind : p.isV (val o) P = true → p.sp = false ∧ p.v = 0 ∧ P.ok (P.vt.chk (val o) p.o w.e p.row) = true
structure VOk (x : VPub W U Bool) (w : VWit W U Bool) : Prop where
  link : x.Ap = w.prev.cell (val o) P
  cell : x.A = (w.link (val o) P x).cell (val o) P
  new1 : x.first = true → w.nw = true
  newOk : w.nw = true → w.prev.owed = false
  keep : w.nw = false → w.rho = w.prev.rho
  rho : w.clr (val o) x = true → w.rho = o.H DomainTagNumber.r [w.tr, w.gr]
  clrU : w.cu = true → w.gr = x.u ∧ x.hasU = true
  xe : w.e = x.x
  win : w.e ≤ w.x1
  fee : x.fee ≤ w.cap ∧ w.cap ≤ w.w ∧ w.w ≤ P.MAX
  cmF : x.last = true → x.cmF = cmOf (val o) w.kF x.A (w.w - x.fee)
  pos : ∀ q ∈ x.g.zip w.pos, q.1.1 = true → PosOk o P Hs w q.1.2 q.2
  hist : P.ok (Hs.chk (val o) w.hr w.e (hin o P x w) w.hist) = true
  d : x.don = true → x.d0 = Hs.Nf (val o) (w.dk (val o) P) w.e ∧ x.d1 = Hs.Nf (val o) (w.dk (val o) P) (w.e + 1)
  bd : w.bd = true → x.don = true ∧ w.db ≤ w.e ∧ w.gr = w.dk (val o) P ∧ used (val o) (w.keys (val o) P x) = false
structure SOk (x : SPub W U) (w : SWit W U Bool) : Prop where
  opn : x.A = cellOf (val o) (rkOf (val o) P w.al (w.blinds.map (owOf (val o) w.au))) w.rest
  rng : w.lo ≤ x.k ∧ x.k < w.hi
  met : P.ok (Au.met (val o) w.au (w.msg (val o) P x) w.auth) = true

variable {o P Hs Au}
@[simp] theorem vH : (val o).H = o.H := rfl
@[simp] theorem vHb (b s t xs) : (val o).Hb b s t xs = o.H (if b then s else t) xs := rfl
@[simp] theorem vsel (b x y) : (val o).sel b x y = if b then x else y := rfl
@[simp] theorem vselN (b x y) : (val o).selN b x y = if b then x else y := rfl
@[simp] theorem vcN (x) : (val o).cN x = x := rfl
@[simp] theorem vcB (x) : (val o).cB x = x := rfl
@[simp] theorem vlt (x y) : (val o).lt x y = decide (x < y) := rfl
@[simp] theorem vadd (x y) : (val o).add x y = x + y := rfl
@[simp] theorem vsub (x y) : (val o).sub x y = x - y := rfl
@[simp] theorem vand (x y) : (val o).and x y = (x && y) := rfl
@[simp] theorem vor (x y) : (val o).or x y = (x || y) := rfl
@[simp] theorem vnot (x) : (val o).not x = !x := rfl
@[simp] theorem vtt : (val o).tt = true := rfl
@[simp] theorem vinc (x) : (val o).inc x = x + 1 := rfl
@[simp] theorem vz : (val o).z = zero o := rfl
@[simp] theorem vle (a b : U) : (val o).le a b = decide (a ≤ b) := by simp [Alg.le, ← UInt64.not_lt]
theorem VOk.anc {x w} (h : VOk o P Hs x w) (a : W) : VOk o P Hs { x with anc := a } w :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15⟩
section
variable (on : ∀ c, P.off c = false)
include on
theorem u_on (c x) : u (val o) P c x = x := by simp [u, on]
theorem uN_on (c x) : uN (val o) P c x = x := by simp [uN, on]
theorem V_ok {x w} (h : P.ok (V (val o) P Hs x w) = true) :
    x.anc = ancOf (val o) P w.e w.rt w.hr w.sp ∧ VOk o P Hs x w := by
  simp only [Par.ok, V, List.all_append, Bool.and_eq_true, List.all_flatMap] at h
  obtain ⟨⟨h, hp⟩, hh⟩ := h
  simp only [List.all_cons, List.all_nil, on, Chk.ok, u_on on, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨a1, a10, a2, a3, a4, a5, a6, a7, a8, a9, a12, a13, a14, a15, a16, d0, d1, d2, d3, d4, d7, _⟩ := h
  refine ⟨by simpa using a1, by simpa using a2, by simpa using a3, fun e => by simpa [e] using a4,
    fun e => by simpa [e] using a5, fun e => by simpa [e] using a6, fun e => by simpa [e] using a7,
    fun e => ⟨by simpa [e] using a8, by simpa [e] using a9⟩, Eq.symm (by simpa using a10),
    by simpa using a12, ⟨by simpa using a15, by simpa using a14, by simpa using a13⟩,
    fun e => by simpa [e] using a16, fun q m e => ?_, hh, fun e => ⟨by simpa [e] using d0, by simpa [e] using d1⟩,
    fun e => ⟨by simpa [e] using d2, by simpa [e] using d3, by simpa [e] using d4, by simpa [e] using d7⟩⟩
  have := List.all_eq_true.1 hp q m
  simp only [Pos.cks, List.all_append, List.all_cons, List.all_nil, on, Bool.false_or, Bool.and_eq_true, List.all_map] at this
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, _⟩, b8⟩ := this
  simp only [Chk.ok, climb_val, Pos.clr, e] at b1 b2 b3 b4 b5 b6 b7
  refine ⟨by simpa using b2, by simpa using b3, fun c => by simpa [c] using b4, fun c d => by simpa [c, d] using b5,
    by simpa using b1, fun c => ⟨by simpa [c] using b6, by simpa [c] using b7, List.all_eq_true.2 fun y my => ?_⟩⟩
  have := List.all_eq_true.1 b8 y my
  obtain ⟨n, k⟩ := y
  cases k <;> simpa [Chk.gate, Chk.ok, e, c, on] using this
theorem S_ok {x w} (h : P.ok (S (val o) P Au x w) = true) : SOk o P Au x w := by
  simp only [Par.ok, S, List.all_append, Bool.and_eq_true] at h
  obtain ⟨h, hh⟩ := h
  simp only [List.all_cons, List.all_nil, on, Chk.ok, Bool.false_or, Bool.and_eq_true] at h
  exact ⟨by simpa using h.1, ⟨by simpa using h.2.1, by simpa using h.2.2.1⟩, hh⟩

theorem sp_eq {p : Po W} (h : p.sp = true) (rho : W) : p.y (val o) P rho = o.H DomainTagNumber.pk [p.o, o.H DomainTagNumber.nk [p.x]] ∧
    p.k (val o) P rho = o.H DomainTagNumber.k [p.t, p.y (val o) P rho] ∧ p.psi (val o) P rho = p.f ∧
    p.mkk (val o) P = o.H DomainTagNumber.mk [p.x, p.o, p.t, p.f] := by
  simp [Pos.y, Pos.k, Pos.psi, Pos.mkk, mkOf, kOf, u_on on, h]
theorem out_eq {p : Po W} (h : p.sp = false) (rho : W) : p.y (val o) P rho = o.H DomainTagNumber.pad [rho, p.x] ∧
    p.k (val o) P rho = p.f ∧ p.psi (val o) P rho = o.H DomainTagNumber.pad [rho, p.x] := by
  simp [Pos.y, Pos.k, Pos.psi, u_on on, h]
theorem dk_eq (w : VWit W U Bool) : w.dk (val o) P = o.H DomainTagNumber.dk (dkIn o P w) := by simp [VWit.dk, dkIn, u_on on, uN_on on]
theorem lend_mem {w : VWit W U Bool} {l k} (m : k ∈ l) (s : k.1 = true) (b : w.bd = true → used (val o) l = false) : k ∈ w.lend (val o) P l := by
  cases l with
  | nil => cases m
  | cons a l =>
    rcases List.mem_cons.1 m with rfl | m
    · cases e : w.bd with
      | true => have := b e; simp [used, s] at this
      | false => simp [VWit.lend, on, e]
    · exact .tail _ m
theorem lend_bd {w : VWit W U Bool} {l} (n : 0 < l.length) (b : w.bd = true) : (true, w.dk (val o) P, w.db) ∈ w.lend (val o) P l := by
  cases l with
  | nil => cases n
  | cons a l => simp [VWit.lend, on, b]
omit on in
theorem lend_len {w : VWit W U Bool} {l} : (w.lend (val o) P l).length = l.length := by cases l <;> rfl
/-- a spend or an output -/
theorem real_eq {p : Po W} (h : p.isV (val o) P = false) (rho : W) (e : U) :
    p.a (val o) P rho = o.H (if p.sp then DomainTagNumber.as else DomainTagNumber.ao) [p.z, p.cm (val o) P rho] ∧
    p.key (val o) P e = (p.sp, p.mkk (val o) P, p.b (val o) P) ∧ p.leaf (val o) P rho e = (p.sp, p.cm (val o) P rho) := by
  simp [Pos.a, Pos.key, Pos.leaf, desc, u_on on, on, h]
end

/-- standing hypotheses: clean calls, number words, all checks on -/
structure Cx (o : Ops W) (P : Par) (D : List (Call W)) : Prop where
  nc : NC o.H (zero o) D
  num : NumInj o
  ok : P.Ok
variable {D : List (Call W)} (c : Cx o P D)
include c
theorem Cx.cm {k psi v k' psi' v'} (a : cmC o k psi v ∈ D) (b : cmC o k' psi' v' ∈ D)
    (e : cmOf (val o) k psi v = cmOf (val o) k' psi' v') : k = k' ∧ psi = psi' ∧ v = v' := by
  have := (c.nc.args a b e).2; simp only [List.cons.injEq, and_true] at this
  exact ⟨this.1, this.2.1, c.num.n this.2.2⟩
theorem Cx.tag {t t' y} (a : Tag o D t y) (b : Tag o D t' y) : t = t' :=
  let ⟨_, m, e⟩ := a; let ⟨_, m', e'⟩ := b; (c.nc.args m m' (e.symm.trans e')).1
theorem Cx.nz {t y} (a : Tag o D t y) : y ≠ zero o := let ⟨_, m, e⟩ := a; e ▸ c.nc.ne m
theorem Cx.vt {t y} (a : Tag o D t y) (b : VT o D y) : 128 ≤ t := let ⟨_, l, b⟩ := b; c.tag a b ▸ l
omit c in
theorem VT.mono {D' y} (h : VT o D' y) (s : D' ⊆ D) : VT o D y := let ⟨t, l, x, m, e⟩ := h; ⟨t, l, x, s m, e⟩
theorem Cx.two {t t' a b a' b'} (x : (t, [a, b]) ∈ D) (y : (t', [a', b']) ∈ D) (e : o.H t [a, b] = o.H t' [a', b']) :
    a = a' ∧ b = b' := by simpa using (c.nc.args x y e).2
theorem Cx.link {l l' : Lk W} (a : linkC o P l ⊆ D) (b : linkC o P l' ⊆ D)
    (e : l.cell (val o) P = l'.cell (val o) P) : l = l' := by
  simp only [linkC, List.cons_subset] at a b
  obtain ⟨e1, e2⟩ := c.two a.2.1 b.2.1 e
  simp only [ChainCircuits.Link.rest, u_on c.ok.on, uN_on c.ok.on] at e2
  have := (c.nc.args a.1 b.1 e2).2; simp only [List.cons.injEq, and_true] at this
  obtain ⟨e3, e4, e5⟩ := this
  obtain ⟨e5, e6, e7, _⟩ := c.num.pk e5
  have : l.owed = l'.owed := by revert e6; cases l.owed <;> cases l'.owed <;> simp [val, ofBits]
  cases l; cases l'; simp_all
theorem Cx.anc {e rt hr sp e' rt' hr' sp'} (a : ancC o e rt hr sp ∈ D) (b : ancC o e' rt' hr' sp' ∈ D)
    (q : ancOf (val o) P e rt hr sp = ancOf (val o) P e' rt' hr' sp') : e = e' ∧ rt = rt' ∧ hr = hr' ∧ sp = sp' := by
  simp only [ancOf, uN_on c.ok.on] at q
  have := (c.nc.args a b q).2; simp only [List.cons.injEq, and_true] at this
  exact ⟨c.num.n this.1, this.2⟩
theorem Cx.fee {k w cap k' w' cap'} (a : feeC o k w cap ∈ D) (b : feeC o k' w' cap' ∈ D)
    (q : feeDesc (val o) P k w cap = feeDesc (val o) P k' w' cap') : k = k' ∧ w = w' ∧ cap = cap' := by
  simp only [feeDesc, uN_on c.ok.on, u_on c.ok.on] at q
  exact (c.two a b q).imp_right c.num.n2
theorem Cx.rk {al os al' os'} (a : (DomainTagNumber.rk, al :: os) ∈ D) (b : (DomainTagNumber.rk, al' :: os') ∈ D)
    (q : rkOf (val o) P al os = rkOf (val o) P al' os') : al = al' ∧ os = os' := by
  have : ∀ l : List W, l.map (u (val o) P .i_rk_o) = l := fun l => by simp [funext (u_on (o := o) c.ok.on .i_rk_o)]
  simp only [rkOf, this] at q
  simpa using (c.nc.args a b q).2
variable {p p' : Po W} {r r' : W} (a : posC o P r p ⊆ D) (b : posC o P r' p' ⊆ D)
include a b
theorem Cx.pcm (e : p.cm (val o) P r = p'.cm (val o) P r') :
    p.k (val o) P r = p'.k (val o) P r' ∧ p.psi (val o) P r = p'.psi (val o) P r' ∧ p.v = p'.v :=
  c.cm (a (.head _)) (b (.head _)) e
/-- two spends of one commitment agree in every field of the note and its keys -/
theorem Cx.scm (s : p.sp = true) (s' : p'.sp = true) (e : p.cm (val o) P r = p'.cm (val o) P r') :
    p.x = p'.x ∧ p.o = p'.o ∧ p.t = p'.t ∧ p.f = p'.f ∧ p.v = p'.v := by
  obtain ⟨k, f, v⟩ := c.pcm a b e
  obtain ⟨q2, q3, q4, _⟩ := sp_eq (o := o) c.ok.on s r
  obtain ⟨q2', q3', q4', _⟩ := sp_eq (o := o) c.ok.on s' r'
  simp only [posC, s, s', ite_true, List.cons_subset] at a b
  rw [q3, q3'] at k; rw [q4, q4'] at f
  obtain ⟨t, y⟩ := c.two a.2.2.2.1 b.2.2.2.1 k
  rw [q2, q2'] at y
  obtain ⟨h, q⟩ := c.two a.2.2.1 b.2.2.1 y
  exact ⟨by simpa using (c.nc.args a.2.1 b.2.1 q).2, h, t, f, v⟩
theorem Cx.smk (s : p.sp = true) (s' : p'.sp = true) (e : p.mkk (val o) P = p'.mkk (val o) P) :
    p.x = p'.x ∧ p.o = p'.o ∧ p.t = p'.t ∧ p.f = p'.f := by
  simp only [posC, s, s', ite_true, List.cons_subset] at a b
  simp only [Pos.mkk, mkOf, u_on c.ok.on] at e
  simpa using (c.nc.args a.2.2.2.2.1 b.2.2.2.2.1 e).2
end LedgerRules.Safe
