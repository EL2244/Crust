import LedgerRules.Wallet
import LedgerRules.WireForms
/-! The wallet, executable: address, note, memo, Check, Accept. One word a field; cut b stands for truncation to b bytes.
    off switches a test off, for mutants; numbers come in blocks (from 1 Check, climb and Accept, from 30 the seed word, from 40 the reader). Tags 45-47 and 145-153. -/
namespace LedgerRules.ChainCircuits.SeedWallet
abbrev tlx := 47
abbrev tpin := 46
abbrev tF := 145
abbrev thr := 146
abbrev tfp := 147
abbrev tk := 148
abbrev tsd := 149
abbrev ttx := 150
abbrev tch := 151
abbrev tco := 152
/-- a version: par names it; V labels, t text words, len ciphertext words, life Lam, C places a cell; the KEM on words -/
structure Ver (W : Type) where
  par : W
  (C V t len Lam : Nat)
  v0 : U
  ek : W × W → List W
  ok : List W → Bool
  enc : List W → W → List W × W
  dec : W × W → List W → W
  re : W × W → List W → Bool
  xor : W → W → W
  un : W → Nat
  cut : Nat → W → W
  low : U → W → W            -- the low beta bits, by branch
  top : W → W                -- the top 16 bits of a tag
  join : W → W → W           -- 40 bits, then 24
  flag : W → Bool            -- the index flag of a version word
  sec : W → Bool             -- the lane word names a section
  off : Nat → Bool := fun _ => false
  live : U → Bool := fun _ => true   -- the branch lists this version
structure Str (W : Type) where
  (pk sa mac : W)
  (es ts ek : List W)
  deriving DecidableEq
/-- the tags of a cell; d = none: thin or no payee -/
structure Tg (W : Type) where
  (n o : W)
  d : Option W
  deriving DecidableEq
structure Ent (W : Type) extends Tg W where
  (box part : List W)
  deriving DecidableEq
/-- what a reader may use of cell r of bundle i of block t -/
structure Rw (W : Type) where
  (t i r c : Nat)
  (branch till x fee : U)
  coin : Nat
  (lane A cmF : W)
  prs : List (W × W)
  e : Ent W
  rc : List W
  deriving DecidableEq
/-- a credit; ch = none: a fee note -/
structure Cr (W : Type) where
  nt : Note W
  j : Nat
  fp : W
  text : List W
  ch : Option W
  t : Nat
  deriving DecidableEq
/-- an own entry, read under ovk or a key so found -/
structure Out (W : Type) where
  nt : Note W
  (hr ch : W)
  text : List W
  (t i : Nat)
  deriving DecidableEq
inductive Ev (W : Type)
  | cr (c : Cr W) | sp (t i : Nat) (n : Note W) | out (x : Out W) | own (t i r : Nat) (read : Bool)
  | sec (t i coin : Nat) (lane : W) | hist (t i : Nat) (marked spends : Bool)
  deriving DecidableEq
/-- the evidence for a parent: its note; the own nullifier (index, rcm, psi, epoch); the climb -/
structure Pa (W γ : Type) where
  (psi ht : W)
  v : U
  j : Nat
  (rcm psi' : W)
  e : U
  g : γ
inductive Pay (W γ : Type) | fat (s : Str W) (i : Nat) (text : List W) | thin (pk hr ch : W) (y : Pa W γ) (text : List W)
def Pay.isFat : Pay W γ → Bool | .fat .. => true | _ => false
structure Evd (W β γ : Type) where
  (X z : W)
  b : β
  ys : List (Option (Pay W γ))
/-- the device's side of Base: it opens X; shows g X a b = the block of a wtxid under X with first words a, b -/
structure Bs (W β γ : Type) where
  opn : β → SReq W → W → Bool
  shows : γ → W → W → W → Option Nat
/-- a climb on the ledger with extra leaves -/
structure Cl (W : Type) where
  (c1 c2 : List (W × W) × Path W Bool)   -- two cells under one wtxid
  f : List W                  -- its other fields
  (nw nm nl : U)
  p : Path W Bool             -- to H_head
  (ix ln : W)
  hs : List W                 -- the unit's H_head words
  k : Nat
  q : Path W Bool             -- lx to X
/-- a payee line of cell r -/
structure Line (W : Type) where
  r : Nat
  nt : Note W
  (hr ch : W)
  text : List W
  fat : Bool
  deriving DecidableEq
/-- a block as its header commits it: bodies with stamp words, the other words, the leaf count -/
structure Bk (W : Type) where
  bs : List (Body W × W)
  ms : List W
  nl : Nat

def vch : List Nat → List α → List (List α)
  | [], _ => [] | n :: r, l => l.take n :: vch r (l.drop n)
variable {W β γ : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : Ver W) (B : Bs W β γ)
def Bk.ws (B : Bk W) : List W := B.bs.map fun y => wtxid o P y.1 y.2
def Bk.head (B : Bk W) : W := blkRoot o (B.ws o P) B.ms B.nl
def lxOf (ix ln : W) (hs : List W) : W := o.H tlx (ix :: ln :: hs)
def cellW (l : List (W × W)) : W := o.H DomainTagNumber.wc (l.flatMap fun g => [g.1, g.2])
def pkJ (au vr : W) (j : Nat) : W := (pakV o au vr j).pk o P
def putV (v : U) : W := o.num (v.toNat % 2 ^ 56 : Nat)
def isVoid (n : Note W) : Bool := n.pk == zero o && n.v == 0
def outsOfCell (x : Cell W) : List (Note W) := (x.acts.filter fun a => a.vr.isNone && a.sp == false).map (·.nt)
namespace Ver
def F (role : Nat) (ks : List W) : W := o.H tF (X.par :: o.num role :: ks)
def ik (vr : W) : W := X.F o 0 [vr]
def ovk (vr : W) : W := X.F o 1 [vr]
def chg (vr : W) : W := X.F o 2 [vr]
def dk (ik : W) (j : Nat) : W × W := (X.F o 3 [ik, o.num j], X.F o 4 [ik, o.num j])
def sa (ik : W) (j : Nat) : W := X.F o 5 [ik, o.num j]
def lab (sa : W) (i : Nat) : W := X.cut 8 (X.F o 6 [sa, o.num i])
def labs (sa : W) : List W := (List.range X.V).map (X.lab o sa)
def eK (ik u : W) : W := X.cut 16 (X.F o 7 [ik, u])
def tP (ik u : W) : W := X.cut 7 (X.F o 8 [ik, u])
def strOf (ik : W) (j : Nat) (pk : W) : Str W := let us := X.labs o (X.sa o ik j)
  ⟨pk, X.sa o ik j, X.cut 16 (X.F o 9 [ik, o.num j, pk]), us.map (X.eK o ik), us.map fun u => X.xor (o.num j) (X.tP o ik u), X.ek (X.dk o ik j)⟩
def hrIn (s : Str W) : List W := X.par :: s.sa :: s.mac :: (s.es ++ (s.ts ++ s.ek))
def hr (s : Str W) : W := o.H thr (X.hrIn s)
def fp (pk hr : W) : W := o.H tfp [X.par, pk, hr]
def adr (au vr : W) (j : Nat) : Str W := X.strOf o (X.ik o vr) j (pkJ o P au vr j)
/-- the address shown for index j -/
def shw (au vr : W) (j : Nat) : Option W := if j < 2 ^ 56 then some (X.fp o (pkJ o P au vr j) (X.hr o (X.adr o P au vr j))) else none
def kk (ch psi : W) : W := o.H tk [X.par, ch, psi]
def ht (text : List W) : W := o.H ttx (X.par :: text)
def sdIn (k fp : W) (v : U) (ht : W) : List W := [X.par, if X.off 30 then zero o else k, if X.off 31 then zero o else fp, (val o).n v, ht]
def note (pk fp ch psi : W) (v : U) (ht : W) : Note W := ⟨pk, psi, o.H DomainTagNumber.rcm [o.H tsd (X.sdIn o (X.kk o ch psi) fp v ht), psi], v⟩
def mask (role : Nat) (ks l : List W) : List W := l.mapIdx fun i x => X.xor x (X.F o role (o.num i :: ks))
def getV (x : W) : U := .ofNat (X.un x % 2 ^ 56)
def box (ch : W) (n : Note W) (text : List W) : List W := X.mask o 10 [X.kk o ch n.psi, n.cm o] (putV o n.v :: text)
/-- the place g recomputes -/
def opn (pk fp ch : W) (bx : List W) (g : W × W) : Option (Note W × List W) :=
  match X.mask o 10 [X.kk o ch g.2, g.1] bx with
  | x :: text => let n := X.note o pk fp ch g.2 (X.getV x) (X.ht o text)
    if (X.off 20 || X.v0 ≤ n.v) && (X.off 21 || n.cm o == g.1) then some (n, text) else none
  | [] => none
/-- (dt, w, W) -/
def nonce (branch till : U) (c : Nat) (A : W) (fat : Bool) : W × W × W := ((val o).pk branch (till / 64) (.ofNat (2 * c - 1).log2) (.ofNat fat.toNat), X.low branch A, X.cut 8 A)
/-- roles: 11 o, 12 n, 13 d -/
def tag (role : Nat) (k x : W) (w : W × W × W) : W := X.join (X.cut 5 (X.F o role [k, w.1, w.2.1, x])) (X.cut 3 (X.F o role [k, w.1, w.2.2]))
def oT (vr n : W) (w : W × W × W) : W := X.tag o 11 (X.chg o vr) (X.top n) w
def coin (ovk fp psi : W) : W := o.H tco [X.par, ovk, fp, psi]
def chOf (c : List W × W) : W := o.H tch [X.par, c.2, o.H 153 (X.par :: c.1)]
def blank (chg A : W) : W × List W := (X.cut 8 (X.F o 14 [chg, A]), X.mask o 15 [chg, A] (.replicate (1 + X.t) (zero o)))
def jF (chg z : W) : Nat := 2 ^ 56 + X.un (X.F o 16 [chg, z]) % 2 ^ 128
def feeN (au vr z A : W) (w : U) : Note W := ⟨pkJ o P au vr (X.jF o (X.chg o vr) z), A, X.F o 17 [X.chg o vr, z], w⟩
def rcd (chg A : W) (l : List W) : List W := X.mask o 18 [chg, A] l

/-! Memo: version, types, (n, o), d, record, boxes, parts. -/
def put (rc : List W) (es : List (Ent W)) : List W := [[X.par], es.map (fun e => o.num e.d.isSome.toNat), es.flatMap (fun e => [e.n, e.o]),
  es.flatMap (·.d.toList), rc, es.flatMap (·.box), es.flatMap (·.part)].flatten
def tys (c : Nat) (m : List W) : List Bool := ((m.drop 1).take c).map (· == o.num 1)
def sizes (c : Nat) (m : List W) : List Nat := let f := (tys o c m).count true; [1, c, 2 * c, f, 2, c * (1 + X.t), f * (4 + X.len)]
def seg (c : Nat) (m : List W) (k : Nat) : List W := (vch (X.sizes o c m) m).getD k []
def tg (c : Nat) (m : List W) (r : Nat) : Tg W := let no := (vch (.replicate c 2) (X.seg o c m 2)).getD r []
  ⟨no.getD 0 (zero o), no.getD 1 (zero o), ((vch ((tys o c m).map (·.toNat)) (X.seg o c m 3)).getD r []).head?⟩
def ent (c : Nat) (m : List W) (r : Nat) : Ent W := ⟨X.tg o c m r, (vch (.replicate c (1 + X.t)) (X.seg o c m 5)).getD r [],
  (vch ((tys o c m).map (·.toNat * (4 + X.len))) (X.seg o c m 6)).getD r []⟩
def shape (c : Nat) (m : List W) : Bool := m.head? == some X.par && (X.off 22 || m.length == (X.sizes o c m).sum)
def fit (branch till : U) : Bool := till != 0 && X.live branch
theorem fit_till {X : Ver W} {a b} (h : X.fit a b = true) : b ≠ 0 := bne_iff_ne.1 (Bool.and_eq_true_iff.1 h).1
/-- the bundle has cuts -/
def long (c : Nat) (m : List W) : Bool := m.head?.any X.flag && ((X.sizes o c m).take 4).sum ≤ m.length

/-! Check. -/
def ends (q : SReq W) (lim : Nat) : Bool := q.hd.till != 0 && q.hd.till.toNat ≤ lim || q.cells.any fun x => (x.x1.toNat + 2) * P.E ≤ lim + 1
def paNf (au vr : W) (y : Pa W γ) : W := Hs.Nf (val o) ((pakV o au vr y.j).mkk o P ⟨zero o, y.psi', y.rcm, 0⟩) y.e
def parent (au vr : W) (q : SReq W) (R pk fp ch : W) (y : Pa W γ) : Bool := X.off 9 ||
  (B.shows y.g R ((X.note o pk fp ch y.psi y.v y.ht).cm o) (paNf o P Hs au vr y)).any fun t => X.off 14 || ends P q (t + X.Lam)
/-- pk, hr, ch, text of a payee at psi -/
def Pay.face (vr psi : W) : Pay W γ → W × W × W × List W
  | .fat s _ tx => (s.pk, X.hr o s, X.chOf o (X.enc s.ek (X.coin o (X.ovk o vr) (X.fp o s.pk (X.hr o s)) psi)), tx)
  | .thin pk hr ch _ tx => (pk, hr, ch, tx)
def payE (vr : W) (w : W × W × W) (A : W) (n : Note W) (y : Pay W γ) : Ent W := let f := Pay.face o X vr n.psi y
  match y with
  | .fat s i tx => ⟨⟨X.lab o s.sa i, X.oT o vr (X.lab o s.sa i) w, some (X.tag o 13 (s.es.getD i (zero o)) (zero o) w)⟩, X.box o f.2.2.1 n tx,
      s.ts.getD i (zero o) :: (X.mask o 19 [X.ovk o vr, A] [f.2.2.1] ++ X.mask o 20 [f.2.2.1, A] [s.pk, f.2.1] ++
        (X.enc s.ek (X.coin o (X.ovk o vr) (X.fp o s.pk f.2.1) n.psi)).1)⟩
  | .thin _ _ ch _ tx => ⟨⟨X.tag o 12 ch (zero o) w, X.oT o vr (X.tag o 12 ch (zero o) w) w, none⟩, X.box o ch n tx, []⟩
def payOk (au vr : W) (q : SReq W) (R : W) (n : Note W) (y : Pay W γ) : Bool := let f := Pay.face o X vr n.psi y; let fp := X.fp o f.1 f.2.1
  (X.off 5 || n == X.note o f.1 fp f.2.2.1 n.psi n.v (X.ht o f.2.2.2)) && (X.off 6 || n.pk != zero o) && (X.off 7 || X.v0 ≤ n.v) && f.2.2.2.length == X.t &&
  match y with
  | .fat s i _ => X.ok s.ek && s.es.length == X.V && s.ts.length == X.V && (X.off 8 || i < X.V)
  | .thin pk _ ch y _ => X.parent o P Hs B au vr q R pk fp ch y
/-- entry and line of cell r -/
def cellE (au vr : W) (q : SReq W) (R : W) (a : (Cell W × Option (Pay W γ)) × Nat) : Option (Ent W × List (Line W)) :=
  let A := q.hd.As.getD a.2 (zero o); let w := X.nonce o q.hd.branch q.hd.till q.hd.As.length A
  match a.1.2, (outsOfCell a.1.1).filter (!isVoid o ·) with
  | none, l => let b := X.blank o (X.chg o vr) A; if X.off 4 || l.isEmpty then some (⟨⟨b.1, X.oT o vr b.1 (w false), none⟩, b.2, []⟩, []) else none
  | some y, [n] => let f := Pay.face o X vr n.psi y; let e := X.payE o vr (w y.isFat) A n y
    if X.payOk o P Hs B au vr q R n y then some (e, [⟨a.2, n, f.2.1, f.2.2.1, f.2.2.2, e.d.isSome⟩]) else none
  | _, _ => none
/-- the device's Check -/
def check (au vr : W) (q : SReq W) (ev : Evd W β γ) : Option (List (Line W)) := do
  let n ← q.chg o P
  let es ← (q.cells.zip ev.ys).zipIdx.mapM (X.cellE o P Hs B au vr q ev.X)
  guard (q.lo == 0 && q.cells.length == q.hd.As.length && q.plain && ev.ys.length == q.cells.length && (X.off 1 || B.opn ev.b q ev.X) &&
    (X.off 15 || X.fit q.hd.branch q.hd.till) && (X.off 16 || q.hd.n.toNat == X.C * q.cells.length) && q.cells.all (·.blinds.length == X.C) &&
    (X.off 2 || n == X.feeN o P au vr ev.z n.psi n.v) && (X.off 3 || q.hd.memo == X.put o (X.rcd o (X.chg o vr) n.psi [putV o n.v, ev.z]) (es.map (·.1))))
  pure (es.flatMap (·.2))

/-! Accept. -/
def row (t i : Nat) (b : Body W) (r : Nat) : Rw W := let c := b.As.length
  ⟨t, i, r, c, b.branch, b.till, b.x, b.fee, b.coin, b.lane, b.As.getD r (zero o), b.cmF, (b.pairs.drop (r * X.C)).take X.C, X.ent o c b.memo r, X.seg o c b.memo 4⟩
def rowsB (t i : Nat) (b : Body W) : List (Rw W) :=
  if b.pairs.length == X.C * b.As.length && X.fit b.branch b.till && X.shape o b.As.length b.memo then (List.range b.As.length).map (X.row o t i b) else []
/-- blocks oldest first -/
def rows (ch : List (List (Body W))) : List (Rw W) := ch.zipIdx.flatMap fun B => B.1.zipIdx.flatMap fun y => X.rowsB o B.2 y.2 y.1
def w (ρ : Rw W) : W × W × W := X.nonce o ρ.branch ρ.till ρ.c ρ.A ρ.e.d.isSome
def crs (s : List (Ev W)) : List (Cr W) := s.filterMap fun | .cr c => some c | _ => none
def outs (s : List (Ev W)) : List (Out W) := s.filterMap fun | .out c => some c | _ => none
def dOk (vr : W) (ρ : Rw W) : Bool := ρ.e.d == some (X.tag o 13 (X.eK o (X.ik o vr) ρ.e.n) (zero o) (X.w o ρ))
def nOk (ch : W) (ρ : Rw W) : Bool := ρ.e.d.isNone && ρ.e.n == X.tag o 12 ch (zero o) (X.w o ρ)
def oOk (vr : W) (ρ : Rw W) : Bool := ρ.e.o == X.oT o vr ρ.e.n (X.w o ρ)
def fat (au vr : W) (ρ : Rw W) : List (Cr W) := match ρ.e.part with
  | t :: _ :: a :: b :: ct =>
    let ik := X.ik o vr; let j := X.un (X.xor t (X.tP o ik ρ.e.n)) % 2 ^ 56; let sa := X.sa o ik j
    let ch := X.chOf o (ct, X.dec (X.dk o ik j) ct); let y := X.mask o 20 [ch, ρ.A] [a, b]; let pk := y.getD 0 a; let hr := y.getD 1 b
    if X.dOk o vr ρ && (X.labs o sa).contains ρ.e.n && X.re (X.dk o ik j) ct && (X.off 23 || hr == X.hr o (X.strOf o ik j pk)) && (X.off 24 || pk == pkJ o P au vr j) then
      (ρ.prs.filterMap (X.opn o pk (X.fp o pk hr) ch ρ.e.box)).map fun n => ⟨n.1, j, X.fp o pk hr, n.2, some ch, ρ.t⟩ else []
  | _ => []
/-- the keys listed at height t -/
def listed (s : List (Ev W)) (t : Nat) : List (Cr W × W) := (crs s).filterMap fun c => if (X.off 25 || c.t < t) && t ≤ c.t + X.Lam then c.ch.map (c, ·) else none
def thin (s : List (Ev W)) (ρ : Rw W) : List (Cr W) := (((X.listed s ρ.t).filter (X.nOk o ·.2 ρ)).flatMap fun c =>
  (ρ.prs.filterMap (X.opn o c.1.nt.pk c.1.fp c.2 ρ.e.box)).map fun n => ⟨n.1, c.1.j, c.1.fp, n.2, some c.2, ρ.t⟩).eraseDups
def spent (au vr : W) (s : List (Ev W)) (ρ : Rw W) : List (Cr W) :=
  (crs s).filter fun c => c.t < ρ.t && (ρ.prs.map (·.1)).contains (Hs.Nf (val o) ((pakV o au vr c.j).mkk o P c.nt) ρ.x)
/-- (pk, hr, ch) to try on an own cell -/
def tries (vr : W) (s : List (Ev W)) (ρ : Rw W) : List (W × W × W) := match ρ.e.part with
  | _ :: k :: a :: b :: _ => let ch := (X.mask o 19 [X.ovk o vr, ρ.A] [k]).getD 0 k; let y := X.mask o 20 [ch, ρ.A] [a, b]; [(y.getD 0 a, y.getD 1 b, ch)]
  | _ => ((outs s).filter fun x => x.t < ρ.t && X.nOk o x.ch ρ).map fun x => (x.nt.pk, x.hr, x.ch)
def reads (vr : W) (s : List (Ev W)) (ρ : Rw W) : List (Out W) := ((X.tries o vr s ρ).flatMap fun k =>
  (ρ.prs.filterMap (X.opn o k.1 (X.fp o k.1 k.2.1) k.2.2 ρ.e.box)).map fun n => ⟨n.1, k.2.1, k.2.2, n.2, ρ.t, ρ.i⟩).eraseDups
def hasSec (ρ : Rw W) : Bool := ρ.coin != 0 || X.sec ρ.lane
def spends (s : List (Ev W)) (t i : Nat) : Bool := s.any fun | .sp a b _ => a == t && b == i | _ => false
def own1 (au vr : W) (s : List (Ev W)) (ρ : Rw W) : List (Ev W) := let rd := X.reads o vr s ρ
  (spent o P Hs au vr s ρ).map (.sp ρ.t ρ.i ·.nt) ++ rd.map .out ++
  [.own ρ.t ρ.i ρ.r (!rd.isEmpty || ρ.e.d.isNone && ρ.e.n == (X.blank o (X.chg o vr) ρ.A).1)]
def feeCr (au vr : W) (ρ : Rw W) : List (Cr W) := match X.rcd o (X.chg o vr) ρ.A ρ.rc with
  | [v, z] => let n := atFee (X.feeN o P au vr z ρ.A (X.getV v)) ρ.fee.toNat
    if ρ.r + 1 == ρ.c && (X.off 26 || n.cm o == ρ.cmF) then [⟨n, X.jF o (X.chg o vr) z, zero o, [], none, ρ.t⟩] else []
  | _ => []
def own (au vr : W) (s : List (Ev W)) (ρ : Rw W) : List (Ev W) := let a := X.own1 o P Hs au vr s ρ; let sp := spends (s ++ a) ρ.t ρ.i
  a ++ (X.feeCr o P au vr ρ).flatMap fun c => [.cr c, .sec ρ.t ρ.i ρ.coin ρ.lane,
    .hist ρ.t ρ.i (X.hasSec ρ || !(List.range ρ.c).all (fun r => (s ++ a).contains (.own ρ.t ρ.i r true)) || !sp) sp]
def evs (au vr : W) (s : List (Ev W)) (ρ : Rw W) : List (Ev W) :=
  (X.fat o P au vr ρ ++ X.thin o s ρ).map .cr ++ if X.oOk o vr ρ then X.own o P Hs au vr s ρ else []
def run (au vr : W) (s : List (Ev W)) (l : List (Rw W)) : List (Ev W) := l.foldl (fun s ρ => s ++ X.evs o P Hs au vr s ρ) s
/-- Rec(keys, C), as a log -/
def Rec (au vr : W) (ch : List (List (Body W))) : List (Ev W) := X.run o P Hs au vr [] (X.rows o ch)
def parents (s : List (Ev W)) : List (Out W) := (outs s).filter fun x => s.contains (.hist x.t x.i true true) || s.contains (.hist x.t x.i false true)
end Ver
def Cl.rt (c : List (W × W) × Path W Bool) : W := (val o).climb DomainTagNumber.wt (cellW o c.1) c.2
/-- the climb on the ledger with extra leaves: cells, wtxid, H_head, lx, X; u blocks a unit -/
def showsX (off : Nat → Bool) (u : Nat) (y : Cl W) (R a b : W) : Option Nat :=
  if (off 17 || (y.c1.1.map (·.1)).contains a) && (off 10 || (y.c2.1.map (·.1)).contains b) && (off 11 || Cl.rt o y.c2 == Cl.rt o y.c1) &&
    (off 12 || y.hs[y.k]?.any fun h => blkHas o h y.nw.toNat y.nm.toNat y.nl.toNat (o.H DomainTagNumber.wtx (y.f ++ [Cl.rt o y.c1])) y.p) &&
    (off 13 || y.q.length == P.dI + P.dH && (val o).climb DomainTagNumber.nd (lxOf o y.ix y.ln y.hs) y.q == R)
  then some (ofBits ((y.q.drop P.dI).map (·.1)) + 1 + y.k - u) else none
/-- floor test: X != 0 and rho of every cell opens, evidence (tau', g) a cell -/
def opnF (e : List (W × W)) (q : SReq W) (R : W) : Bool := R != zero o && e.length == q.cells.length &&
  (q.cells.zip e).all fun y => y.1.rho == o.H DomainTagNumber.r [o.H 144 [y.2.1, R], y.2.2]
/-- pin word, carried by the signed lane word: lane digest, flags, anchor; opnP tests it on (lane digest, flags, epoch, hr, sp) -/
def pinW (l f a : W) : W := o.H tpin [l, f, a]
def opnP (e : W × W × U × W × W) (q : SReq W) (R : W) : Bool := R != zero o && q.hd.lane == pinW o e.1 e.2.1 (ancOf (val o) P e.2.2.1 R e.2.2.2.1 e.2.2.2.2)
end LedgerRules.ChainCircuits.SeedWallet
