import LedgerRules.DefaultMemo
/-! The model of the payment format FL. It is the eight-key memo (PS) with a tag in the top eight bytes of each entry's box word, a mark in word 0, and kinds of account. -/
namespace LedgerRules.ChainCircuits
/-- X: the PS instance (par, keys, entry; its g is read by par alone); kn: the branch row (0: version not live; else kinds below it are); q: keys of a kind; shp: (cells, words) that kinds above 0 take; ix: Index files as kind ix reads;
    nu: the nonce of (branch, A, a); tag: of a key on a nonce (true: the mark); pd: the pad of k_1 on (branch, A, a) -/
structure FL (W : Type) where
  X : PS W
  kn : U → Nat
  q : Nat → Nat
  shp : Nat → Nat → Bool
  ix : Nat
  nu : U → W → Nat → Nat
  tag : Bool → W → Nat → Nat
  pd : W → U → W → Nat → Nat
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (F : FL W)
namespace FL
open PS
def kind (j : Nat) : Nat := j / 2 ^ 117 % 8
/-- the kind is hashed into the seed -/
def seedK (kd : Nat) (sd : W) : W := if kd == 0 || P.off (.slot 191) then sd else o.H 253 [sd, o.num kd]
abbrev ik (vr : W) : W := F.X.key o vr 0 0
abbrev ovk (vr : W) : W := F.X.key o vr 1 0
def scope (kd : Nat) (ik : W) (j : Nat) : Nat := F.X.un (F.X.key o ik 5 j) % F.q kd
def adr (kd : Nat) (au vr : W) (j : Nat) : Adr W := let ik := F.ik o vr; let pk := (pakV o au vr j).pk o P
  ⟨j, pk, F.X.tau o ik j pk :: F.X.ek (F.X.dk o ik (F.scope o kd ik j))⟩
def issue (kd : Nat) (ik z : W) : Nat := F.X.issue o ik z % 2 ^ 117 + 2 ^ 117 * kd + 2 ^ 120 * F.X.ver
/-- tag keys: of a KEM key; k_0 (mark), k_1 (pads) -/
def tk (ek : List W) : W := o.H 251 [F.X.par o, o.H DomainTagNumber.se ek]
def k0 (vr : W) : W := F.X.key o (F.X.key o vr 2 0) 11 0
def k1 (vr : W) : W := F.X.key o (F.X.key o vr 2 0) (if P.off (.slot 192) then 11 else 12) 0
def nuA (h : Hd W) (a : Nat) : Nat := F.nu h.branch (h.As.getLast?.getD (zero o)) a
def tg (f : Bool) (k : W) (h : Hd W) (a : Nat) : Nat := F.tag f k (F.nuA o h a) % 2 ^ 64
def pt (vr : W) (h : Hd W) (a : Nat) : Nat := F.pd (F.k1 o P vr) h.branch (h.As.getLast?.getD (zero o)) a % 2 ^ 64
def mk0 (kd : Nat) (vr : W) (h : Hd W) : Nat := if kd = 0 then F.pt o P vr h h.As.length else F.tg o true (F.k0 o vr) h 0
/-- the box word: v 51 | p 13 | j 128 under the pad, then the tag in clear -/
def bp (r : W) (e : List W) : W := pad o 3 0 [r, o.H DomainTagNumber.sc (F.X.ct e)]
def top (e : List W) : Nat := F.X.un (e.getD 5 (zero o)) / 2 ^ 192
def setB (e : List W) (x t : Nat) : List W := e.set 5 (o.num (x % 2 ^ 192 + 2 ^ 192 * t : Nat))
def entry (vr : W) (h : Hd W) (y : Payee W) (n : Note W) (p a : Nat) : List W := let e := F.X.entry o (F.ovk o vr) y n p
  setB o e ((n.v.toNat + 2 ^ 51 * p + 2 ^ 64 * y.a.j) ^^^ F.X.un (F.bp o y.r e))
    (if y.own || kind y.a.j == 0 then F.pt o P vr h a else F.tg o false (F.tk o y.a.ek.tail) h a)
/-- PS's entry, under r -/
def unbox (r : W) (e : List W) : List W := let x := (F.X.un (e.getD 5 (zero o)) ^^^ F.X.un (F.bp o r e)) % 2 ^ 192
  e.set 5 (F.X.xor (pack o (.ofNat (x % 2 ^ 51)) (x / 2 ^ 64) (x / 2 ^ 51 % 2 ^ 13)) (F.bp o r e))
def w0 (m : Nat) : W := o.num (F.X.ver + 2 ^ 64 * m + 2 ^ 128 * F.X.t + 2 ^ 192 * F.X.len : Nat)
def mark (h : Hd W) : Nat := F.X.un (h.memo.headD (zero o)) / 2 ^ 64 % 2 ^ 64
/-- PS's memo: par for word 0, if its other limbs are the version's -/
def sH (h : Hd W) : Hd W := { h with memo := if h.memo.head? = some (F.w0 o (F.mark o h)) then F.X.par o :: h.memo.tail else [] }
def sB (b : Body W) : Body W := { b with toHd := F.sH o b.toHd }
/-- kind 0 reads each whole entry; the others a < c, of a live version and shape -/
def ents (kd : Nat) (h : Hd W) : List (List W × Nat) := ((F.X.parse o (F.sH o h).memo).toList.flatMap (·.2)).zipIdx.filter fun e => kd == 0 || P.off (.slot 189) ||
  F.kn h.branch != 0 && e.2 < h.As.length && F.shp h.As.length h.memo.length
/-- PS's readers, on the tagged box -/
def opn (prs : List (W × W)) (r : W) (e : List W) := F.X.opn o P prs r (F.unbox o r e)
def fin (ik : W) (pkOf : Nat → W → Option W) (prs : List (W × W)) (e : List W) (k : W) (ek : List W) (j : Nat) : Option (Got W) := do
  let X := F.X; let g ← prs[X.plc o k e]?; let u := X.pkIn o k g.1 e; let pk ← (pkOf j u).filter (P.off (.slot 107) || · == u); let h := hr o (X.tau o ik j pk :: ek) pk
  F.opn o P prs (X.rOf o k g.1 e) e fun j' cm => if P.off (.slot 98) || j' == j && cm == g.1 then some (pk, h) else none
def recv (kd : Nat) (ik : W) (pkOf : Nat → W → Option W) (b : Body W) (e : List W × Nat) (i : Nat) : Option (Got W) := do
  let X := F.X; let s := X.dk o ik i; let ek := X.ek s
  guard (kd == 0 || P.off (.slot 199) || F.top o e.1 == F.tg o false (F.tk o ek) b.toHd e.2)
  let k := pad o 5 0 [X.dec s (X.ct e.1), o.H DomainTagNumber.se ek, o.H DomainTagNumber.sc (X.ct e.1)]; let j := X.half o k 0 (X.un (e.1.headD k) % 2 ^ 128)
  guard ((P.off (.slot 96) || F.scope o kd ik j == i) && (P.off (.slot 99) || X.has j) && (P.off (.slot 109) || X.re s (X.ct e.1)) && (P.off (.slot 200) || kind j == kd))
  F.fin o P ik pkOf b.pairs e.1 k ek j
def out (ovk : W) (prs : List (W × W)) (e : List W) : Option (Got W) := do
  let X := F.X; let g ← prs[X.plc o (X.xor (e.getD 2 ovk) (pad o 1 0 [ovk, o.H DomainTagNumber.sc (X.ct e)])) e]?; let t := X.told o ovk g.1 e
  F.opn o P prs t.1 e fun _ cm => if P.off (.slot 98) || cm == g.1 then some t.2 else none
def reads (kd : Nat) (ik : W) (pkOf : Nat → W → Option W) (b : Body W) (e : List W × Nat) : List (Got W) := (List.range (F.q kd)).filterMap (F.recv o P kd ik pkOf b e)
def incoming (kd : Nat) (ik : W) (pkOf : Nat → W → Option W) (b : Body W) : List (Got W) := (F.ents o P kd b.toHd).flatMap (F.reads o P kd ik pkOf b)
def pkJ (au vr : W) (j : Nat) (_ : W) : Option W := some ((pakV o au vr j).pk o P)
variable (kd : Nat) (au vr : W)
def sent (b : Body W) : List (Got W) := (F.ents o P kd b.toHd).filterMap (F.out o P (F.ovk o vr) b.pairs ·.1)
/-- own payees, change, fee note -/
def own (b : Body W) : List (Got W) :=
  (F.sent o P kd vr b).filter (fun y => P.off (.slot 94) || F.X.inner y.j && y.nt.pk == (pakV o au vr y.j).pk o P) ++ F.X.change o P au vr (F.sB o b)
/-- the mark is listed with entry 0, and the record opens on the change commitment -/
def marked (b : Body W) : Bool := !(F.ents o P 1 b.toHd).isEmpty && F.mark o b.toHd == F.tg o true (F.k0 o vr) b.toHd 0 &&
  (P.off (.slot 188) || (F.X.mine o P au vr (F.sH o b.toHd)).any fun m => (atFee m.2.1 b.fee.toNat).cm o == b.cmF)
/-- ALL readers: above kind 0, record and Sent are tried on marked bodies only -/
def scan (b : Body W) : List (Got W) := (F.incoming o P kd (F.ik o vr) (pkJ o P au vr) b ++
  if kd == 0 || P.off (.slot 201) || F.marked o P au vr b then F.own o P kd au vr b else []).eraseDups
def cks (l : List (Nat × Bool)) : Bool := l.all fun c => P.off (.slot c.1) || c.2
def pays (h : Hd W) (x : Note W × Nat) (y : Payee W) (e : List W × Nat) : Bool := e.1 == F.entry o P vr h y x.1 x.2 e.2
def line (ys : List (Payee W)) (h : Hd W) (x : Note W × Nat) : Option (Shown W) := do
  let X := F.X; let y ← ys.find? fun y => P.off (.slot 89) || X.fits o x.1 y
  guard (cks P [(87, (if y.own then X.inner y.a.j else X.has y.a.j) && y.text.length == X.t && y.a.ek.length == X.len + 1), (88, X.ok y.a.ek.tail),
    (90, (F.ents o P (kd + if y.own then 0 else kind y.a.j) h).any (F.pays o P vr h x y)), (91, !y.own || y.a.pk == (pakV o au vr y.a.j).pk o P),
    (194, x.1.v.toNat < 2 ^ 51 && x.2 < 2 ^ 13), (197, y.own || kind y.a.j < F.kn h.branch)])
  pure ⟨X.fp o y.a, o.H DomainTagNumber.stx y.text, !y.own, y.own⟩
/-- the place that an entry names under ovk -/
def pl (e : List W) : Nat := F.X.plc o (F.X.xor (e.getD 2 (F.ovk o vr)) (pad o 1 0 [F.ovk o vr, o.H DomainTagNumber.sc (F.X.ct e)])) e
def padded (h : Hd W) (e : List W × Nat) : Bool := h.As.length ≤ e.2 || F.top o e.1 == F.pt o P vr h e.2
/-- all c tags: the pad, or the entry of the payee of a line shown, one entry an output -/
def tagsOk (ys : List (Payee W)) (q : SReq W) : Bool := let ts := (F.ents o P 0 q.hd).filter (!F.padded o P vr q.hd ·)
  ts.all fun e => (q.outsAt P).any (fun x => !F.X.isMine o P au vr (F.sH o q.hd) x.1 && !Vs.void o P x.1 && (ys.find? (F.X.fits o x.1)).any (F.pays o P vr q.hd x · e)) &&
    ts.countP (F.pl o vr ·.1 == F.pl o vr e.1) ≤ (q.outsAt P).countP (·.2 == F.pl o vr e.1)
/-- The device's check for an account of kind kd. Only a range of kind 0 may lack the fee note; it leaves word 0 and others' entries free. -/
def chk (ys : List (Payee W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let fr := (q.chg o P).isNone
  guard (q.plain && cks P [(92, (q.chg o P).all fun n => (F.X.mine o P au vr (F.sH o q.hd)).any (·.2.1 == n)), (193, !(F.ents o P kd q.hd).isEmpty), (190, kd == 0 || !fr),
    (195, fr || F.mark o q.hd == F.mk0 o P kd vr q.hd), (196, fr || F.tagsOk o P au vr ys q)] && cks P [(187, kd < F.kn q.hd.branch)])
  let ls ← (q.outsAt P).mapM fun x => if F.X.isMine o P au vr (F.sH o q.hd) x.1 then some (kept o) else
    if Vs.void o P x.1 then some (Vs.blank o) else F.line o P kd au vr ys q.hd x
  pure (ls ++ (q.chg o P).toList.map fun _ => kept o)
def shw (A : Tab W) (d : Nat) (sd : W) (c : Card W) (en : W) (j : Nat) : Option (Adr W × W) := let a := F.adr o P kd (c.avk o d sd) (c.view o sd) j
  if c.ok o P d sd en && cks P [(93, F.X.has j), (198, kind j == kd), (187, kd < F.kn P.branch)] && DefaultFormat.lim o P A c then some (a, F.X.fp o a) else none
/-- the default memo's press and pages, on a check ck -/
def press (A : Tab W) (ck : W → W → SReq W → Option (List (Shown W))) (d : Nat) (sd : W) (R : Reads W) (ys : List (Payee W)) (c : Card W) (en : W) (ln : Option Nat)
    (own : Bool) (q : SReq W) (x : Option R.Sec) := do
  guard (DefaultFormat.lim o P A c)
  let r ← pressL o P d sd R ck c en ln own q x
  let ps ← (r.1.1.1.outs.zip r.1.1.2.1).mapM (DefaultFormat.page o P ys)
  pure (r, Page.acct (c.avk o d sd) c.label c.t.toNat c.n :: ps.flatten ++ r.1.1.1.chg.toList.map fun n : Note W => Page.own (n.v - UInt64.ofNat r.1.1.1.cap) (c.own o P ln q))
/-- the memo with an entry a cell, and Build: order by digest, then tags by place -/
def memo (j : Nat) (v : U) (co : Nat → Nat → W) (ys : List (Payee W)) (q : SReq W) : Option (List W) := do
  let c ← q.chg o P
  let es := (q.outsAt P).filterMap fun x => (ys.find? (F.X.fits o x.1)).map (F.entry o P vr q.hd · x.1 x.2)
  let es := es ++ (List.range (q.cells.length - es.length)).map fun i a => let e := F.X.filler fun k => o.H DomainTagNumber.sco [co i k, c.psi]
    setB o e (F.X.un (e.getD 5 (zero o))) (F.pt o P vr q.hd a)
  pure (F.w0 o (F.mk0 o P kd vr q.hd) :: F.X.ownRec o vr c.psi c.rcm c.v j v ++ ((es.foldr (insBy o fun e => o.H DomainTagNumber.sc (F.X.ct (e 0))) []).mapIdx fun a e => e a).flatten)
def build (low : W → U) (live : W → Bool) (au vr : W) (x : Nat) (r : Ask W) : Option (Plan W × List (Payee W)) := do
  let (ck, j, ys, q) ← Vs.req o P (.inl F.X) au vr x r
  let p ← ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q r.z [] r.lane
  let m ← F.memo o P kd vr j r.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q
  guard (m.length ≤ 32768 && Vs.shape P (.inl F.X) (p.withMemo m).q.hd && (F.chk o P kd ys au vr (p.withMemo m).q).isSome)
  pure (p.withMemo m, ys)
/-- (height, body), oldest first -/
def rows : List (Blk W) → List (Nat × Body W)
  | [] => [] | b :: r => rows r ++ b.flatten.map fun y => (r.length, y.1)
/-- The wallet on blocks; m: the version of mints -/
def found (m : PS W) (bs : List (Nat × Body W)) (ms : List (Nat × Nat × W × U)) : List (Got W) := bs.flatMap (F.scan o P kd au vr ·.2) ++ ms.filterMap (m.minted o P au vr)
def credit (m : PS W) (a : Arch W Z) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U)) : List (Note W) :=
  (((F.found o P kd au vr m (rows ch) ms).filter fun y => accept o P Hs a (pakV o au vr y.j) y.nt).map (·.nt)).eraseDups
end FL
/-- the byte instance, under a memo version number of its own; E: the cipher of payees' tags; marks and pads use the ledger's hash -/
def flBytes (o : Ops W4) (K : PS W4) (E : W4 → Nat → Nat) : FL W4 :=
  ⟨{ ps1 K with ver := 9 }, fun _ => 2, (if · = 0 then 8 else 4096), fun c n => c ≤ 32 && n == 3 + 57 * c, 1,
    fun b A a => (o.H 252 [A, o.num a]).toNat % 2 ^ 64 + 2 ^ 64 * b.toNat, fun f k n => if f then (o.H 254 [k, o.num n]).toNat else E k n,
    fun k _ A a => (o.H 254 [k, A, o.num a]).toNat⟩
end LedgerRules.ChainCircuits
