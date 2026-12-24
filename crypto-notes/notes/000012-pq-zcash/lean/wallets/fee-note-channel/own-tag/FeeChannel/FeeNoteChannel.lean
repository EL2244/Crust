import LedgerRules.StaticMemo
/-! The fee note as the channel. A payment protocol for the recursive design with no virtual action; KEM, xor, keys and pads are those of the eight-key memo.
    Tags 251-255; checks are slots 103-122 (device 103-115, 119, 122; readers 116-118, 120, 121). Short fields are numbers, masked by xor. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev fl := 251   -- blind of a link
abbrev fword := 252   -- words under a key: (key, role, ..)
abbrev fr := 253   -- rcm of a payment
abbrev fh := 254   -- dg
abbrev ff := 255   -- fp
end DomainTagNumber
/-- (wd, text), masked or not -/
abbrev Box (W : Type) := Nat × List W
structure Fat (W : Type) where
  (tau j p p' : Nat)
  (om u : W)
  ov : List W
  bx : Box W
  y : List W
  deriving DecidableEq
/-- thin slot (p, bx), own record (rc, rest), entries -/
structure Memo (W : Type) where
  p : Nat
  bx : Box W
  rc : Nat
  rest : W
  fat : List (Fat W)
  deriving DecidableEq
/-- q: the number of classes of the account with this ik (one value for SHOW and all copies); prs is THE parser of Check, Index and readers -/
structure FeePay (W : Type) extends PS W where
  q : W → Nat
  prf : W → Nat → Nat      -- the tag function (AES-256 or keyed BLAKE3); safety uses no property of it
  prs : Hd W → Option (Memo W)
  mv : PS W                -- the version under which mints are read
structure AdF (W : Type) where
  j : Nat
  (pk tagKey : W)
  ek : List W
  deriving DecidableEq
structure Lnk (W : Type) where
  (pk dg K h : W)
  deriving DecidableEq
/-- evidence for a baton: cm and x of the last payment, the opening of psi -/
structure Ev (W : Type) where
  cm : W
  x : Nat
  (al bl : W)
  os : List W
  rest : W
  deriving DecidableEq
/-- a payee as the device gets it: a full address (fat), or a short one with evidence (thin) -/
structure PyF (W : Type) where
  (pk dg : W)
  bx : Box W
  how : AdF W ⊕ Ev W
  deriving DecidableEq
/-- a payment as made or read; j: the payee's index -/
structure GoF (W : Type) where
  l : Lnk W
  psi : W
  bx : Box W
  j : Nat
  fat : Bool
  deriving DecidableEq
def GoF.v (g : GoF W) : U := .ofNat (g.bx.1 % 2 ^ 56)
def GoF.x (g : GoF W) : Nat := g.bx.1 / 2 ^ 56 % 2 ^ 24
/-- a virtual entry (the own tag, no fields) shares the nonce of entry 1 -/
def Fat.nix (e : Fat W) (r : Nat) : Nat := if e.ov.isEmpty then 1 else r
/-- the tests read x = 2^24 - 1 as no end -/
def endE (x : Nat) : Nat := if x = 2 ^ 24 - 1 then 2 ^ 64 else x
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W)
def Hd.A (h : Hd W) : W := h.As.getD (h.As.length - 1) (zero o)
def Body.at (b : Body W) (p : Nat) : Option (W × W) := b.pairs[if p < b.n.toNat then p else 0]?
/-- the note spent at place 0 -/
def SReq.first (q : SReq W) : Option (Note W) := ((q.cells.head?.bind (·.acts.head?)).filter fun a => q.lo == 0 && a.vr.isNone && a.sp).map (·.nt)
/-- the words that a body at a height files (one-word rule) -/
def filed (b : Nat × Body W) : List W := b.2.pairs.map fun g => if b.2.x.toNat = b.1 / P.E then g.1 else g.2
/-- (height, body), oldest first -/
def rows : List (Blk W) → List (Nat × Body W)
  | [] => [] | b :: r => rows r ++ b.flatten.map fun y => (r.length, y.1)
namespace FeePay
open PS (pad)
def F (k : W) (role : Nat) (xs : List W) : W := o.H DomainTagNumber.fword (k :: o.num role :: xs)
def cut (n : Nat) (x : W) : Nat := X.un x % 256 ^ n
def ik (vr : W) := X.key o vr 0 0
def ovk (vr : W) := X.key o vr 1 0
def ck (vr : W) := X.key o vr 2 0
def nk (vr : W) := X.key o vr 9 0
def cls (ik : W) (j : Nat) : Nat := X.un (X.key o ik 5 (j + 2 ^ 128 * X.q ik)) % X.q ik
def tagKey (ik : W) (i : Nat) : W := X.key o ik 6 i
/-- keys of address j; ivk = (au, H_nk nk, ik) gives pk -/
def pub (au vr : W) (j : Nat) : PK W := ⟨au, X.key o (X.ik o vr) 7 j, X.nk o vr, key o vr 3 0⟩
def adr (ik pk : W) (j : Nat) : AdF W := ⟨j, pk, X.tagKey o ik (X.cls o ik j), X.ek (X.dk o ik j)⟩
def dg (a : AdF W) : W := o.H DomainTagNumber.fh [o.num a.j, a.tagKey, o.H DomainTagNumber.se a.ek]
def fp (pk dg : W) : W := o.H DomainTagNumber.ff [X.par o, pk, dg]
def chi (ovk fp : W) : W := F o ovk 1 [fp]
def bl (vr fp : W) : W := o.H DomainTagNumber.fl [X.ck o vr, fp]
def lnk (au vr pk dg : W) : Lnk W := let f := X.fp o pk dg
  ⟨pk, dg, F o (chi o (X.ovk o vr) f) 2 [f], owOf (val o) au (X.bl o vr f)⟩
def kn (l : Lnk W) (psi : W) : W := F o l.K 3 [psi]
def note (g : GoF W) : Note W := ⟨g.l.pk, g.psi, o.H DomainTagNumber.fr [kn o g.l g.psi, X.fp o g.l.pk g.l.dg, o.num g.bx.1, o.H DomainTagNumber.stx g.bx.2], g.v⟩
def cm (g : GoF W) : W := (X.note o g).cm o
def shut (k cm : W) (e : Box W) : Box W := (e.1 ^^^ X.cut 10 (pad o 0 0 [k, cm]), X.mask o 1 [k, cm] e.2)
def box (g : GoF W) : Box W := X.shut o (kn o g.l g.psi) (X.cm o g) g.bx
def read (l : Lnk W) (j : Nat) (fat : Bool) (e : Box W) (p : W × W) : Option (GoF W) :=
  (some ⟨l, p.2, X.shut o (kn o l p.2) p.1 e, j, fat⟩).filter fun g => P.off (.slot 116) || X.cm o g == p.1
/-- the nullifier key of the baton of (K, h, cm, x), from K, cm and x -/
def nkB (l : Lnk W) (cm : W) (x : Nat) : W := F o l.K 4 [cm, o.num x]
def bat (l : Lnk W) (cm : W) (x : Nat) (A : W) (w : U) : Note W := ⟨o.H DomainTagNumber.pk [l.h, o.H DomainTagNumber.nk [nkB o l cm x]], A, F o l.K 5 [cm, o.num x], w⟩
def N (h : Hd W) (r : Nat) : W := F o (h.A o) 6 [o.num r]
def tag (k : W) (nu : Nat) : Nat := X.prf (F o k 7 []) nu % 2 ^ 64
def hide (n role : Nat) (k s : W) (p : Nat) : Nat := p ^^^ X.cut n (pad o role 0 [k, s])
/-- entry with nonce s, for the note of g at place p -/
def fatE (ovk s : W) (a : AdF W) (g : GoF W) (p : Nat) : Fat W :=
  let f := X.fp o g.l.pk g.l.dg; let cm := X.cm o g; let c := X.enc a.ek (o.H DomainTagNumber.sm [ovk, f, cm])
  ⟨X.tag o a.tagKey (X.cut 8 s), X.hide o 16 2 a.tagKey s a.j, X.hide o 2 6 c.2 s p, X.hide o 2 2 ovk s p, X.xor g.l.h (pad o 4 0 [g.l.K, cm]),
    X.xor (chi o ovk f) (pad o 3 0 [cm, c.2, o.H DomainTagNumber.sc c.1]), X.mask o 5 [ovk, cm] [g.l.pk, g.l.dg], X.box o g, c.1⟩
def opn (pk dg x : W) (j : Nat) (e : Fat W) (g : W × W) : Option (GoF W) := let K := F o x 2 [X.fp o pk dg]
  X.read o P ⟨pk, dg, K, X.xor e.om (pad o 4 0 [K, g.1])⟩ j true e.bx g
/-- one trial, class i; pkOf j = the payment key of index j -/
def recv (ik : W) (pkOf : Nat → W) (b : Body W) (e : Fat W × W) (i : Nat) : Option (GoF W) := do
  let j := X.hide o 16 2 (X.tagKey o ik i) e.2 e.1.j; let a := X.adr o ik (pkOf j) j
  guard ((P.off (.slot 117) || e.1.tau == X.tag o (X.tagKey o ik i) (X.cut 8 e.2)) && (P.off (.slot 118) || X.cls o ik j == i))
  let mu := X.dec (X.dk o ik j) e.1.y; let g ← b.at (X.hide o 2 6 mu e.2 e.1.p)
  X.opn o P a.pk (dg o a) (X.xor e.1.u (pad o 3 0 [g.1, mu, o.H DomainTagNumber.sc e.1.y])) j e.1 g
def out (ovk : W) (b : Body W) (e : Fat W × W) : Option (GoF W) := do
  let g ← b.at (X.hide o 2 2 ovk e.2 e.1.p'); let l := X.mask o 5 [ovk, g.1] e.1.ov; let a := l.getD 0 ovk; let d := l.getD 1 ovk
  X.opn o P a d (chi o ovk (X.fp o a d)) 0 e.1 g
/-- filed entries with their nonces -/
def ents (h : Hd W) : List (Fat W × W) := (X.prs h).toList.flatMap fun m => (m.fat.zipIdx 1).map fun e => (e.1, N o h (e.1.nix e.2))
def marked (k : W) (h : Hd W) : Bool := (X.ents o h).any fun e => e.1.tau == X.tag o k (X.cut 8 e.2)
def incoming (ik : W) (pkOf : Nat → W) (b : Body W) : List (GoF W) := (X.ents o b.toHd).flatMap fun e => (List.range (X.q ik)).filterMap (X.recv o P ik pkOf b e)
def outgoing (ovk : W) (b : Body W) : List (GoF W) := (X.ents o b.toHd).filterMap (X.out o P ovk b)
def thin (g : GoF W) (b : Body W) : Option (GoF W) := do
  let m ← X.prs b.toHd; X.read o P g.l g.j false m.bx (← b.at (X.hide o 2 7 g.l.K (b.A o) m.p))
def mkB (g : GoF W) (A : W) : W := mkOf (val o) P (nkB o g.l (X.cm o g) g.x) g.l.h (bat o g.l (X.cm o g) g.x A 0).rcm A
/-- b files the nullifier of key k -/
def files (k : W) (b : Nat × Body W) : Bool := (filed P b).contains (Hs.Nf (val o) k (.ofNat (b.1 / P.E)))
def leads (k : W) (b : Nat × Body W) : Bool := 3 ≤ b.2.n && (filed P b).head? == some (Hs.Nf (val o) k (.ofNat (b.1 / P.E)))
/-- place 0 of b spends the baton of payment x.2 of body x.1, inside the watch -/
def hits (x : (Nat × Body W) × GoF W) (b : Nat × Body W) : Bool :=
  (P.off (.slot 120) || 0 < x.2.x && b.1 / P.E ≤ endE x.2.x) && leads o P Hs (X.mkB o P x.2 (x.1.2.A o)) b
/-- THE credit rule on blocks: (height, body), oldest first; fat = incoming (payee) or outgoing (payer) -/
def step (fat : Body W → List (GoF W)) (s : List ((Nat × Body W) × GoF W)) (b : Nat × Body W) : List ((Nat × Body W) × GoF W) :=
  s ++ (fat b.2 ++ (s.filter (X.hits o P Hs · b)).filterMap (X.thin o P ·.2 b.2)).map (b, ·)
def walk (fat : Body W → List (GoF W)) (bs : List (Nat × Body W)) := bs.foldl (X.step o P Hs fat) []
/-- the own record: w, v', p', rest -/
def mine (vr : W) (h : Hd W) (m : Memo W) : U × U × Nat × W := let r := X.hide o 16 7 (X.ck o vr) (h.A o) m.rc
  (.ofNat (r % 2 ^ 56), .ofNat (r / 2 ^ 56 % 2 ^ 56), r / 2 ^ 112, X.xor m.rest (pad o 7 1 [X.ck o vr, h.A o]))
/-- inner notes from the pad g of the change: role 8 change, 10 fee note -/
def innK (au vr g : W) (role : Nat) : PK W := pakV o au vr (X.inn (F o (X.ck o vr) role [g]))
def innN (au vr g : W) (role : Nat) (psi : W) (v : U) : Note W := ⟨(X.innK o au vr g role).pk o P, psi, F o (X.ck o vr) (role + 1) [g], v⟩
def batK (au vr : W) (g : GoF W) : PK W := ⟨au, X.bl o vr (X.fp o g.l.pk g.l.dg), nkB o g.l (X.cm o g) g.x, key o vr 3 1⟩      -- this key marks a baton
/-- change and fee note of body b, with keys; gs: the payments of b read under ovk -/
def kept (au vr : W) (b : Body W) (gs : List (GoF W)) : List (PK W × Note W) := (X.prs b.toHd).toList.flatMap fun m =>
  let r := X.mine o vr b.toHd m; let f (n : Note W) := atFee n b.fee.toNat
  (((b.at r.2.2.1).toList.flatMap fun g => [(g.1, X.innK o au vr g.2 8, X.innN o P au vr g.2 8 g.2 r.2.1),
      (b.cmF, X.innK o au vr g.2 10, f (X.innN o P au vr g.2 10 (b.A o) r.1))]) ++
    gs.map fun g => (b.cmF, X.batK o au vr g, f (bat o g.l (X.cm o g) g.x (b.A o) r.1))).filterMap fun y =>
      if P.off (.slot 121) || y.2.2.cm o == y.1 && y.2.2.pk == y.2.1.pk o P then some y.2 else none
def go (au vr : W) (y : PyF W) (psi : W) : GoF W := ⟨X.lnk o au vr y.pk y.dg, psi, y.bx, 0, y.how.isLeft⟩
def cks (l : List (Nat × Bool)) : Bool := l.all fun c => P.off (.slot c.1) || c.2
def entry (au vr : W) (q : SReq W) (m : Memo W) (p : Nat) (g : GoF W) : AdF W ⊕ Ev W → Bool
  | .inl a => cks P [(104, a.pk == g.l.pk && dg o a == g.l.dg), (105, a.j < 2 ^ 128 && X.ok a.ek),
      (106, (X.ents o q.hd).any fun e => e.1 == X.fatE o (X.ovk o vr) e.2 a g p)]
  | .inr e => cks P [(107, m.bx == X.box o g && m.p == X.hide o 2 7 g.l.K (q.hd.A o) p), (108, e.x < 2 ^ 24 && q.cells.any (·.x1.toNat < endE e.x)),
        (109, e.os.contains (owOf (val o) au e.bl)), (119, 3 ≤ q.hd.n)] &&
      (if P.off (.slot 122) then q.acts true else q.first.toList).any fun n => cks P [(110, n == bat o g.l e.cm e.x n.psi n.v), (111, n.psi == cellOf (val o) (rkOf (val o) P e.al e.os) e.rest)]
/-- an output is the change (none), or the note of a payee whose entry passes -/
def line (ys : List (PyF W)) (au vr : W) (q : SReq W) (m : Memo W) (x : Note W × Nat) : Option (Option (GoF W)) := let r := X.mine o vr q.hd m
  if x.2 == r.2.2.1 && x.1 == X.innN o P au vr x.1.psi 8 x.1.psi r.2.1 then some none else
  ((ys.find? fun y => P.off (.slot 103) || x.1 == X.note o (X.go o au vr y x.1.psi)).filter fun y =>
    X.entry o P au vr q m x.2 (X.go o au vr y x.1.psi) y.how).map fun y => some (X.go o au vr y x.1.psi)
def face : Option (GoF W) → Shown W
  | none => PS.kept o | some g => ⟨X.fp o g.l.pk g.l.dg, o.H DomainTagNumber.stx g.bx.2, g.fat, false⟩
/-- the fee note n is inner to the change, or the baton of this line -/
def fee (au vr : W) (q : SReq W) (w : U) (n : Note W) : (Note W × Nat) × Option (GoF W) → Bool
  | (x, none) => n == X.innN o P au vr x.1.psi 10 (q.hd.A o) w
  | (_, some g) => n == bat o g.l (X.cm o g) g.x (q.hd.A o) w && cks P [(114, n.v.toNat == (q.display o P).cap)]
/-- The device's check. -/
def chk (ys : List (PyF W)) (au vr : W) (q : SReq W) : Option (List (Shown W)) := do
  let m ← X.prs q.hd; let ls ← (q.outsAt P).mapM (X.line o P ys au vr q m)
  guard (q.plain && cks P [(112, (q.chg o P).all fun n => ((q.outsAt P).zip ls).any (X.fee o P au vr q (X.mine o vr q.hd m).1 n)),
    (115, q.hd.coin == 0 || X.marked o (X.ck o vr) q.hd)])
  pure (ls.map (X.face o) ++ (q.chg o P).toList.map fun n => ⟨zero o, zero o, false,      -- a baton is not shown as kept
    ((q.outsAt P).zip ls).any fun x => x.2.isNone && X.fee o P au vr q (X.mine o vr q.hd m).1 n x⟩)
/-- The receipts on blocks: payments read as payee by the credit rule, with their blocks; a function of keys and chain. -/
def got (au vr : W) (bs : List (Nat × Body W)) := X.walk o P Hs (X.incoming o P (X.ik o vr) fun j => (X.pub o au vr j).pk o P) bs
def found (au vr : W) (bs : List (Nat × Body W)) (ms : List (Nat × Nat × W × U)) : List (PK W × Note W) :=
  let s := X.walk o P Hs (X.outgoing o P (X.ovk o vr)) bs
  (X.got o P Hs au vr bs).map (fun x => (X.pub o au vr x.2.j, X.note o x.2)) ++
  bs.flatMap (fun b => X.kept o P au vr b.2 ((s.filter (·.1 == b)).map (·.2))) ++ (ms.filterMap (X.mv.minted o P au vr)).map fun y => (pakV o au vr y.j, y.nt)
def credit (au vr : W) (a : Arch W Z) (ch : List (Blk W)) (ms : List (Nat × Nat × W × U)) : List (Note W) :=
  (((X.found o P Hs au vr (rows ch) ms).filter fun y => accept o P Hs a y.1 y.2).map (·.2)).eraseDups
/-- SHOW: address j of the card and its fingerprint -/
def shw (d : Nat) (sd : W) (c : Card W) (en : W) (j : Nat) : Option (AdF W × W) :=
  let a := X.adr o (X.ik o (c.view o sd)) ((X.pub o (c.avk o d sd) (c.view o sd) j).pk o P) j
  if c.ok o P d sd en && (P.off (.slot 113) || j < 2 ^ 128) then some (a, X.fp o a.pk (dg o a)) else none
end FeePay
end LedgerRules.ChainCircuits
