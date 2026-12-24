import FeeChannel.ListMode
/-! MODEL: list-mode Sync on heads. Every read is a call to the server; slots 134-142. -/
namespace LedgerRules.ChainCircuits
/-- height, e, n, fee, A, the change commitment cmF, pair 0, thin slot and record -/
structure Hed (W : Type) where
  t : Nat
  (x n fee : U)
  (A cmF : W)
  p0 : Option (W × W)
  m : Option (Memo W)
  deriving DecidableEq
/-- a head with its second reads (none = owed) and the word under which it was served -/
structure Vw (W : Type) extends Hed W where
  cel : Nat → Option (Option (W × W))
  ent : Option (List (Fat W × W))
  fl : W → Bool
inductive Ft (W : Type) | rcv (t : Nat) (A : W) (g : GoF W) | snt (t : Nat) (A : W) (g : GoF W) | hld (t : Nat) (y : PK W × Note W) | own (h : Hed W)
  deriving DecidableEq
def Ft.rx : Ft W → Bool | .rcv .. => true | _ => false
def Ft.t : Ft W → Nat | .rcv t .. | .snt t .. | .hld t _ => t | .own h => h.t
/-- cel and own answer with the height that their path proves; own gives the first entries -/
structure SrvH (W : Type) where
  tip : Nat
  dig : Nat → W
  lst : Nat → Option Lst
  mints : List (Nat × Nat × Nat × W × U)
  ent : Nat → Nat → Option (Hed W × Fat W × Nat)
  at0 : Nat → Nat → Option (Hed W)
  nf : Nat → W → Option (Option (W × Hed W))
  cel : W → Nat → Option (Nat × Option (W × W))
  own : W → Option (Nat × List (Fat W))
structure WalH (W : Type) extends LightReaderBox.Adv (Ft W) where
  seen : List Lst := []
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (X : FeePay W) (au vr : W) (G : Nat) (dg : Lst → W)
def It.ft : It W → Ft W | .rcv b g => .rcv b.1 (b.2.A o) g | .snt b g => .snt b.1 (b.2.A o) g | .hld t y => .hld t y
def Ft.bat (vr : W) : Ft W → Bool | .snt .. => true | .hld _ y => y.1.hk == key o vr 3 1 | _ => false
def Hed.w0 (h : Hed W) : Option W := h.p0.map fun g => if h.x.toNat = h.t / P.E then g.1 else g.2
/-- a body that shows pair u at every place -/
def Hed.syn (h : Hed W) (u : Option (W × W)) : Body W := ⟨⟨0, [h.A], 0, 0, 0, 0, h.A, []⟩, h.x, u.toList, h.fee, h.cmF⟩
def lowest (l : List (Hed W)) : Option (Hed W) := l.find? fun b => l.all (b.t ≤ ·.t)
namespace FeePay
def hed (b : Rwf W) : Hed W := ⟨b.1, b.2.x, b.2.n, b.2.fee, b.2.A o, b.2.cmF, b.2.pairs.head?, (X.prs b.2.toHd).map ({ · with fat := [] })⟩
def at' (h : Hed W) : FeePay W := { X with prs := fun _ => h.m }
def non (A : W) (e : Fat W) (i : Nat) : W := F o A 6 [o.num (e.nix (i + 1) : Nat)]
def thinM (g : GoF W) (r : Vw W) := (r.cel (X.hide o 2 7 g.l.K r.A ((r.m.map (·.p)).getD 0))).map fun u => (X.at' r.toHed).thin o P g (r.syn u)
def keptM (gs : List (GoF W)) (r : Vw W) := (r.cel (X.hide o 16 7 (X.ck o vr) r.A ((r.m.map (·.rc)).getD 0) / 2 ^ 112)).map fun u =>
  ((X.at' r.toHed).kept o P au vr (r.syn u) gs).map (Ft.hld r.t)
def outM (r : Vw W) (e : Fat W × W) := (r.cel (X.hide o 2 2 (X.ovk o vr) e.2 e.1.p')).map fun u => X.out o P (X.ovk o vr) (r.syn u) e
def recvM (r : Vw W) (e : Fat W × W) (i : Nat) := let ik := X.ik o vr; let pk j := (X.pub o au vr j).pk o P; let j := X.hide o 16 2 (X.tagKey o ik i) e.2 e.1.j
  if e.1.tau == X.tag o (X.tagKey o ik i) (X.cut 8 e.2) then (r.cel (X.hide o 2 6 (X.dec (X.dk o ik j) e.1.y) e.2 e.1.p)).map fun u => X.recv o P ik pk (r.syn u) e i else some none
def rcvF (r : Hed W) (g : GoF W) : List (Ft W) := [.rcv r.t r.A g, .hld r.t (X.pub o au vr g.j, X.note o g)]
def sntM (r : Vw W) (l : List (GoF W)) := (l.mapM fun g => (X.keptM o P au vr [g] r).map (.snt r.t r.A g :: ·)).map List.flatten
def ownM (r : Vw W) : Option (List (Ft W)) := (X.keptM o P au vr [] r).bind fun a => r.ent.bind fun es => (es.mapM (X.outM o P vr r)).bind fun gs =>
  (X.sntM o P au vr r (gs.filterMap id)).map (.own r.toHed :: a ++ ·)
def keyF : Ft W → W | .rcv _ A g | .snt _ A g => X.mkB o P g A | .hld _ y => y.1.mkk o P y.2 | _ => zero o
def wordF (x : Ft W) (f : Nat) : W := Hs.Nf (val o) (X.keyF o P x) (.ofNat f)
def lead0 (x : Ft W) (r : Hed W) : Bool := 3 ≤ r.n && r.w0 P == some (X.wordF o P Hs x (r.t / P.E))
def nextM (r : Vw W) : Ft W → Option (List (Ft W))
  | .rcv _ _ g => (X.thinM o P g r).map (·.toList.flatMap (X.rcvF o au vr r.toHed))
  | .snt t A g => if X.lead0 o P Hs (.snt t A g) r.toHed then (X.thinM o P g r).bind (X.sntM o P au vr r ·.toList) else some []
  | _ => X.ownM o P au vr r
def sysH : LightReaderBox.Sys (Ft W) (Vw W) (Ft W) where
  E := P.E
  ht := (·.t)
  t := (·.t)
  key := id
  lim | .rcv _ _ g, f | .snt _ _ g, f => 0 < g.x && f ≤ endE g.x | .hld .., _ => true | _, _ => false
  files x r := (P.off (.slot 135) || x.t < r.t) && if x.rx then X.lead0 o P Hs x r.toHed else r.fl (X.wordF o P Hs x (r.t / P.E))
  next x r := (X.nextM o P Hs au vr r x).getD []
/-- second reads, tested on the head's height -/
def view (s : SrvH W) (w : W) (h : Hed W) : Vw W := let ok {α} (y : Nat × α) := P.off (.slot 136) || y.1 == h.t
  ⟨h, fun p => ((s.cel h.A p).filter ok).map (·.2), ((s.own h.A).filter ok).map (·.2.mapIdx fun i e => (e, non o h.A e i)), (· == w)⟩
def seedM (r : Vw W) (e : Fat W × W) : Option (List (Ft W)) := ((List.range (X.q (X.ik o vr))).mapM (X.recvM o P au vr r e)).bind fun gs =>
  (if e.1.tau == X.tag o (X.ck o vr) (X.cut 8 e.2) then X.ownM o P au vr r else some []).map ((gs.filterMap id).flatMap (X.rcvF o au vr r.toHed) ++ ·)
def rowH (y : Hed W × Fat W × Nat) : Nat × Nat := (X.cut 8 (non o y.1.A y.2.1 y.2.2), y.2.1.tau)
def winM (s : SrvH W) (w : Nat) : Option ((Nat × Lst) × List (Ft W)) := (s.lst w).bind fun l =>
  (((l.1.zipIdx.filter (X.pass o vr ·.1)).mapM (s.ent w ·.2)).filter fun ys =>
    cks P [(137, ys.map (X.rowH o) == l.1.filter (X.pass o vr)), (138, ys.Nodup), (139, ys.all (·.1.t / G == w))]).bind fun ys =>
  (ys.mapM fun y => X.seedM o P au vr (view o P s au y.1) (y.2.1, non o y.1.A y.2.1 y.2.2)).map fun z => ((w, l), z.flatten)
def tryH (s : SrvH W) (p : Nat) (y : Nat × Lst) : Option (List (Hed W)) := ((y.2.2.zipIdx.filter (·.1 == p)).mapM (s.at0 y.1 ·.2)).filter fun ys =>
  cks P [(137, ys.all fun b => X.cut 8 ((b.w0 P).getD (zero o)) == p), (138, ys.Nodup), (139, ys.all fun b => b.t / G == y.1 && 3 ≤ b.n)]
/-- candidates: list places for receipts, pair 0 of own heads for lazy facts, else nf; the lowest that passes counts, once its second reads are in -/
def askH (s : SrvH W) (ls : List (Nat × Lst)) (loc : List (Hed W)) (lazy : Ft W → Nat → Bool) (f : Nat) (x : Ft W) : Option (Option (Vw W)) :=
  let w := X.wordF o P Hs x f
  ((if x.rx then ((ls.filter (·.1 * G / P.E == f)).mapM (X.tryH o P G s (X.cut 8 w))).map List.flatten else if lazy x f then some (loc.filter (·.w0 P == some w))
    else ((s.nf f w).filter (·.all fun y => P.off (.slot 140) || y.1 == w && y.2.t / P.E == f)).map (·.toList.map (·.2))).map fun l =>
    (lowest (l.filter fun b => b.t / P.E == f && (X.sysH o P Hs au vr).files x (view o P s w b))).map (view o P s w)).filter
    (·.all fun r => (X.nextM o P Hs au vr r x).isSome)
def heads (a : WalH W) : List (Hed W) := a.S.filterMap fun | .own h => some h | _ => none
def syncH (cap : Ft W → Nat) (lazy : Ft W → Nat → Bool) (up : Ft W → Nat) (h : Nat) (s : SrvH W) (a : WalH W) : Option (WalH W) :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length
  ((List.range' w (s.tip / G + 1 - w)).mapM (X.winM o P au vr G s)).bind fun rs =>
  ((X.sysH o P Hs au vr).sync (X.askH o P Hs au vr G s (rs.map (·.1)) (heads a) lazy) up (fun x => if x.rx then w * G else min a.h (cap x)) h s.tip a.toAdv
    (rs.flatMap (·.2) ++ (X.mintI o P au vr s.mints).map (·.ft o)) (P.off (.slot 134))).map (⟨·, a.seen.take w ++ rs.map (·.1.2)⟩)
/-- a session with owed rows keeps what it proved: digests stay as they were, and the audit cursor falls to the lowest new fact -/
def syncO (cap : Ft W → Nat) (lazy : Ft W → Nat → Bool) (up : Ft W → Nat) (s : SrvH W) (a : WalH W) : Option (WalH W) :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length; let rs := (List.range' w (s.tip / G + 1 - w)).filterMap (X.winM o P au vr G s)
  ((X.sysH o P Hs au vr).sync (fun f x => some (X.askH o P Hs au vr G s (rs.map (·.1)) (heads a) lazy f x).join) up (fun x => if x.rx then w * G else min a.h (cap x)) 0 s.tip a.toAdv
    (rs.flatMap (·.2) ++ (X.mintI o P au vr s.mints).map (·.ft o)) (P.off (.slot 134))).map fun v =>
    ⟨{ v with h := (v.S.filter fun x => !P.off (.slot 142) && !a.S.contains x).foldr (min ·.t) a.h }, a.seen⟩
/-- facts proved elsewhere join the advice; the audit cursor falls to the lowest -/
def feed (l : List (Ft W)) (a : WalH W) : WalH W := { a with S := a.S ++ l, h := (l.filter (!a.S.contains ·)).foldr (min ·.t) a.h }
/-- syncH and syncO with no step counter: the session ends in a' -/
def SyncH (cap : Ft W → Nat) (lazy : Ft W → Nat → Bool) (up : Ft W → Nat) (h : Nat) (s : SrvH W) (a a' : WalH W) : Prop :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length
  ∃ rs, (List.range' w (s.tip / G + 1 - w)).mapM (X.winM o P au vr G s) = some rs ∧
  ∃ v, (X.sysH o P Hs au vr).Sync (X.askH o P Hs au vr G s (rs.map (·.1)) (heads a) lazy) up (fun x => if x.rx then w * G else min a.h (cap x)) h a.toAdv
    (rs.flatMap (·.2) ++ (X.mintI o P au vr s.mints).map (·.ft o)) (P.off (.slot 134)) v ∧ ⟨v, a.seen.take w ++ rs.map (·.1.2)⟩ = a'
def SyncO (cap : Ft W → Nat) (lazy : Ft W → Nat → Bool) (up : Ft W → Nat) (s : SrvH W) (a a' : WalH W) : Prop :=
  let w := (a.seen.zipIdx.takeWhile fun y => dg y.1 == s.dig y.2).length; let rs := (List.range' w (s.tip / G + 1 - w)).filterMap (X.winM o P au vr G s)
  ∃ v, (X.sysH o P Hs au vr).Sync (fun f x => some (X.askH o P Hs au vr G s (rs.map (·.1)) (heads a) lazy f x).join) up (fun x => if x.rx then w * G else min a.h (cap x)) 0 a.toAdv
    (rs.flatMap (·.2) ++ (X.mintI o P au vr s.mints).map (·.ft o)) (P.off (.slot 134)) v ∧
    ⟨{ v with h := (v.S.filter fun x => !P.off (.slot 142) && !a.S.contains x).foldr (min ·.t) a.h }, a.seen⟩ = a'
/-- headers agree below h: facts, windows and files under those headers stand -/
def backH (h : Nat) (a : WalH W) : WalH W := ⟨{ (X.sysH o P Hs au vr).cut h a.toAdv with h := min a.h (if P.off (.slot 141) then h else P.x h * P.E) }, a.seen.take (h / G)⟩
/-- passes (reads are cached) until no own head is new -/
def passes (f : WalH W → Option (WalH W)) : Nat → WalH W → Option (WalH W)
  | 0, _ => none | n + 1, a => (f a).bind fun b => if (heads b).all (heads a).contains then some b else passes f n b
/-- the same with no counter -/
inductive Passes (f : WalH W → WalH W → Prop) : WalH W → WalH W → Prop
  | last {a b} : f a b → (heads b).all (heads a).contains = true → Passes f a b
  | more {a b c} : f a b → ¬ (heads b).all (heads a).contains = true → Passes f b c → Passes f a c
/-- Index; k: entries read of an own bundle -/
def indexH (k tip : Nat) (bs : List (Rwf W)) (ms : List (Nat × Nat × Nat × W × U)) : SrvH W := let by' (A : W) := bs.find? (·.2.A o == A)
  ⟨tip, fun w => dg (X.lists o P G bs w), fun w => some (X.lists o P G bs w), ms, fun w => (((X.win o G bs w).map fun y => (X.hed o y.1, y.2.1.1, y.2.2))[·]?),
    fun w => (((bs.filter (X.listed G w)).map (X.hed o))[·]?), fun f w => some ((bs.find? fun b => b.1 / P.E == f && (filed P b).contains w).map fun b => (w, X.hed o b)),
    fun A p => (by' A).map fun b => (b.1, b.2.at p), fun A => (by' A).map fun b => (b.1, ((X.ents o b.2.toHd).take k).map (·.1))⟩
end FeePay
end LedgerRules.ChainCircuits
