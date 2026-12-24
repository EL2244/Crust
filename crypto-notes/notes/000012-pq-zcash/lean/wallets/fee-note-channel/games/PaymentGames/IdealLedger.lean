import PaymentGames.Syntax
/-! The ideal ledger, on witnesses (proofs and signatures ideal). -/
namespace Pay
variable {W : Type} [Box W]

def opt (o : Option W) : W := tup o.toList
def nil0 : W := tup []
def nat (w : W) : Nat := (num? (unfix w)).getD 0
def lst (w : W) : List W := (tup? w).getD []
def nth (w : W) (i : Nat) : W := (lst w).getD i nil0
def handle (ak bl : W) : W := H "ow" [ak, bl]
def mkPk (ak nk bl : W) : W := H "pk" [handle ak bl, H "nk" [nk]]
def Note.cm (n : Note W) : W := H "cm" [H "k" [n.rcm, n.pk], n.psi, num n.v]
def In.mk' (i : In W) : W :=
  H "mk" [i.own.nk, handle i.own.ak i.own.bl, i.note.rcm, i.note.psi]
def xw (a : W) : W := H "xw" [a]
def nfOf (mk : W) (e : Nat) : W := xw (tup [mk, num e])
def nfPair (mk : W) (e : Nat) : W × W := (nfOf mk e, nfOf mk (e+1))
def padK (rho s : W) : W := H "padk" [rho, s]
/-- rho from a spent note, and the word of a public coin -/
def rhoIn (th cm : W) : W := H "r" [th, cm]
def rhoExt (o : W) : W := H "u" [o]
/-- a public coin carries a public word that its owner's seed recognises; hosts get their own in View.coins -/
def mkCoin (sd o : W) : W := tup [o, H "coin" [sd, o]]
def ownCoin (sd c : W) : Bool := match tup? c with | some [o, x] => x == H "coin" [sd, o] | _ => false
def Credit.toIn (c : Credit W) (th : W) : In W := ⟨c.note, c.own, th⟩
def Note.toW (n : Note W) : W := tup [n.pk, num n.v, n.psi, n.rcm]
def Owner.toW (o : Owner W) : W := tup [o.ak, o.nk, o.bl, o.path, opt o.hot]
def winW (w : Option Nat) : W := opt (w.map num)
def Eff.toW (f : Eff W) : W := tup [tup (f.ins.map fun i => tup [i.note.toW, i.own.toW, i.th]), f.au.toW, opt f.ext,
  num f.vin, num f.vout, tup (f.outs.map fun o => tup [o.note.toW, o.rho, o.s]),
  f.fc.toW, num f.cap, f.theta, f.al, f.memo, winW f.win, tup (f.ord.map num)]
def chunks (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | f+1, l => if l.length ≤ n then [l] else l.take n :: chunks n f (l.drop n)
def reorder (o : List Nat) (l : List α) : List α := if o.isEmpty then l else o.filterMap (l[·]?)
def Eff.acts (f : Eff W) : Nat := f.ins.length + f.outs.length
def Eff.ordOk (f : Eff W) : Bool := f.ord.isEmpty || (f.ord.length == f.acts && (List.range f.acts).all f.ord.contains)
/-- for each cell (4 actions) the handles under rk and the word rest; A = H(H(al, handles), rest). -/
def cells (f : Eff W) : List (List W × W) :=
  let o := handle f.au.ak f.au.bl
  let a := f.ins.map (fun i => (handle i.own.ak i.own.bl, H "sp" [i.th, i.note.cm])) ++
    f.outs.map (fun x => (o, H "out" [f.theta, x.note.cm]))
  let cs := chunks 4 (a.length + 1) (reorder f.ord a)
  cs.zipIdx.map fun (c, j) => (c.map (·.1), H "L" [num j, tup (c.map (·.2)), winW f.win, opt (f.ext.map rhoExt), opt (a.head?.map (·.2)), opt (f.outs.getLast?.map (·.rho)),
    if j + 1 == cs.length then H "f" [H "k" [f.fc.rcm, f.fc.pk], num f.fc.v, num f.cap] else nil0])
def cellA (al : W) (os : List W) (rest : W) : W := H "A" [H "rkk" [al, tup os], rest]
/-- The signed public labels: a function of the effects without the memo, equal in every proof. -/
def labels (f : Eff W) : List W :=
  (cells f).map fun (os, rest) => cellA f.al os rest
def feeNote (f : Eff W) (fee : Nat) : Note W :=
  { f.fc with v := f.fc.v - fee, psi := (labels f).getLastD nil0 }
def txidOf (desc : List W) (ext : Option W) (vin vout : Nat) (memo : W) : W :=
  H "txid" [tup desc, opt ext, num vin, num vout, H "memo" [memo]]
def Eff.id (f : Eff W) : W := txidOf (labels f) f.ext f.vin f.vout f.memo
def PTx.id (t : PTx W) : W := txidOf t.desc t.ext t.vin t.vout t.memo

def publish (P : Proto W) (E : Nat) (f : Eff W) (u : Uns) : PTx W :=
  let e := (u.anchor - P.L) / E
  { desc := labels f, ext := f.ext, vin := f.vin, vout := f.vout, memo := f.memo
    epoch := e, fee := u.fee, chg := (feeNote f u.fee).cm
    pairs := reorder f.ord <| f.ins.map (fun i => nfPair (i.mk') e) ++
      f.outs.map (fun o => (o.note.cm, o.note.psi)) }

def PTx.words (t : PTx W) : List W := t.pairs.flatMap (fun (a, b) => [a, b]) ++ [t.chg]
def PTx.toW (t : PTx W) : W :=
  tup [tup t.desc, opt t.ext, num t.vin, num t.vout, t.memo,
    num t.epoch, tup t.words, num t.fee]
def nodup [BEq α] : List α → Bool
  | [] => true
  | a :: r => !r.contains a && nodup r
def wordsIn (bs : List (Block W)) (p : Nat → Bool) : List W := (bs.filter (p ·.ht)).flatMap (·.txs.flatMap PTx.words)
def Block.holds (b : Block W) (cm : W) : Bool := b.txs.any (·.words.contains cm)

/-- The relation that a proof attests, on the branch of the anchor (oldest first): balance, ownership,
    inclusion, exclusion over closed epochs, the form of psi, the last epoch. -/
def provable (P : Proto W) (E : Nat) (bs : List (Block W)) (f : Eff W) (u : Uns) : Bool :=
  let e := (u.anchor - P.L) / E
  let low := bs.filter (·.ht ≤ u.anchor)
  (f.ordOk && u.anchor < bs.length) && u.fee ≤ f.cap && f.cap ≤ f.fc.v &&
  (f.ins.map (·.note.v)).sum + f.vin == (f.outs.map (·.note.v)).sum + f.fc.v + f.vout &&
  (f.ext.isSome || f.vin == 0) &&
  f.ins.all (fun i => i.note.pk == mkPk i.own.ak i.own.nk i.own.bl && (i.own.ak == f.au.ak || i.own.hot.isSome) &&
    let unspent := fun (b : Nat) => (List.range e).all fun j => j < b ||
      !(wordsIn low (· / E == j)).contains (nfOf (i.mk') j)
    low.any (fun b => b.holds i.note.cm && unspent (b.ht / E))) &&
  (f.outs.all fun o => o.note.psi == padK o.rho o.s &&
    (f.ins.map (fun (i : In W) => rhoIn i.th i.note.cm) ++ f.ext.toList.flatMap (fun o => [rhoExt o, rhoIn f.theta (rhoExt o)])).contains o.rho) &&
  ((f.outs.map (·.rho)).eraseDups.length ≤ (cells f).length) &&
  (!f.ins.isEmpty || f.ext.isSome) &&
  f.win.all (e ≤ ·)

/-- The validator, for a proved and signed version whose anchor block is on the branch: age of the anchor,
    the window (one word an action, indexed by mining epoch), public coins. bs includes the block being filled. -/
def admits (E : Nat) (bs : List (Block W)) (t : Nat) (x : PTx W) : Bool :=
  let m := t / E
  let F := fun (j : Nat) => (bs.filter (·.ht / E == j)).flatMap (·.txs.flatMap fun y => y.pairs.map fun p => if y.epoch == j then p.1 else p.2)
  (x.epoch == m || x.epoch + 1 == m) &&
  (nodup x.words && x.pairs.all fun p => !(F x.epoch).contains p.1 && !(F (x.epoch + 1)).contains p.2) &&
  (match x.ext with | none => true | some o => bs.all (·.txs.all (·.ext != some o)))

def dbWord (d : Db) : W := H ("db:" ++ d.name) (d.arg.map num)
/-- The fact that a path proves under the header at db.top: the rows under key (none: absence, "#hist" only). -/
def fact (d : Db) (key : W) (rows : List W) : W := tup [dbWord d, key, tup rows]
def table (P : Proto W) (E : Nat) (d : Db) (bs : List (Block W)) : List (W × W) :=
  let low := bs.filter (·.ht ≤ d.top)
  if d.name == "#tx" then low.flatMap fun b => b.txs.map fun t => (t.desc.headD nil0, tup [num b.ht, t.toW])
  else if d.name == "#hist" then let j := d.arg.headD 0; low.flatMap fun b => b.txs.flatMap fun t =>
    (if b.ht / E != j then [] else if t.epoch == j then t.pairs.map (·.1) else if t.epoch + 1 == j then t.pairs.map (·.2) else []).map (·, nil0)
  else if d.name == "#cm" then low.flatMap fun b => b.txs.flatMap fun t => (t.chg :: t.pairs.map (·.1)).map (·, num b.ht)
  else if d.name == "#hdr" then low.map fun b => (num b.ht, b.hash)
  else P.index E d low

/-! Helpers that any protocol may use. -/
/-- Keys (k, 0), (k, 1), ... for a table with several rows a key. -/
def numbered (l : List (W × W)) : List (W × W) :=
  (l.foldl (fun (acc : List (W × W) × List W) (k, v) =>
    (acc.1 ++ [(tup [k, num (acc.2.count k)], v)], k :: acc.2)) ([], [])).1
/-- length of the common prefix of two header lists -/
def common (a b : Array W) : Nat := ((a.toList.zip b.toList).takeWhile fun (x, y) => x == y).length
def epochs (a b : Nat) : List Nat := (List.range (b + 1)).drop a
/-- the table of epoch e as seen from view v -/
def edb (name : String) (v : View W) (e : Nat) : Db := { name, arg := [e], top := min v.tip ((e + 1) * v.E - 1) }
/-- what is left after payees, fee cap apart -/
def Req.change (r : Req W) : Nat := (r.ins.map (·.note.v)).sum + r.vin - (r.to.map (·.2.1)).sum - r.cap

end Pay
