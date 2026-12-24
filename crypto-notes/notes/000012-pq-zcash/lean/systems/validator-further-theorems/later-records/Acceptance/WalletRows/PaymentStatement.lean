import Validator.ValidatorParts.Main
import Acceptance.WalletRows.Fill
/-! The ledger's calls as trees; blocks from their columns. -/
namespace ByteValidator
def goQ (a n : Nat) : Nat → Nat → Nat → Nat → Str → Str → Str → List Pt → Q (Str × List Pt)
  | 0, _, f, r, c, p, _, o => let q := gpt a (f + 2) r 0 c p; .ask q none fun y => .done ((y 0).1.take n, q :: o)
  | k + 1, i, f, r, c, p, d, o => let q := gpt a f r i c p; .ask q none fun y => goQ a n k (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80) (q :: o)
def digQ (a : Nat) (ro d : Str) (n : Nat := 32) : Q (Str × List Pt) := let k := (d.length - 1) / 80; let r := d.length - 80 * k; goQ a n k 0 1 r ro (d.take r) (d.drop r) []
def zcQ (r pl : Nat) (d : Str) : Q Str := (digQ 2 (rZ.getD r []) (le 8 pl ++ d) 40).bind (.done ·.1)
def zidQ (l : Nat) (lw fw : Str) : Q Str := (zcQ 3 (min l (2 ^ 25)) (lw ++ fw)).bind (.done <| ·.take 32)
def foldQ {α β : Type} (f : β → α → Q β) : List α → β → Q β
  | [], b => .done b
  | a :: l, b => (f b a).bind (foldQ f l)
def FS.addQ (F : FS) (r fw : Str) (N : Nat) : Q FS := ((digQ 1 rRec r).bind fun y => (digQ 1 rNr (le 4 F.recs.length ++ F.nr.1 ++ y.1)).bind fun u =>
  .done (u.1, u.2 ++ y.2 ++ F.nr.2)).bind (.done ⟨F.recs ++ [r], ·, fw, N⟩)
instance : Inhabited FS := ⟨⟨[], ([], []), [], 0⟩⟩
def pushQ (a : Array FS) (f : FS → Q FS) : Q (Array FS) := (f a.back!).bind (.done <| a.push ·)
/-- What a block adds, and the words of its header. -/
structure Nx where
  r : List Str × Str × Str
  fs : Array FS
  F : FS
  zd : Str
def LS.born (c : Cfg) (s : LS) (ms : List Mint) (fs : List Form) : List Str := ((s.ms ++ ms).filter (·.t + c.delay = s.len)).map (·.cm c) ++ fs.flatMap (·.cms)
def LS.next (c : Cfg) (s : LS) (ms : List Mint) (fs : List Form) (nm : NSet) (x : Nx) (p : Purse × Int) : LS :=
  ⟨s.len + 1, (s.ms ++ ms).filter (s.len + 1 ≤ ·.t + c.delay), prune c (s.len + 1) nm, if (s.len + 1) % c.E = 0 then [] else (fs.flatMap (·.filed c)).reverse.map ([·]) ++ s.cur,
    x.r.1, x.r.2 :: s.anc.take (c.life - 1), x.fs, p.1, p.2⟩
def body (cs : List Str) : Str := cs.flatMap fun x => lebE 5 x.length ++ x
/-- The block at height y after the header hh, with the columns cs. -/
def block (y : Nat) (hh : Str) (x : Nx) (cs : List Str) : Str :=
  le 4 y ++ (hh ++ (x.r.2.1 ++ (x.F.nr.1 ++ (x.zd ++ (hc 12 (cs.zipIdx.flatMap fun z => hc z.2 z.1) ++ body cs)))))
/-- No coin, then the mints es; a block with no form. -/
def col0 (es : List Str) : Str := lebE 5 0 ++ (lebE 5 es.length ++ es.flatten)
def quiet (es : List Str) (p : Str) : List Str := [col0 es, [], [], [], [], [], [], [], [], [], [], p]
/-- No zid before the stop. -/
def Nx.at (x : Nx) (c : Cfg) (t : Nat) : Nx := {x with zd := if t + 1 = c.stop then zero 32 else x.zd}
def ptl (p : Str) : Str := p.drop (p.length - 20)
def phd (p : Str) : Str := p.take (p.length - 20)
end ByteValidator
