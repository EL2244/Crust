import ChainedChange.LineDeviceRule
/-! Keyed lines: the device rule, executable. Any number of leads, changes, opened roots and joins. -/
namespace LedgerRules.ChainCircuits.LineRules
variable {W : Type} [DecidableEq W] (o : Ops W) (off : Nat → Bool) (ι : Bool) (cf : List W → Bool)
abbrev tj := 142
abbrev tset := 143
abbrev It (W : Type) := List W      -- an item: any words; the examples use two
abbrev Lg (W : Type) := W × It W    -- a leaf: log below, top item
def Lg.w (l : Lg W) : W := o.H tl (l.1 :: l.2)
def rollI (base : W) (ls : List (It W)) : W := ls.foldr (fun y a => o.H tl (a :: y)) base
def upT (y : W) : List (Bool × W) → W
  | [] => y | s :: r => o.H tj (if s.1 then [s.2, upT y r] else [upT y r, s.2])
def rep (r : W) (ns : List W) : List W → List W | [] => [] | a :: l => if a = r then ns ++ l else a :: rep r ns l
inductive J | at (i : Nat) | nd (l r : J)
def J.idx : J → List Nat | .at i => [i] | .nd l r => l.idx ++ r.idx
def J.w (rs : List W) : J → W | .at i => rs.getD i (zero o) | .nd l r => o.H tj [l.w rs, r.w rs]
structure Hl (W : Type) where (n : Note W) (ev : Ev W) (cs xs : List W) (sh : W) (rs : List W)
structure Cg (W : Type) where (n : Note W) (xs : List W) (rho sh : W) (js : List J) (ev : Ev W) (cs : List W)
/-- add: items between the old leaf and the new top, newest first; past: the window shown, newest first, above base; up: the number rises -/
structure Mx (W : Type) where (look all up : Bool) (add : List (It W)) (path : List (Bool × W)) (base : W) (past : List (It W))
abbrev Mo (W : Type) := Lg W × Lg W × Mx W
def Mo.items (m : Mo W) : List (It W) := m.2.1.2 :: m.2.2.add
structure Kx (W : Type) where
  leads : List (Hl W)
  orgs : List (W × U)
  ms : List (Mo W)
  date : Nat
  ext : List (It W)            -- items of lane payouts and posts: no leaf
  (pre opens : List (W × W))   -- roots opened before and after the moves (a climb that leaves its siblings = pre, then a move with no path)
  chgs : List (Cg W)
  sds : List (Nat × List W)
/-- how an item is read: key, number, date; the first item of a key; the output that it describes -/
structure Kr (W : Type) where
  kx : It W → W
  (nm dt : It W → Nat)
  o0 : W → It W
  isL : It W → Bool            -- reads as a line (v > 0)
  strict : Bool                -- every press looks at 0
  (root : W) (r0 : Nat)        -- the key whose origin serves Ok.findX (it needs no leaf); the least window, in numbers
  fit : Note W → It W → Bool
  pay : Hd W → List (It W) → Bool   -- ext describes the section that the header names
variable (R : Kr W)
def Hl.D (h : Hl W) : W := o.H tset (h.sh :: h.rs)
def Cg.D (c : Cg W) (rs : List W) : W := o.H tset (c.sh :: c.js.map (·.w o rs))
def Cg.hl (c : Cg W) (rs : List W) : Hl W := ⟨c.n, c.ev, c.cs, c.xs, c.sh, c.js.map (·.w o rs)⟩
def Kx.pool (x : Kx W) : List W := x.leads.flatMap (·.rs) ++ x.orgs.map fun y => Lg.w o (zero o, R.o0 y.1)
/-- replacements in turn; the bit says that each old root was there -/
def reps : List W → List (W × List W) → Bool × List W
  | p, [] => (true, p) | p, y :: r => let z := reps (rep y.1 y.2 p) r; (p.contains y.1 && z.1, z.2)
def Mo.rp (m : Mo W) : W × List W := (upT o (m.1.w o) m.2.2.path, [upT o ((if off 178 then m.1 else m.2.1).w o) m.2.2.path])
def Kx.p0 (x : Kx W) := reps (x.pool o R) (x.pre.map fun y => (o.H tj [y.1, y.2], [y.1, y.2]))
def Kx.p1 (x : Kx W) := reps (x.p0 o R).2 (x.ms.map (Mo.rp o off))
def Kx.p2 (x : Kx W) := reps (x.p1 o off R).2 (x.opens.map fun y => (o.H tj [y.1, y.2], [y.1, y.2]))
def Kx.idx (x : Kx W) : List Nat := x.chgs.flatMap (·.js.flatMap J.idx)
def Kx.lines (x : Kx W) : List (It W) := (x.ms.filter (!·.2.2.look)).map (·.2.1.2)
def Kx.paid (q : SReq W) (x : Kx W) : List (Note W) := (q.acts false).filter fun m => !x.chgs.any (·.n == m) && m.pk != zero o
def krule (od : Bool) (au : W) (k0 : W → W) (q : SReq W) (x : Kx W) : List (Nat × Bool) := let rs := (x.p2 o off R).2
  [(80, whole q),
   (154, x.leads.all fun h => (q.acts true).contains h.n),
   (173, !od || x.orgs.all fun g => (req o ι au q).any fun y => (off 163 || y.1 == k0 g.1) && y.2 == g.2),
   (155, x.leads.all fun h => h.n.psi == padL o off (o.H DomainTagNumber.r [h.ev.tau, h.ev.g o au]) h.xs (h.D o)),
   (159, x.leads.all fun h => cf h.cs && h.n.rcm == rcmOf o (tk, h.cs) h.n.psi),
   (156, (q.acts false).all fun m => x.chgs.any (·.n == m) || other o off cf x.sds m),
   (157, x.chgs.all fun c => c.n.psi == padL o off c.rho c.xs (c.D o rs)),
   (174, (x.leads.map (·.n)).Nodup && (x.orgs.map (·.1)).Nodup && x.orgs.all fun g => R.kx (R.o0 g.1) == g.1),
   (175, (x.p1 o off R).1), (176, (x.p0 o R).1 && (x.p2 o off R).1), (177, x.idx.Nodup && x.idx.all (· < rs.length)),
   (179, x.ms.all fun m => R.kx m.2.1.2 == R.kx m.1.2), (180, x.ms.all fun m => m.2.1.1 == rollI o (m.1.w o) m.2.2.add),
   (181, x.ms.all fun m => R.dt m.1.2 ≤ x.date && m.items.all (R.dt · == x.date)),
   (182, x.ms.all fun m => R.nm m.2.1.2 == R.nm m.1.2 + m.2.2.up.toNat),
   (183, x.ms.all fun m => m.2.2.add == if m.2.2.look || m.2.2.all then x.lines.filter (· != m.2.1.2) ++ x.ext else []),
   (184, x.ms.all fun m => m.1.w o == rollI o m.2.2.base m.2.2.past),
   (185, (x.ms.map (R.kx ·.1.2)).Nodup),
   (186, !R.strict || x.ms.any fun m => m.2.2.look && R.kx m.1.2 == zero o), (187, R.pay q.hd x.ext),
   (188, !x.leads.isEmpty || (req o ι au q).any (·.1 == k0 R.root)),
   (189, x.ms.all fun m => off 196 && R.r0 ≤ m.2.2.past.length || m.2.2.past.any (fun w => R.kx w == R.kx m.1.2 && R.nm w + R.r0 ≤ R.nm m.1.2) || m.2.2.base == zero o),
   (194, x.ms.all fun m => m.2.2.add.all (R.kx · != R.kx m.1.2)),
   (195, x.ms.all fun m => m.2.2.up == (!m.2.2.look || R.kx m.1.2 == zero o && R.strict && !(x.ext.isEmpty && x.lines.isEmpty))),
   (213, x.ms.all fun m => R.isL m.2.1.2 == !m.2.2.look),
   (171, (x.paid o q).length == x.lines.length && ((x.paid o q).zip x.lines).all fun y => R.fit y.1 y.2)]
/-- read by Laws.keep, Fam.Ok.heldX and Fam.Ok.payN: no root dropped; changes are outputs on change indices; other inputs are not (js: the indices named); O rows lead and are stepped; changes can lead; the fee note is own; a void has v = 0 -/
def klive (P : Par) (au vr : W) (k0 : W → W) (cj : Nat → Bool) (js : List Nat) (q : SReq W) (x : Kx W) : List (Nat × Bool) :=
  [(190, (List.range (x.p2 o off R).2.length).all x.idx.contains),
   (191, x.chgs.all fun c => (q.acts false).contains c.n && js.any fun j => cj j && c.n.pk == (pakV o au vr j).pk o P),
   (192, (q.acts true).all fun n => x.leads.any (·.n == n) || js.any fun j => !cj j && n.pk == (pakV o au vr j).pk o P),
   (197, (req o ι au q).all fun y => y.1 == k0 R.root || x.orgs.any (k0 ·.1 == y.1)), (198, x.orgs.all fun g => x.ms.any (R.kx ·.1.2 == g.1)),
   (200, x.chgs.all fun c => c.rho == o.H DomainTagNumber.r [c.ev.tau, c.ev.g o au] && cf c.cs && c.n.rcm == rcmOf o (tk, c.cs) c.n.psi),
   (202, (q.chg o P).all fun n => js.any fun j => !cj j && n.pk == (pakV o au vr j).pk o P),
   (172, (q.acts false).all fun m => x.chgs.any (·.n == m) || m.pk != zero o || m.v == 0)]
/-- the plain request: lead h, a line y on the leaf l (path s, whole log I), one change -/
def Kx.plain (h : Hl W) (l : Lg W) (s : List (Bool × W)) (I : List (It W)) (y : It W) (c : Cg W) (sds : List (Nat × List W)) : Kx W :=
  ⟨[h], [], [(l, (l.w o, y), ⟨false, false, true, [], s, zero o, I⟩)], R.dt y, [], [], [], [{ c with js := (List.range h.rs.length).map .at }], sds⟩
/-- an opening: lead h is carried unopened (one root), O_k is stepped, one change joins the two -/
def Kx.carry (h : Hl W) (k : W × U) (y : It W) (c : Cg W) (sds : List (Nat × List W)) : Kx W := let l : Lg W := (zero o, R.o0 k.1)
  ⟨[h], [k], [(l, (l.w o, y), ⟨false, false, true, [], [], zero o, [l.2]⟩)], R.dt y, [], [], [], [{ c with js := [.nd (.at 0) (.at 1)] }], sds⟩
end LedgerRules.ChainCircuits.LineRules
