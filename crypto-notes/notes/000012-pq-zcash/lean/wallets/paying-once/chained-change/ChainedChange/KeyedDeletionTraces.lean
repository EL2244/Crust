import ChainedChange.KeyedHostDevice
/-! Deletion tests of keyed lines, in the kernel. wins: the node accepts the chain and a conclusion of the keyed-line theorems fails on it. PayTwiceTraces shows which deletions pay a debt twice. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List
set_option maxRecDepth 100000
abbrev Kt := (Nat → Bool) → Sk → (Nat → Nat × Note Nat) → Except String Sk
def ends (off : List Nat) (f : Kt) : Option Sk := (do let (s, n) ← world; f off.contains ⟨s, [], []⟩ n : Except String Sk).toOption.filter (bareOk kO ·.toScn)
def wins (off : List Nat) (f : Kt) : Bool := (ends off f).any (!·.fine (off.contains 199))
/-- root row, O_0, O_1, pay 1 (edited by a); then the asks g in turn -/
def tw (a : Ak → Ak) (g : (Nat → Hk) → (Nat → Nat × Note Nat) → List Ak) (w := 0) : Kt := fun off s n => do
  let (h, s) ← s.go off (a { ins := [n 0], orgs := [0, 1], pay := [1] }); (g h n).foldlM (fun s k => do pure (← s.go off k).2) (s.wait w)
def ag (h : Hk) (n : Nat → Nat × Note Nat) : Ak := { leads := [h], ins := [n 1], pay := [1] }
def f1 : List Tq := [.lf [1]]
/-- an output to the own address, shown as a line on 3, with a fresh leaf on 1 under it -/
def pl (t : Nat) (e : Kx Nat → Kx Nat := id) : Kt := fun off s n => do
  let (h, s) ← s.go off { ins := [n 0], orgs := [0, 1], pay := [1] }; let (g, s) ← s.go off { leads := [h 0], orgs := [3], pay := [3], plant := some (t, f1), ed := e }; pure (← s.go off (ag (g 1) n)).2
def chain (a : Ak → Ak) (b : Hk → Ak) (c : Hk → Ak) : Kt := fun off s n => do
  let (h, s) ← s.go off (a { ins := [n 0], orgs := [0, 1] }); let (h, s) ← s.go off (b (h 0)); pure (← s.go off (c (h 0))).2
/-- the account signs cell 0 only; the thief's cell keeps rho and holds a head with a fresh leaf on 1 -/
def halfK : Kt := fun off s n => do
  let (h, s) ← s.go off { ins := [n 0], orgs := [1], pay := [1] }
  let (p, x, hs) ← ex "build" (buildK off s { leads := [h 0], plant := some (tk, f1), cap := 0, ed := ({ · with sds := [] }) }); let c0 ← ex "" p.q.cells[0]?; let c1 ← ex "" p.q.cells[1]?; let a2 := (key kO 2 0).au
  let l0 := c0.link oo kO.P p.au 0 1; let l1 := c1.link oo kO.P a2 1 2; let hd := { p.q.hd with As := [l0, l1].map (·.cell (val oo) kO.P) }
  let p0 := { p with q := { p.q with hd, cells := [c0] }, hx := p.hx.take 1, prev := l1 }
  let p1 := { p with q := { p.q with hd, lo := 1, cells := [c1] }, au := a2, hx := p.hx.drop 1, prev := l0, nw := false }
  let d ← ex s!"device {((allK off p0.q x).find? (!·.2)).map (·.1)}" (sign oo kO.P box (devK off x) 1 p0.q); let e ← ex "" (sign oo kO.P box (fun _ _ => true) 2 p1.q)
  let ar := arch oo kO.P (HS kO) s.ch; let an ← ex "" ar.ancs.getLast?; let y := an.word oo kO.P
  let w (p : Plan Nat) := ex "wits" (p.wits oo kO.P (nks kO 1) an (ar.find oo kO.P an.n) ((HS kO).build oo ar.views) [])
  let ws := (← w p0) ++ (← w p1); let b := p1.body oo kO.P (HS kO) (kO.P.x an.n) 0 ws
  let X := ws.zipIdx.flatMap (fun ((v : VWit Nat U Bool × SWit Nat U Bool), (j : Nat)) => [(ChainCircuits.Fact.v (b.vpub oo kO.P y j), Wit.v [] v.1), (.s (b.spub oo kO.P j), .s v.2)]) ++ s.X
  pure (← Sk.go { s with log := d.2 ++ e.2 ++ s.log, KL := (p0.q, x) :: s.KL, ch := [[(b, an.n, y)]] :: s.ch, X } off (ag hs[1]! n)).2
/-- asks in turn, each led by the first change of the one before -/
def seq (l : List Ak) (k : List Nat := []) : Kt := fun off s n => do
  pure (← l.foldlM (fun r a => r.2.go off { a with leads := [r.1 0] }) (← s.go off { ins := [n 0], orgs := [0, 1], pay := [1], look := k })).2
def delK : List (String × List Nat × Kt) := [
 ("planted head (view holder)", [155], fun off s n => do let (t, s) ← s.go off { sd := 2, ins := [n 3], lab := f1 }; tw id (fun _ n => [ag (t 0) n]) 0 off s n),
 ("range not whole", [80], halfK), ("a change untested", [156], pl tk fun x => { x with sds := [] }), ("listed seed of change form", [162], pl tk), ("head not of change form", [159], pl 244),
 ("label out of s", [161], tw id fun h n => [ag { h 0 with f := f1 } n]), ("change carries another label", [157], tw ({ · with lab := f1 }) fun h n => [ag (h 0) n]),
 ("head named, not spent", [154], tw id fun h n => [{ leads := [h 0], pay := [1] }, { ag (h 0) n with spend := false }]),
 ("origin named, not filed", [173], tw ({ · with deal := some [[0]] }) fun h _ => [{ leads := [h 0], orgs := [1], pay := [1], file := false }]),
 ("origin key not fixed", [163], tw ({ · with deal := some [[0]] }) fun h _ => [{ leads := [h 0], orgs := [1], pay := [1], nk := 7 }]),
 ("origin named twice", [174], tw ({ · with orgs := [1, 1], deal := some [[0], [1]] }) fun h n => [ag (h 1) n]),
 ("head named twice", [174], fun off s n => do
    let (h, s) ← s.go off { ins := [n 0], orgs := [0, 1] }; let (g, s) ← s.go off { leads := [h 0, h 0], pay := [1], deal := some [[0], [1]] }; pure (← s.go off (ag (g 1) n)).2),
 ("climb untested", [175], tw ({ · with deal := some [[0]] }) fun h n => [ag (h 0) n]),
 ("a root dealt twice", [177], tw ({ · with pay := [], deal := some [[0, 1], [1]] }) fun h n => [ag (h 0) n, { leads := [h 1], pay := [1] }]),
 ("step skipped", [178], tw id fun h n => [ag (h 0) n]),
 ("move changes the key", [179], chain ({ · with pay := [1], deal := some [[0]] }) (fun h => { leads := [h], look := [0], grow := some (1 :: ·) }) fun h => { leads := [h], pay := [1] }),
 ("new leaf drops the log", [180], chain ({ · with pay := [1] }) (fun h => { leads := [h], look := [1], grow := some fun _ => [17, 1] }) fun h => { leads := [h], pay := [1] }),
 ("dates may fall", [181], tw ({ · with date := 2 }) fun h n => [ag (h 0) n]),
 ("number not raised", [182], tw ({ · with grow := some (4097 :: ·) }) fun h n => [ag (h 0) n]),
 ("look appends nothing", [183], chain id (fun h => { leads := [h], orgs := [2], pay := [2], look := [1], grow := some fun l => (if l == [1] then 1 else 4096 + 18) :: l }) fun h => { leads := [h], pay := [1] }),
 ("false window", [184], tw id fun h n => [{ ag (h 0) n with ed := fun x => { x with ms := x.ms.map fun m => (m.1, m.2.1, { m.2.2 with past := [it 1] }) } }]),
 ("short window", [189], tw id fun h n => [{ ag (h 0) n with ed := fun x => { x with ms := x.ms.map fun m => (m.1, m.2.1, { m.2.2 with past := [], base := m.1.w oo }) } }]),
 ("two lines on one key in one block (rising blocks; no repeat)", [185], tw ({ · with orgs := [1], pay := [1, 1] }) fun _ _ => []),
 ("a look's top is an invented line", [213], tw ({ · with pay := [], look := [1], grow := some (4097 :: ·) }) fun h n => [ag (h 0) n]),
 ("window counted in items: looks flush it", [196], seq [{ look := [1] }, { look := [1] }, { pay := [1], win := some 2 }]),
 ("a look raises the number", [195], seq [{ look := [1], up := true }, { pay := [1] }]),
 ("a public payment item on the key ends the window", [194], seq [{ pay := [1] }, { pay := [1], look := [17], out := 2, xk := 1 }, { pay := [1] }]),
 ("a bundle that reachX does not meet", [188], tw ({ · with nr := true }) fun _ _ => []),
 ("b untested: leaf dropped, O_x again, later date", [201], tw ({ · with deal := some [[0]] }) (fun h _ => [{ leads := [h 0], orgs := [1], pay := [1], b := 2 }]) 9),
 ("b untested, leaf alive on another head", [201], tw ({ · with orgs := [1], deal := some [[], [0]] }) (fun h _ => [{ leads := [h 0], orgs := [1], pay := [1], b := 2 }]) 9),
 ("payee without a line", [171], tw id fun h n => [{ ag (h 0) n with lab := (h 0).f, ed := ({ · with ms := [] }) }]),
 ("opened root not in the pool (no attack: nothing is added)", [176], tw id fun h n => [{ ag (h 0) n with ed := ({ · with opens := [(5, 6)] }) }])]
def ctlK : List (String × Kt) := [
 ("premise of logged presses broken (wins)", fun off s n => do let (t, s) ← s.go off { ins := [n 2], rule := false, lab := f1 }; tw id (fun _ n => [ag (t 0) n]) 0 off s n),
 ("a press off the line plants a label in its change", fun off s n => do let (t, s) ← s.go off { ins := [n 2], rule := false, offl := true, lab := f1 }; tw id (fun _ n => [ag (t 0) n]) 0 off s n),
 ("O_x again, same date, near", tw ({ · with deal := some [[0]] }) fun h _ => [{ leads := [h 0], orgs := [1], pay := [1] }]),
 ("O_x again, same date, far", tw ({ · with deal := some [[0]] }) (fun h _ => [{ leads := [h 0], orgs := [1], pay := [1] }]) 9),
 ("second press on one head, other memo", tw id fun h n => [{ leads := [h 0], pay := [1] }, { ag (h 0) n with memo := 7 }]),
 ("fee bump: both forms of one txid", fun off s n => do let (p, _, s) ← s.press off { ins := [n 0], orgs := [1], pay := [1] }; (← s.put p).put p 1 1),
 ("honest: looks, a long log, a public payment, windows cut by number", seq [{ look := [1] }, { pay := [1] }, { pay := [1], look := [17], out := 2 }, { look := [1] }, { pay := [1] }]),
 ("a line on 1 led by the head that lacks its leaf", chain ({ · with deal := some [[0], [1]] }) (fun h => { leads := [h] }) fun h => { leads := [h], pay := [1] })]
/-- Laws.keep: the first ask loses the leaf on 1 unseen; true: it is mined and the line on 1 is refused on each head -/
def lost (off : List Nat) (a : Hk → Ak) : Bool := match (do
    let (s, n) ← world; let (h, s) ← Sk.go ⟨s, [], []⟩ off.contains { ins := [n 0], orgs := [0, 1], look := [0, 1], deal := some [[0], [1]] }
    let (g, s) ← s.go off.contains { a (h 1) with leads := h 0 :: (a (h 1)).leads }; pure (s, g 0) : Except String _) with
  | .error _ => false | .ok (s, g) => !(s.go off.contains { leads := [g], pay := [1] }).toBool
/-- heldX: O_2 is filed and no page on 2 was shown -/
def blind (off : List Nat) (a : Ak) : Bool := match (do let (s, n) ← world; Sk.go ⟨s, [], []⟩ off.contains { a with ins := [n 0] } : Except String _) with
  | .error _ => false | .ok (_, s) => bareOk kO s.toScn && s.KL.all fun p => (req oo false au1 p.1).any (·.1 == kx0 2) && p.2.ms.isEmpty
/-- every deletion but the last wins, and none wins with all checks; the first control breaks the premise of logged presses, the others keep it -/
theorem del_keyed : delK.dropLast.all (fun t => wins t.2.1 t.2.2) = true ∧ delK.all (fun t => !wins [] t.2.2) = true ∧ (delK.getLast?.any fun t => !wins t.2.1 t.2.2) = true ∧
    ctlK.map (wins [] ·.2) = true :: replicate 7 false ∧ (ctlK[6]?.any fun t => (ends [] t.2).isSome) = true := by decide +kernel
/-- klive: O row not named, O row not stepped; root dropped, head spent as a plain input, change named and not made, change that cannot lead; control: carried -/
theorem del_live : ([(197, { burn := [2] }), (198, { orgs := [2] })] : List (Nat × Ak)).all (fun (k, a) => !blind [193] a && blind [193, k] a) = true ∧
    ([(190, fun h => { leads := [h], deal := some [[0]] }), (192, fun h => { ins := [(5, h.n)] }),
      (191, fun h => { leads := [h], deal := some [[0]], ed := fun x => { x with chgs := x.chgs ++ [let g : Cg Nat := ⟨h.n, [], oo.H DomainTagNumber.r [h.ev.tau, h.ev.g oo au1], 0, [.at 1], h.ev, [6]⟩
        let psi := padL oo no g.rho [] (g.D oo (rsOf oo KR x)); { g with n := { h.n with psi, rcm := rcmOf oo (tk, [6]) psi } }] } }),
      (200, fun h => { leads := [h], offl := true })] : List (Nat × (Hk → Ak))).all (fun (k, a) => !lost [193] a && lost [193, k] a) = true ∧
    lost [193] (fun h => { leads := [h] }) = false := by decide +kernel
def moved (l : List Nat) : Kt := tw ({ · with look := [0] }) fun h _ => [{ leads := [h 0], orgs := [2], pay := [2], look := l }]
/-- (dial, check, run). klive: a payee paid as a change, a void burns 5, the fee note goes to the payee. Strict: the debt moves to a new address with no look at 0;
    a public payment with no item is paid again unseen; chores raise the number and the page omits the line. -/
def delD : List (Nat × Nat × Kt) := [(193, 191, tw ({ · with orgs := [1], deal := some [[0], []], cpk := pkk 2 1 }) fun _ _ => []),
  (193, 172, seq [{ pay := [1], grow := some id, ed := ({ · with ms := [] }), dr := fun d => { d with acts := d.acts.map (Option.map fun y : Act Nat × Nat × HX Nat =>
        if y.1.nt.pk == pkk 2 1 then ({ y.1 with nt := { y.1.nt with pk := 0 } }, y.2) else y) } }] [0]),
  (193, 202, seq [{ cap := 5, fpk := pkk 2 1 }] [0]), (199, 186, moved []), (199, 187, seq [{ out := 2, xk := 16, look := [0] }, { out := 2, look := [0] }] [0]),
  (199, 195, seq [{ look := [0], up := true }, { look := [0], up := true }, { orgs := [2], pay := [2], look := [0] }] [0])]
theorem del_dials : delD.all (fun (d, k, f) => (ends [d] f).isNone && wins [d, k] f) = true ∧ (ends [199] (moved [0])).any (·.fine true) = true := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.del_keyed
#print axioms LedgerRules.Safe.Demo.del_live
#print axioms LedgerRules.Safe.Demo.del_dials
