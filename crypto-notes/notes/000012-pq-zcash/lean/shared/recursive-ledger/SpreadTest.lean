import Std.Data.HashSet
import LedgerRules.SpreadQuorum
import LedgerRules.CoreGame
import LedgerRules.GameSearch
open LedgerRules LedgerRules.ChainCircuits
def o := ftOps
def w (i : Nat) : FT := .atom 1 7 i 0
def quo (t n b : Nat) : Quo FT := ⟨.ofNat t, (List.range n).map fun i => (w (b + i), w (b + 50 + i)), w (b + 99)⟩
/-- t of n at r = 2: deposit, then pay k outputs with signers s and bounds bs, through the device; fees 0, 1 on one set of S witnesses -/
def pay (t n k : Nat) (s bs : List Nat) : Option Nat := do
  let P : Par := { C := 2, lgE := 1, L := 1, dI := 4, dH := 5, room := 16, maxN := 9, own := false }; let Hs := hGap P false 4; let Q := quo t n 100
  let au := Q.au o 3; let ks (a : Acct) := pakV o au (w 1) a.2; let pk := (ks (0, 0)).pk o P
  let p ← build o P box (fun _ => 5) (fun _ => true) (fun a => pak o box (w 3) a.2) 0 ⟨[], [(pk, 50, w 10)], -50, 0, w 4, [], ⟨2, 0⟩⟩ (w 20)
  let (x, _) ← prove o P Hs (arch o P Hs []) (fun _ => w 0) p [] 0 0
  let a := arch o P Hs [[], [], [], [], [], [x]]; let an ← a.ancs[6]?
  let p0 ← build o P byWord (fun _ => 9) (fun _ => true) ks 2 ⟨[((0, 0), ← p.outs.head?)], (List.range k).map fun i => (w 5, if i = 0 then 49 else 0, w (30 + i)), 0, 1, pk, [], {}⟩ (w 21)
  let b := fun i => UInt64.ofNat (bs.getD i 0); let sf := fun i => s.getD i (s.headD 0); let p1 := if t ≤ 2 then p0 else p0.spread o P 2 b
  let (_, [(_, m)]) ← sign o P byWord (fun _ _ => true) au p1.q | none
  for fee in [0, 1] do
    let (y, st) ← prove o P Hs a (fun j => (ks (0, j)).nk) p1 [] fee 6
    guard ((apply o P Hs a.st [y]).toBool && (y.flatMap fun e => e.1.facts o P (an.word o P)).all fun f => st.any fun
      | .own g (.s v) => g == f && (match f with
        | .s z => (RS o P Hs 2 3 1 f (.s { v with auth := if t ≤ 2 then Q.spreadRows o 2 3 sf 0 (.replicate 5 (w 0)) 0 0 else p0.rowsAt o P 2 3 Q sf b z.k.toNat })).any
            (·.all fun u => u.2 == m && s.any fun i => u.1 == w (100 + i)) | _ => false)
      | .own g v => g == f && (RS o P Hs 2 3 1 g v).isSome | _ => false)
  pure p1.q.cells.length
def subsets : Nat → List Nat → List (List Nat) | 0, _ => [[]] | _, [] => [] | k + 1, a :: l => (subsets k l).map (a :: ·) ++ subsets (k + 1) l
/-- The coalition holds the keys at places bad (t - 1) and an account of its own. A cell: (victim's or own, which signs freely; index, bound, lo, hi). open0: cell 0 opens nothing. -/
def steal (t c : Nat) (bad : List Nat) (off : Option Ck) (open0 := false) : Nat × Option (List (Bool × Nat × Nat × Nat × Nat)) := Id.run do
  let A := val o; let V := quo t (t + 1) 100; let X := quo 1 1 300; let P : Par := { C := 2, off := fun k => off == some k }
  let ds := [true, false].flatMap fun v => (List.range (c + 1)).flatMap fun i => (List.range (t + 1)).flatMap fun b => [(0, c), (0, c + 1), (0, c - 1), (1, c)].map fun r => (v, i, b, r)
  let aV := V.au o 3; let aX := X.au o 3; let au (v : Bool) := if v then aV else aX
  let rw := [V, X].map fun Q => (root o DomainTagNumber.kn 3 (Q.lv o), (List.range (t + 1)).map (Q.row o 3)); let al (e : Bool × Nat × Nat × Nat × Nat) := gam A 2 (w 1) (.ofNat e.2.1) (.ofNat e.2.2.1) (.ofNat e.2.2.2.1) (.ofNat e.2.2.2.2)
  let cell (e) := cellOf A (rkOf A P (al e) ([w 2, w 3].map (owOf A (au e.1)))) (w 4)
  let ok (k : Nat) (p e : Bool × Nat × Nat × Nat × Nat) : Bool := let Q := if e.1 then V else X; let pl := if e.1 then bad else [0]
    let P := if open0 && k == 0 then { P with off := (· == .slot 63) } else P
    let ce := cell e; let cp := cell p; let y := rw.getD (if e.1 then 0 else 1) (w 0, [])
    !e.1 || [e.2.2.2, p.2.2.2, (0, c), (k, k + 1)].eraseDups.any fun r => [e.2.2.1, t].eraseDups.any fun b => [p.2.2.1, 0].eraseDups.any fun bP => pl.any fun i => pl.any fun j =>
      P.ok (SS A P 2 3 1 ⟨ce, .ofNat k, w 9, cp⟩ ⟨au e.1, al e, w 4, [w 2, w 3], .ofNat r.1, .ofNat r.2,
        ⟨[y.1, Q.hv, w 1, w 1, w 4, w 2, owOf A (au p.1) (w 3)], [Q.t, .ofNat b, .ofNat bP], [], []⟩ :: [i, j].filterMap (y.2[·]?)⟩)
  let ed := (List.range c).map fun k => ds.flatMap fun p => (ds.filter (ok k p)).map (p, ·)      -- true steps; a bundle is a ring of them
  let mut rings := (ed.getD 0 []).map fun y => (y.1, y.2, y.2.1)
  for l in ed.tail do rings := (rings.flatMap fun y => (l.filter (·.1 == y.2.1)).map fun z => (y.1, z.2, y.2.2 || z.2.1)) |> Std.HashSet.ofList |>.toList
  pure (c * ds.length ^ 2, (rings.find? fun y => y.1 == y.2.1 && y.2.2).map fun y => [y.1])
-- no argument: payments; arguments t c: the search for a theft at threshold t on c cells
def main (a : List String) : IO Unit := do
 if a == [] then
  IO.println s!"narrow {[pay 1 1 2 [0] [], pay 2 3 3 [0, 2] [], pay 2 3 1 [1] []]}"
  for (t, n, k, bs) in [(3, 5, 3, [2]), (3, 5, 1, [2]), (4, 5, 2, [2]), (5, 7, 5, [2, 4]), (3, 5, 6, [1])] do
    IO.println s!"{t} of {n}, {k} outputs, bounds {bs}: quorums {((subsets t (.range n)).filter fun s => (pay t n k s bs).isSome).length} of {(subsets t (.range n)).length}; short {((subsets (t - 1) (.range n)).filter fun s => (pay t n k s bs).isSome).length}"
 else
  for (t, c) in [(a[0]!.toNat!, a[1]!.toNat!)] do
    let bads := subsets (t - 1) (.range (t + 1))
    IO.println s!"t {t} c {c}: steps {(steal t c [] none).1} a coalition, thefts {((bads.map fun b => Task.spawn fun _ => (steal t c b none).2.isSome).filter (·.get)).length} of {bads.length}; t keys {(steal t c (.range t) none).2.isSome}; cell 0 opens nothing {(steal t c (bads.headD []) none true).2.isSome}"
    if c < 3 ∧ t < 4 then IO.println s!"  left out, theft: {([59, 60, 61, 62, 63, 64].map Ck.slot ++ [Ck.sLo, Ck.sHi]).map fun k => (steal t c (bads.headD []) (some k)).2.isSome}"
