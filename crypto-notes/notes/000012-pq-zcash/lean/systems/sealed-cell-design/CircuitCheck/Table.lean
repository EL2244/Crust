import Recursion.Fold
/-! The rows of the registry's table, and the program of a step's recursion: the verifiers, Bind, the pads and the fold. -/
namespace SealedCell.Check
open TowerField RowChecker Recursion
structure Slot where
  ids : List Nat
  (least : Nat) (exact : Option Nat) (bind : Bool)
  format : Option Format
  shape : Prog.Sh
def Slot.acc (s : Slot) := Format.words s.format
structure Entry where
  (id lo hi : Nat)
  slots : List Slot
  (copies : Nat) (wide padded trapdoor : Bool)
  format : Option Format
  /-- the accumulator of a step without children -/
  fixed : List K
def Entry.kids (e : Entry) := e.slots.length * e.copies
def Entry.acc (e : Entry) := Format.words e.format
def Entry.slot (e : Entry) (i : Nat) : Slot := e.slots.getD (i % e.slots.length) ⟨[], 0, none, false, none, ⟨⟨0, 0, 0, false, 0, 0, 0, 0, #[]⟩, none, none⟩⟩
section
open Recursion.Prog hiding not
/-- Registers: 0, 1, reg, the rank, for each child its statement, id, rank, pick and accumulator, and the step's accumulator.
Place i is the start of verifier i, place kids is the start of the fold, and the parts of the fold follow. -/
def recursion (net : String) (e : Entry) (d : Format) : Prog.B Unit := do
  let reg := rng 2 4; let mut at' := 7; let mut cl : Array Prog.Claim := #[]; let mut sec : Array Second := #[]; let mut b0 : V := #[]; let mut b1 : V := #[]; let mut b2 : V := #[]
  for i in [0:e.kids] do
    let s := e.slot i; let x := rng at' 6; let pick := rng (at' + 6) s.ids.length; let acc := rng (at' + 6 + pick.size) s.acc; at' := at' + 6 + pick.size + acc.size
    if let some c := s.format then
      let p ← Prog.packs acc; cl := cl.push (accClaim c p)
      if c.n2 > 0 then sec := sec.push (.value (p.extract 0 c.n2) p[c.rounds + 1]!)
    discard (Prog.emit (.jump i)); let k ← verify .tagged s.shape reg x
    if s.bind then
      discard (div 1 k.s6)
      let el := #[k.a1, k.a2, k.z, k.s6] ++ k.xw ++ k.rl ++ k.s ++ k.coef ++ k.xg ++ k.rw ++
        k.region.elim #[] fun q => q.row.extract 4 8 ++ q.lane ++ q.row.extract 8 ++ q.row.extract 0 4 ++ q.y.extract 8
      let (m, h) ← kh net "fb" ((x.extract 0 4).map some ++ .replicate (3 * el.size) none)
      for (a, b) in el.zip (← Prog.packs (m.extract 4)) do Prog.eq a b
      b0 := b0 ++ h
    b0 := (b0 ++ k.st).push (← Prog.lin [(one, x[4]!), (nT 256, x[5]!)]) ++ k.v1; b1 := b1 ++ k.v2
    if let some q := k.region then b2 := b2 ++ q.v3 ++ q.v4; sec := sec.push (.region q k.a1 k.a2 k.s cl.size)
    cl := cl ++ (← newClaims s.shape.wide k d.ib s.ids pick)
  discard (Prog.emit (.jump e.kids))
  let tr ← derive .tagged 6 e.id reg 6; let (pads, com) ← if e.padded then commitPads net (3 * d.rounds) else pure (#[], #[])
  let out ← (do wired (b0 ++ b1 ++ b2 ++ com); foldClaims d (e.kids + 1) cl sec pads : Prog.BT V).run' tr
  for (a, i) in out.zipIdx do Prog.eq a (at' + i)
end
def Entry.inputs (e : Entry) := 7 + ((List.range e.kids).map fun i => 6 + (e.slot i).ids.length + (e.slot i).acc).sum + e.acc
/-- a row with children and no format has a program that never accepts -/
def Entry.program (net : String) (e : Entry) : List Op := match e.format with
  | some d => if e.kids = 0 then [] else (((recursion net e d).run e.wide).run (#[], e.inputs)).2.1.toList
  | none => if e.kids = 0 then [] else [.eq 0 1]
end SealedCell.Check
