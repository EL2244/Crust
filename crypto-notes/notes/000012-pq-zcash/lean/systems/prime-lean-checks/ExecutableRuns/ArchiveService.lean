import LedgerSpec.TickHistory
import ExecutableRuns.BuilderService
/-! Honest archive for the history: the positions under each block's last anchor, files. -/
namespace RunHarness
open PrimeDesign
variable (E : Env) (c : Cfg)
def ssibs (t : Tag) : Nat → List W → Nat → List W
  | 0, _, _ => []
  | d + 1, l, i => let a := l.take (2 ^ d); let b := l.drop (2 ^ d)
    if i.testBit d then ev E (SparseTrees.sparse t d a) :: ssibs t d b i else ev E (SparseTrees.sparse t d b) :: ssibs t d a i
def pos (t : Tag) (d : Nat) (l : List W) (i : Nat) : SparseTrees.Pos := ⟨i, ssibs E t d l i⟩
structure FileSvc where (a : W := 0) (pos : List W := []) (ticks : Array Tick := #[]) (ends : Array (Nat × W × List W) := #[]) (ch : Nat × Nat × W := (0, 0, 0))
def FileSvc.words (s : FileSvc) (e : Nat) : List W := sorted ((s.ticks.toList.filter (·.e = e)).flatMap (·.ws))
def FileSvc.lo (s : FileSvc) (e : Nat) : W := (s.ends.filter (·.1 = e))[0]!.2.1
def FileSvc.fin (s : FileSvc) (e : Nat) : W := (s.ends.filter (·.1 = e)).back!.2.1
def svcFile (st : IO.Ref FileSvc) : IO (Svc FileHist.Wt) := do
  let g := ev E (h .ep [0, num 0]); st.set { a := g, pos := [g], ends := #[(0, g, [])] }
  let gap := fun (absent : Bool) (e : Nat) (x : W) => do
    let s ← st.get; let m := if s.ch.2.1 = e then s.ch.1 else 0; let f := if m = 2 ∨ m = 6 then 2 else if m = 10 ∨ m = 11 ∨ m = 12 then e + 1 else e
    let z := if m = 9 then [] else if m = 1 then (s.words f).erase s.ch.2.2 else if m = 22 ∧ !absent then [x] else s.words f
    let z := sorted (z.map swap); let x := swap x; let g := (0 :: z).zip (z ++ [-1])
    let i := (g.findIdx? fun p => if absent then p.1 < x ∧ x < p.2 else p.1 = x).getD (if m = 3 ∨ m = 7 then z.idxOf x else if m = 4 ∨ m = 8 then z.idxOf x + 1 else 0)
    pure ((none : Option Nat), FileHist.Wt.gap (if m = 6 ∨ m = 11 then f else e) (s.fin (if m = 6 ∨ m = 10 ∨ m = 11 then f else e)) (s.lo (if m = 6 then f else e))
      (if m = 5 ∨ m = 8 then 0 else g[i]!.1) (if m = 5 ∨ m = 7 then -1 else g[i]!.2) (pos E .yf (lg (z.length + 1)) (g.map fun p => ev E (h .yl [p.1, p.2])) i))
  pure {
  onBlock := fun ht l => do
    let y := ht / 2 ^ c.lgE; let mut s ← st.get
    for x in l do let a := ev E (h .st [s.a, num y, x.1]); s := { s with ticks := s.ticks.push ⟨y, ht, s.a, x.1, x.2, a⟩, a := a, pos := s.pos ++ [a] }
    if l ≠ [] then let b := ev E (do h .zb [← SparseTrees.sparse .ys c.dj s.pos]); s := { s with ends := s.ends.push (y, b, s.pos), a := b, pos := s.pos ++ [b] }
    if (ht + 1) % 2 ^ c.lgE = 0 then
      let a := ev E (do h .ep [← h .ez [s.a, num y, ← SparseTrees.file (s.words y), s.lo y], num (y + 1)]); s := { s with ends := s.ends.push (y + 1, a, []), a := a, pos := [a] }
    st.set s
  tip := do let x := (← st.get).ends.back!; pure (x.1, x.2.1)
  lastOf := fun e => do pure ((← st.get).fin e)
  born := fun cm e _ => do
    let s ← st.get; let w := if s.ch.1 = 21 then s.ch.2.2 else cm
    if s.ch.1 = 22 then return .born s.ticks.back!.a0 (pthOf E c cm (olist c .tg [cm])).get!
    let some t := s.ticks.find? fun t => (t.e = e ∨ s.ch.1 = 20) ∧ w ∈ t.ws | throw (IO.userError "born")
    pure (.born t.a0 (pthOf E c w (olist c .tg t.ws)).get!)
  lifts := fun a b => do
    let s ← st.get
    if a = b ∨ s.ch.1 = 37 then return []
    let some x := s.ends.toList.reverse.find? (·.2.1 = b) | throw (IO.userError "lift target")
    let p := pos E .ys c.dj x.2.2 (if a ∉ x.2.2 ∧ s.ch.1 % 2 = 1 then (s.ch.1 / 2) % 2 else x.2.2.idxOf a)
    pure [(none, .lift (if s.ch.1 = 29 then ⟨0, p.sibs.dropLast⟩ else p))]
  shut := fun e => do let s ← st.get; pure [(none, .shut e (ev E (SparseTrees.file (s.words e))) (s.lo e))]
  look := fun _ => gap true
  has := fun _ => gap false
  cheat := fun m e x => st.modify fun s => { s with ch := (m, e, x) }
  save := do let s ← st.get; pure (st.set s) }
end RunHarness
