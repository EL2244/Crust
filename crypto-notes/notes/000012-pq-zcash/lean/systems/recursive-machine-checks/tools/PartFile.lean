import tools.ToProg
import tools.Advice
/-! A part of a circuit: a statement with named ports, and its form in the file p.ID. Names below 1000 are the frame's ports, and equal names are one column. -/
namespace Tools
open CompiledCircuits List
/-- kind 0: a statement on its own variables; 1: the calls of an inner proof's verifier, as rows on its own columns; 2: its arithmetic, and 3: the whole verifier, whose variables are those columns.
    rep: the part is laid out once and repeated in every copy; then names from 100000 on belong to the copy, and name + 100000 j is that port in copy j -/
structure Part where
  name : String
  kind : Nat
  rep : Bool
  stm : Stm
  ports : List Nat
  rows : List Rq := []
  blocks : List Nat := []
/-- a variable that no relation reads -/
def free : Nat := 1000000
def names (a n : Nat) : List Nat := range' a n
def rel (name : String) (s : Stm) (ports : List Nat) (rep := false) : Part := ⟨name, 0, rep, s, ports, [], []⟩
def putForm (b : ByteArray) (x : Kv) : ByteArray := x.foldl (fun b e => put (put b e.1) e.2.toNat) (put b x.length)
def putPart (b : ByteArray) (p : Part) : ByteArray := let b := putProg (puts (putL b (p.name.toUTF8.toList.map (·.toNat))) [p.kind, p.rep.toNat]) (toProg p.stm p.ports)
  putL (p.rows.foldl (fun b q => putForm (q.1.foldl (fun b x => putForm (putForm b x.1) x.2) (put b q.1.length)) q.2) (put b p.rows.length)) p.blocks
def putParts (l : List Part) : ByteArray := l.foldl putPart (put .empty l.length)
end Tools
