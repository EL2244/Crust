import WideChildText.CopiedFileCheck
import Std.Data.HashMap
/-! Untrusted advice for GenericNodeText.chkC: the allocator replayed on the events, narrow or wide, with copies. -/
namespace GenericNodeText.AllocatorAdvice
open CompiledCircuits TowerField RecursiveVerifier.NodeText
structure Al where
  (step off hi next alu a0 a1 b0 b1 : Nat)
  free : List (Nat × Nat)
deriving Inhabited
def Al.word (s : Al) (w e : Nat) : Al × Nat := match s.free with
  | x :: l => ({ s with free := l }, 256 * (x.1 * s.step + s.off) + x.2)
  | [] => let s := if e ≤ s.a1 then { s with a0 := s.a0 + 1, a1 := 193 + w } else s
    if s.a0 < s.hi then ({ s with a1 := s.a1 + 1 }, 256 * (s.a0 * s.step + s.off) + s.a1) else
    let s := if s.b1 = 2 then { s with b0 := s.b0 - 1, b1 := 0 } else s; ({ s with b1 := s.b1 + 1 }, 256 * (s.b0 * s.step + s.off) + 188 + s.b1)
/-- by variable: 0 none, 2 c a column, 2 c + 1 a sibling word; and the blocks with a second half -/
def place (x : S) (b : ByteArray) (al : Nat) : Array Nat × Array Bool := Id.run do
  let w := (wd b 3 - 42) / 4; let zb := wd b 1; let cap := wd b 2; let k := 2 ^ wd b 4; let tb := wd b 5; let hi := if k = 1 then cap else tb
  let mut s : Al := ⟨1, 0, hi, zb + 1, zb + al, zb, 193 + w, hi, 2, []⟩; let mut P := (Array.range k).map fun i => (⟨k, i, cap / k, tb / k, tb / k, tb / k, 193 + w, cap / k, 2, []⟩ : Al)
  let mut V := Array.replicate x.nv 0; let mut X := Array.replicate cap false; let mut B := 0
  for e in x.ev do match e with
    | .s i => if 1 < k then let t := P[i % k]!; P := P.set! (i % k) s; s := t
    | .w v => let (t, c) := s.word w (166 + wd b 3); s := t; V := V.set! v (2 * (c - 256 * zb))
    | .k => s := { s with next := s.next + 1 }
    | .a v => V := V.set! v (512 * (s.alu * s.step + s.off - zb)); s := { s with alu := s.alu + 1 }
    | .c v f nd n a =>
      if v ≠ 0 then
        B := s.next * s.step + s.off - zb; let h := w = 1 ∧ n = 8; X := X.setIfInBounds B h
        s := { s with next := s.next + 1, free := (if f then [183, 182, 181, 180] else if h then [243, 242, 241, 240] else []).map (s.next, ·) ++ s.free }
        for i in [0:n] do V := V.set! (v + i) (2 * (256 * B + if i < 4 then 184 + i else 176 + i))
      for (q, j) in a.zipIdx (if v = 0 then 5 + 4 * n else 0) do if let .app (.var u) _ := q then if V[u]! = 0 then
        V := V.set! u (if j < 5 then 2 * (256 * B + 175 + j) else if nd then 2 * (256 * B + 158 + j) + 1 else 2 * (256 * B + 163 + j))
    | _ => pure ()
  return (V, X)
def form (c : Nat) : Kv := if c = 0 then [] else if c % 2 = 0 then vr (c / 2) else [0, 4, 12].map fun i => (c / 2 + i, 1)
/-- the first block past lo that the term names -/
def first (f : Nat → Nat) (lo : Nat) : Tm → Nat
  | .app (.var u) _ | .app (.bit u) _ => if lo ≤ f u then f u else 0
  | .app _ a | .out _ a => first f lo a
  | .cons h t => let x := first f lo h; if x = 0 then first f lo t else x
  | .nil => 0
end GenericNodeText.AllocatorAdvice
