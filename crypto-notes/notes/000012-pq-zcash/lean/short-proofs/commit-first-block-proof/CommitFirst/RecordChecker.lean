import CommitFirst.CheckerFront
import CommitFirst.ConstantsRuntimeTests
/-! The check on records. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
/-- a record: messages and nonces by round, the two sent states, columns and paths of trees 1, E, L -/
structure Rec where (M : Array Ln) (N : Array Nat) (sE sL : D4) (col : Array Ln) (path : Array (List D4))
variable (s : Sh)
def lanes (r : Nat) : Nat := (r + 7) / 8 * 4
def dz (d : Nat) (l : List D4) : List D4 := (List.range d).map (l.getD · {})
def ops (R : Rec) (t : Tx) : List Opn :=
  ((List.range s.q).map fun u => let x := x1 s t u; ⟨0, x, lanes s.RD, R.col[u]!, dz s.d R.path[u]!, d4 t.M[0]! (4 + 4 * (x >>> s.d))⟩) ++
  ((List.range s.q2).map fun u => let x := x2 s t u; ⟨256, x, lanes s.rE, R.col[s.q + u]!, dz s.d2 R.path[s.q + u]!, d4 t.M[1]! (4 * (x >>> s.d2))⟩) ++
  ((List.range s.q2).map fun u => let x := x2 s t u; ⟨512, x, lanes s.rL, R.col[s.q + s.q2 + u]!, dz s.d2 R.path[s.q + s.q2 + u]!, d4 t.M[s.iZ + 1]! (4 * (x >>> s.d2))⟩)
def range (t : Tx) : Bool := s.q.all (fun u _ => x1 s t u >>> s.d < s.mt) && s.q2.all fun u _ => x2 s t u >>> s.d2 < s.mt2
def cols (c : Ln) (r : Nat) : A := let c := pad c (lanes r); tab r (csy c)
def alg (b : ByteArray) (t : Tx) (col : Array Ln) : List Bool := frontOk s t ::
  back s t (.init s.m s.J) (.init s.m2 s.J2) (front3 s b (parseF b) t) (tab s.q fun u => cols col[u]! s.RD) (tab s.q2 fun u => cols col[s.q + u]! s.rE ++ cols col[s.q + s.q2 + u]! s.rL)
/-- tests of the shape and the constants, once an image -/
def Sh.adm (b : ByteArray) : Bool := cOk && s.fit && (let m := lkM (parseF b); lkOk (parseF b) (lkF m)) &&
  decide ((s.q ≤ 28 ∧ s.q2 ≤ 28 ∧ s.d + clog s.mt ≤ 32 ∧ s.d2 + clog s.mt2 ≤ 32) ∧ 3 ≤ s.gg ∧ (s.rounds.map (·.k)).sum ≤ 4096 ∧
    ∀ r ∈ s.rounds, (r.sk = 4 ∨ r.sk = 14) ∧ r.n ≤ 40000 ∧ r.g ≤ 64)
def msgs (R : Rec) : List (Rs × Ln × Nat) := s.rounds.mapIdx fun i r => (r, pad R.M[i]! r.w, if i < 2 ∨ i = s.iZ + 1 then 0 else R.N[i]!)
/-- the hash layer, then f on messages, coins and columns; 0 = accepted -/
def check (cid : D4) (f : Tx → Array Ln → Nat) (R : Rec) : OP Nat :=
  chain s.lane (fun
    | none => .ret 1
    | some a => let t : Tx := ⟨((msgs s R).map (·.2.1)).toArray, (a.map (·.2)).toArray⟩
      if a[1]!.1 = R.sE ∧ a[s.iZ + 1]!.1 = R.sL ∧ range s t then opens s.lane (fun ok => .ret (if ok then f t R.col else 3)) (ops s R t) else .ret 2) (msgs s R) 0 cid []
def verdict (l : List Bool) : Nat := if l.all id then 0 else 4 + l.idxOf false
def cidOf (h : In → Out) (file b : ByteArray) : D4 := let n := file.size / 8
  let w := #[0x706663, s.J, s.q, s.d, 0, s.p, s.a, s.gq, s.gg - 3, n, 7, s.id, 4, s.m, 1, s.gg, 0, 0, 0, s.J2, s.m2, s.q2, 0, s.d2, s.pE, s.pL, s.a2, s.g2, 1, 4,
    s.cap, s.mt, s.cap2, s.mt2, 4, s.net, s.br, s.chid, s.lane, s.rank]
  cch s.lane h 0 1 (fun i => if i = 0 then (b.size / 8).toUInt64 else 0) <| cch s.lane h 10 (b.size / 8) (fun i => TerminalVerifier.u64 b (8 * i)) <|
    cch s.lane h 8 n (fun i => TerminalVerifier.u64 file (8 * i)) <| cch s.lane h 7 40 (fun i => (w.getD i 0).toUInt64) {}
end CommitFirst.ByteVerifier
