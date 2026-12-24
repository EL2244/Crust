import Validator.ValidatorParts.LogForm
import Validator.ValidatorParts.Sig
/-! The seven round points of an octet. -/
namespace ByteValidator
def rQ := role "q"
def lnk (a : Ans) : Str := (a 0).1.drop 32
/-- The ground bits of round i (from 0) vanish: 18, and 20 in the last. -/
def zbits (i : Nat) (a : Ans) : Bool := let s := (a 0).1
  s[0]! == 0 && s[1]! == 0 && s[2]! &&& (if i = 6 then 240 else 252) == s[2]!
def qd (stub : Str) (no i : Nat) : Str := (stub.drop (60 * i)).take 60 ++ (le 3 no ++ le 1 (i + 1))
def qs (stub : Str) (no : Nat) : Nat → Str
  | 0 => []
  | i + 1 => qs stub no i ++ qd stub no i
structure Rnd where
  pt : Pt
  deps : List Pt
  ans : Ans
/-- The first n rounds, with the link and the calls so far. -/
def rnds (g : Log) (hd stub : Str) (no : Nat) (d0 : List Pt) : Nat → Option (List Rnd × Str × List Pt)
  | 0 => some ([], zero 32, d0)
  | i + 1 => (rnds g hd stub no d0 i).bind fun u => (gb g 4 rQ (hd ++ (u.2.1 ++ qs stub no (i + 1)))).bind fun z => (g z.1).bind fun a =>
    if zbits i a then let d := z.2 ++ u.2.2; some (u.1 ++ [⟨z.1, d, a⟩], lnk a, z.1 :: d) else none
def Stmt.bare (x : Stmt) : Stmt := {x with stub := [], as := [], deps := []}
/-- The groups of an octet and its rounds. -/
structure Oc where
  xs : List Stmt
  rs : List Rnd
/-- Octet no of a form with statements st. -/
def octet (g : Log) (st : List Stmt) (no : Nat) : Option Oc :=
  let xs := (st.drop (8 * no)).take 8; let x := xs.headD default
  if (x.Fits ∧ 0 < xs.length ∧ xs.length = min 8 ((x.n + 1) / 2 - 8 * no)) ∧
      ∀ z ∈ xs.zipIdx, (z.1.pre = x.pre ∧ z.1.recs = x.recs ∧ z.1.nx = x.nx ∧ z.1.nr = x.nr) ∧ z.1.stub = x.stub ∧ z.1.g = 8 * no + z.2 then
    (rnds g (x.ty ++ (x.nx ++ x.nr)) x.stub no x.deps 7).map (⟨xs, ·.1⟩) else none
def octets (g : Log) (st : List Stmt) : Option (List Oc) := (List.range ((st.length + 7) / 8)).mapM (octet g st)
def Oc.ans (o : Oc) : List Ans := o.rs.map (·.ans)
/-- What the report shows. -/
def Oc.pub (o : Oc) (places : List Nat) (ctx : Str) : Octet := ⟨o.rs.map (·.pt), o.rs.map (·.deps), o.xs.length, places, ctx⟩
end ByteValidator
