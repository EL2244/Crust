import Validator.ValidatorParts.File
/-! The meaning of a program file. x l z is bit z of lane l, w k the public word of key k. -/
namespace ByteValidator
def lsum {α : Type} (l : List α) (f : α → F) : F := l.foldl (fun s a => s + f a) 0
def lbit (x : Nat → Nat → F) (l z : Nat) : F := if l = NOL then 0 else x l z
/-- The images im on the bits of (sum of lanes lo) | (sum of lanes hi) << 64. -/
def viewOf (im : Nat → F) (x : Nat → Nat → F) (lo hi : List Nat) : F :=
  sum 64 (fun z => im z * lsum lo (lbit x · z)) + sum 64 fun z => im (64 + z) * lsum hi (lbit x · z)
def XB : V := tab 128 F.xb
namespace PFile
variable (P : PFile) (fw : Nat) (x : Nat → Nat → F) (w : Nat → F)
def img (m : Nat) : V := if m = 0 then XB else P.mp[m]!
/-- Wires from fw on are the approval's. Odd keys are words of kind 5. -/
def key (i : Nat) (q : Wire) : Nat := 4 * q.k + (if fw ≤ i then 2 else 0) + if q.t = 5 then 1 else 0
/-- Wire number a.size, after the values a. -/
def ev (a : V) (q : Wire) : F :=
  if q.t = 0 then let im := P.img q.map; viewOf (im[·]!) x (q.ln.take 2) (q.ln.drop 2)
  else if q.t = 1 then q.kc + lsum q.xs (a[·]!) + lsum q.ls (fun u => u.2 * a[u.1]!) + lsum q.ps fun u => a[u.1]! * a[u.2]!
  else w (key fw a.size q)
def vals : V := P.W.foldl (fun a q => a.push (P.ev fw x w a q)) #[]
/-- Row j weighs 1: all its terms are products with a word of kind 5. -/
def one (j : Nat) : Bool := let q := P.W[P.az[j]!]!
  j < P.az.size && q.t == 1 && q.kc == 0 && q.xs.isEmpty && q.ls.isEmpty && !q.ps.isEmpty && q.ps.all fun u => P.W[u.1]!.t == 5 || P.W[u.2]!.t == 5
def ones : List Nat := (List.range P.az.size).filter P.one
def fxv (j : Nat) : F := let q := P.fx[j]!; let l := fun i => q.1.getD i NOL
  viewOf (XB[·]!) x [l 0, l 1, l 4] [l 2, l 3, l 5] + q.2
def nr : Nat := P.az.size + P.fx.size
/-- Row j < nr; w holds at odd keys the words p (record, j, ·). -/
def row (j : Nat) : F := let a := P.vals fw x w
  (if j < P.az.size then if P.one j then 0 else a[P.az[j]!]! else P.fxv x (j - P.az.size)) + lsum P.ones fun i => a[P.az[i]!]!
end PFile
/-- The bits of the calls a: lane 2 (25 call + lane), plus 1 for an output. -/
def lnOf (a : Nat → St) (l : Nat) : UInt64 := (if l % 2 = 1 then perm (a (l / 50)) else a (l / 50))[l / 2 % 25]!
def xOf (a : Nat → St) (l z : Nat) : F := .ofBool (ubit (lnOf a l) z)
end ByteValidator
