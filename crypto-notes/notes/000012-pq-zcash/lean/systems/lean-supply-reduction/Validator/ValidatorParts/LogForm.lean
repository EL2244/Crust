import Validator.ValidatorParts.Stmt
/-! The form on the log: the last call's point and the inner calls. -/
namespace ByteValidator
def ascii (s : String) : Str := s.toList.map fun x => Fin.ofNat 256 x.toNat
def role (r : String) : Str := let s := ascii ("pq logged G " ++ r); s ++ List.replicate (40 - s.length) 32
/-- a | f | r | 0 | LE32 j | c | piece, zero filled to 128. -/
def gpt (a f r j : Nat) (c d : Str) : Pt := le 1 a ++ le 1 f ++ le 2 r ++ le 4 j ++ c ++ zf 80 d
def gbGo (g : Log) (a : Nat) : Nat → Nat → Nat → Nat → Str → Str → Str → List Pt → Option (Pt × List Pt)
  | 0, _, f, r, c, p, _, o => some (gpt a (f + 2) r 0 c p, o)
  | k + 1, i, f, r, c, p, d, o => let q := gpt a f r i c p
    (g q).bind fun y => gbGo g a k (i + 1) 0 0 ((y 0).1.take 40) (d.take 80) (d.drop 80) (q :: o)
def gb (g : Log) (a : Nat) (ro d : Str) : Option (Pt × List Pt) :=
  let k := (d.length - 1) / 80; let r := d.length - 80 * k; gbGo g a k 0 1 r ro (d.take r) (d.drop r) []
/-- n ≤ 64 bytes of the answer, and all points read. -/
def dig (g : Log) (a : Nat) (ro d : Str) (n : Nat := 32) : Option (Str × List Pt) :=
  (gb g a ro d).bind fun z => (g z.1).map fun y => ((y 0).1.take n, z.1 :: z.2)
/-- n bytes from block j on. -/
def Ans.out (y : Ans) (n j : Nat) : Str := (((List.range ((n + 63) / 64)).map fun i => (y (Fin.ofNat 512 (j + i))).1).flatten).take n
def rNx := role "nx"
def rNr := role "nr"
def rRec := role "rec"
def nrStep (g : Log) (f : Nat) (r : Str) (z : Str × List Pt) : Option (Str × List Pt) :=
  (dig g 1 rRec r).bind fun y => (dig g 1 rNr (le 4 f ++ z.1 ++ y.1)).map fun u => (u.1, u.2 ++ y.2 ++ z.2)
/-- nr of the records, newest first. -/
def nrOf (g : Log) (pid : Str) : List Str → Option (Str × List Pt)
  | [] => dig g 1 rNr (zf 32 pid)
  | r :: rs => (nrOf g pid rs).bind (nrStep g rs.length r)
end ByteValidator
