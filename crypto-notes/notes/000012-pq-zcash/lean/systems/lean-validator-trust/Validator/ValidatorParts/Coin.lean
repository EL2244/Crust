import Validator.ValidatorParts.RoundPoints
import Validator.ValidatorParts.Const
import Validator.ValidatorParts.Tab
/-! The coins of a group and of an approval, as bytes. -/
namespace ByteValidator
def sl (s : Str) (o n : Nat) : Str := (s.drop o).take n
/-- The list of strata after i swaps; the 24 strata drawn stay shut; the places opened. -/
def arrN (X : Nat → Nat) : Nat → Nat → Nat
  | 0, j => j
  | i + 1, j => let r := i + X i * (64 - i) / 2 ^ 32; arrN X i (if j = i then r else if j = r then i else j)
def shutOf (X : Nat → Nat) : List Nat := (List.range 24).map fun k => arrN X (k + 1) k
def places (a : Ans) : List Nat := let s := a.out 256 1; let w := tab 64 fun i => val (sl s (4 * i) 4); let d := shutOf fun k => w[40 + k]!
  ((List.range 64).filter (· ∉ d)).zipIdx.map fun z => 1024 * z.1 + w[z.2]! / 2 ^ 22
/-- The first of four words, from word k on, that meets p. -/
def first4 (y : Str) (k : Nat) (p : F → Bool) : Option Str := ((List.range 4).map fun i => sl y (16 * (k + i)) 16).find? fun w => p (F.word w 0)
def offAxis (n : Nat) (x : F) : Bool := let y := phi x; (List.range n).all fun i => wt i != y
namespace Tables
variable (T : Tables)
/-- What round i (from 0) adds to the coins; none: refused. -/
def coin : Nat → Ans → Option Str
  | 0, a => some (a.out 20480 1)
  | 1, a => some (a.out (16 * T.nv) 1)
  | 2, a => first4 (a.out 64 1) 0 (offAxis 64)
  | 3, a => first4 (a.out 64 1) 0 (offAxis 32)
  | 4, a => first4 (a.out 64 1) 0 (offAxis T.m3)
  | 5, a => let y := a.out (128 + 2 * T.nO) 1; (first4 y 1 (·.hi != 0)).map fun w => y.take 16 ++ (w ++ (y.drop 128 ++ a.out 10240 8))
  | _, a => some ((places a).flatMap (le 4))
def coins : Nat → List Ans → Option Str
  | _, [] => some []
  | i, a :: l => (T.coin i a).bind fun x => (coins (i + 1) l).map (x ++ ·)
/-- The length of the first six coins, and of all. -/
def n6 : Nat := 30800 + 16 * T.nv + 2 * T.nO
def nco : Nat := T.n6 + 160
end Tables
/-- The places, read back from the last 160 bytes of the coins. -/
def placesOf : Nat → Str → List Nat
  | 0, _ => []
  | n + 1, s => val (s.take 4) :: placesOf n (s.drop 4)
def rQa := role "q a"
/-- The coins of the approval of x. -/
def acOf (g : Log) (aty : Str) (x : Stmt) : Option Str :=
  ([416, 816, 222].zipIdx.foldlM (m := Option) (fun (u : Str × Str × Str) (z : Nat × Nat) => do
    let d := u.2.1 ++ sl x.as (60 * z.2) 60
    let a ← g (← gb g 4 rQa (aty ++ x.m ++ u.1 ++ le 4 (z.2 + 1) ++ le 28 x.g ++ d)).1
    pure (lnk a, d ++ zero 4, u.2.2 ++ a.out z.1 1)) (zero 32, [], [])).map (·.2.2)
end ByteValidator
