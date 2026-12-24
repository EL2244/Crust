import LayoutCheckers.GateBitRowChecker
/-! The census of counters as a test on a circuit file with an untrusted certificate: a block has its control word unread, or is off, or has counter >> 54 ≠ 4. -/
set_option autoImplicit false
namespace CommitFirst.CounterCensusModel
open TowerField RowChecker CompiledCircuits LayoutChecks
abbrev Fm := List (Nat × K)
/-- the value of the form lies in the GF(2)-span of the words -/
abbrev Fa := Fm × List K
/-- kind, form, arguments, rows (4 R product, 4 R + 2 linear or 2 R + 1 sum of products; component, coefficient) -/
structure St where
  k : Nat
  (f a : Fm)
  rs : List (Nat × Nat × K)
variable (b : ByteArray) (O : Array Nat) (k : Nat)
def nr (l : List Nat) : Nat := min (l.foldl (fun m s => max m (wd b O[s]! * k + wd b O[32 + s]!)) 0) 1048576
def rowAt (x : Nat) : Row := let M := fun s => matC b O k s (x / 2)
  if x % 2 = 0 then if x / 2 < nr b O k [0, 1, 2] then mulR (M 0) (M 1) (M 2) else ⟨[], []⟩ else if x / 2 < nr b O k [3] then ⟨[], M 3⟩ else ⟨[], []⟩
/-- the sums of products -/
def rowSum (x : Nat) : Row := let M := fun s => matC b O k s x
  if x < nr b O k (8 :: List.range' 16 16) then ⟨(List.range 8).map fun i => (M (16 + i), M (24 + i)), M 8⟩ else ⟨[], []⟩
def rowAll (x : Nat) : Row := if x % 2 = 0 then rowAt b O k (x / 2) else rowSum b O k (x / 2)
variable (row : Nat → Row) (al : Nat)
def po : Row → Lc := pol 168 fun _ => false
def imp (rs : List (Nat × Nat × K)) (q : Row) : Bool := let R := rs.map fun x => (row x.1, x.2)
  small 2147483648 q && R.all (small 2147483648 ·.1) && norm (po q ++ R.flatMap fun x => scale (kT x.2.2) (cp (co x.2.1) (po x.1))) = []
def bits (m : K) : List K := ((List.range 64).filter m.getLsbD).map (.twoPow 64)
/-- what must follow from the rows, and the fact; blocks below al have the adder -/
def ask (F : Array Fa) (s : St) : Row × Fa := let g := fun i => F.getD i ([], []); let x := s.a.headD (0, 0); let y := (s.a.getD 1 (0, 0)).1; let n := 256 * (x.1 / 2)
  if s.k = 0 then (mulR (kl s.f) (kl ((168, x.2) :: s.f)) [], s.f, [x.2]) else
  if s.k = 1 then (mulR (kl (g x.1).1) (kl (g y).1) (kl s.f), s.f, (g x.1).2.flatMap fun u => (g y).2.map (kmul u)) else
  if s.k = 2 ∨ al ≤ x.1 / 2 then (eqR (kl s.f) (s.a.flatMap fun e => scale (kT e.2) (kl (g e.1).1)), s.f, (s.a.flatMap fun e => (g e.1).2.map (kmul e.2)).eraseDups) else
  (eqR (var (n + 188 + x.1 % 2)) (kl [(168, x.2)]), if s.k = 3 then ([(n + 192, 1)], bits x.2) else ([(n + 192, 1), (n + 189 - x.1 % 2, 1)], bits (~~~x.2)))
def facts (l : List St) (F : Array Fa) : Array Fa := l.foldl (fun F s => let q := ask al F s; F.push (if imp row s.rs q.1 then q.2 else ([], []))) F
/-- the bits m of column c are not those of v -/
def avoids (f : Fa) (c : Nat) (m v : K) : Bool := let k := (f.1.getD 1 (0, 0)).2; f.1 = [(c, 1), (168, k)] && k &&& m ≠ v && f.2.all (· &&& m = 0)
def off (idle : Nat → Bool) (c : Nat) : Bool := c % 256 = 167 && idle (c / 256)
/-- The test; l, ix, idle are advice -/
def cenOk (cap : Nat) (l : List St) (ix : Nat → Nat) (idle : Nat → Bool) : Bool := let O := offs b; let k := 2 ^ min (wd b 4) 13; let F := facts (rowAll b O k) al l #[]
  ([[0, 1, 2], [3], 8 :: List.range' 16 16].all fun l => let n := nr b O k l; l.all fun s => n.all fun R _ => (matC b O k s R).all (!off idle ·.1)) &&
  cap.all fun j _ => idle j || let f := F.getD (ix j) ([], []); avoids f (256 * j + 166) 0xffc0000000000000 0x0100000000000000 || avoids f (256 * j + 167) 0x0100000000000000 0x0100000000000000
end CommitFirst.CounterCensusModel
