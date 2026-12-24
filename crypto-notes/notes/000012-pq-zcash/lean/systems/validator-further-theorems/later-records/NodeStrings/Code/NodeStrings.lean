import Validator.ValidatorParts.More
/-! A node's strings: kind, count of blocks when written, data; newest first. 0 name, 1 mint, 2 coin made, 3 coin taken, 4 anchor, 5 record, 6 the rest. -/
namespace ByteValidator.NodeStrings
def ev (a : Byte) (n : Nat) (d : Str) : Str := a :: (le 4 n ++ d)
def tag (e : Str) : Byte := e.headD 0
def ht (e : Str) : Nat := val (sub e 1 4)
def dat (e : Str) : Str := e.drop 5
def cid (e : Str) : Str := (dat e).take 38
def sel (a : Byte) (L : List Str) : List Str := L.filter (tag · = a)
variable (c : Cfg)
def born (e : Str) : Nat := ht e - 1
/-- What a verdict may read after n blocks, coins apart. -/
def keep (n : Nat) (e : Str) : Bool := let a := tag e
  if a = 0 then live c n (c.era (born e)) else if a = 1 then n ≤ born e + c.delay else if a = 4 then n < ht e + c.life else a = 5 ∨ a = 6 ∧ n ≤ ht e
def hold (e : Str) (M : List Str) : List Str := if tag e = 2 then e :: M else if tag e = 3 then let i := dat e; M.filter (cid · ≠ i) else M
def held (L : List Str) : List Str := L.foldr hold []
def base (n : Nat) (L : List Str) : List Str := L.filter (keep c n) ++ held L
def upto (n : Nat) (L : List Str) : List Str := L.filter (ht · ≤ n)
def trim (n : Nat) (L : List Str) : List Str := L.filter (n < ht ·) ++ base c n (upto n L)
def mapOf {α : Type} (f : Str → α) (M : List Str) : Std.ExtHashMap Str α := M.foldr (fun e m => m.insert (cid e) (f (dat e))) ∅
/-- The strings of a move, oldest first; r is the height at which its coins are ripe. -/
def mvE (n r : Nat) (m : Nat × Move) : List Str := m.2.ids.map (ev 3 n) ++ ((m.2.coins m.1).zip m.2.out).map fun z => ev 2 n (z.1.1 ++ (le 8 z.1.2 ++ (le 9 r ++ z.2.drop 20)))
def worthOf (d : Str) : Nat := val (sub d 38 8)
def coinD (d : Str) : Nat × Nat × Str := (worthOf d, val (sub d 46 9), d.drop 55)
def pur (M : List Str) : Purse := (mapOf worthOf M, (M.map (worthOf ∘ dat)).sum)
end ByteValidator.NodeStrings
