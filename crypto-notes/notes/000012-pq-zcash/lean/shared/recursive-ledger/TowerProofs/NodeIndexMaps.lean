/-! Index maps of the built node: from round order (first coin = lowest bit) to the places of the code. -/
namespace TowerProofs.IndexMaps
def brev : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 * 2 ^ n + brev n (x / 2)
/-- block number of inner index a < 512, group member al, unit-slot U -/
def blk (g a al U : Nat) : Nat := a / 8 % 2 + 2 * (a % 8) + 16 * (a / 16) + 512 * (al + 2 ^ g * U)
def ns (l : Nat) : Nat := if l % 3 = 0 then 2 else 0
def eN (ne e : Nat) : Nat := brev 4 (e / 2 ^ (ne - 4)) * 2 ^ (ne - 4) + brev (ne - 4) (e % 2 ^ (ne - 4))
/-- layers: instance (i, d, e), slot s -/
def plL (g ne neu l i d e s : Nat) : Option Nat :=
  if eN ne e / 2 ^ g < neu then some (blk g (i + 4 * d) (eN ne e % 2 ^ g) (4 * (eN ne e / 2 ^ g) + brev (ns l) s)) else none
def unit (C H e0 h0 u : Nat) : Option Nat := if u < 2 * C then some (4 * (e0 + u / 2) + u % 2) else if u < 2 * C + H then some (h0 + (u - 2 * C)) else none
/-- K lane: client j, block c = (9 inner bits, ub unit bits, slot bit) -/
def plK (g C H ub j c : Nat) : Option Nat :=
  (unit C H 0 (4 * C) (2 * brev ub (c / 512 % 2 ^ ub) + c / 2 ^ (9 + ub))).map (blk g (brev 9 (c % 512)) (brev g j))
/-- leaf lane (one lane, a = 2^(ln - g - 3) groups): client j, block c = (6 pair bits, ub unit bits, slot bit) -/
def plF (g ln C H ub j c : Nat) : Option Nat := let k := brev ln j
  (unit C H (k / 2 ^ (g + 3) * C) (4 * C * 2 ^ (ln - g - 3) + k / 2 ^ (g + 3) * H) (2 * brev ub (c / 64 % 2 ^ ub) + c / 2 ^ (6 + ub))).map
    (blk g (k % 8 + 8 * brev 6 (c % 64)) (k / 8 % 2 ^ g))
/-- first slot of the row of slot p; cls s = first slot of the rows of size 2^s -/
def row (cls : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => p
  | s + 1 => if p < cls s then p / 2 ^ (s + 1) * 2 ^ (s + 1) else row cls p s
def go (i : Nat) : Nat := [2, 1, 0, 5, 4, 3, 7, 6].getD i 0
def pick {α} (d : α) (r : List α) (l : List Nat) : List α := l.map (r.getD · d)
def ug (u : Nat) : Nat := brev 3 (u / 32 % 8) + 8 * brev 3 (u % 8)
def uc (u : Nat) : Nat := brev 3 (u / 256) + 8 * brev 2 (u / 8 % 4)
/-- strata: (top, free bits) of the queries, largest group first -/
def strata (t dp : Nat) : List (Nat × Nat) := (List.range 11).reverse.flatMap fun g => if t.testBit g then (List.range (2 ^ g)).map fun j => (j * 2 ^ (dp - g), dp - g) else []
end TowerProofs.IndexMaps
