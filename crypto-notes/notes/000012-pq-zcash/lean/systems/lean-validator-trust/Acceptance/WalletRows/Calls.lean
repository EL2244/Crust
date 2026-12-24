import Acceptance.WalletRows.HonestProver
/-! The inputs of all permutation calls of an item: those of its strings, and four calls that hold hints. -/
namespace ByteValidator
open ReferenceRows
def colStrs (cs : Nat → Str) (D p : Nat) : List Str := cs p :: rng D fun l =>
  [two 29 (l + 1) (tn 29 (H ∘ cs) l (2 * (p / 2 ^ (l + 1)))) (tn 29 (H ∘ cs) l (2 * (p / 2 ^ (l + 1)) + 1))]
def GS.c1d (b : GS) (x : Stmt) : Str := b.key ++ (x.nx ++ (b.po ++ H b.rt))
def GS.strs (b : GS) (x : Stmt) (pl : Nat → Nat) : List Str := b.rt :: (rng 40 (fun q => colStrs b.cs 10 (pl q)) ++ (rng 7 (fun i => rng 4 fun h => [b.sh x i h]) ++
  rng 6 fun i => [b.ms x (i + 1), two 12 0 (sl (b.c1d x) (64 + 64 * i) 64) []]))
def AS.strs (a : AS) (pc : Str) (x : Stmt) (pl : Nat → Nat) : List Str :=
  a.rt pc :: a.c pc x 0 :: a.ms x 1 :: a.c pc x 1 :: a.ms x 2 :: a.c pc x 2 :: rng 37 fun q => colStrs a.cs 4 (pl q)
def hlane (h : Nat → F) (j : Nat) : UInt64 := if j < 80 then if j % 2 = 0 then (h (j / 2)).lo else (h (j / 2)).hi else 0
def GS.hint (b : GS) (T : Tables) (i : Item) (G : GW) (q : Nat) : F := let p := G.w5 (tab 40 fun j => if j = q then 1 else 0)
  let u := b.cs (i.pl T)[q]!; let m1 := b.ms i.st 1; let m6 := b.ms i.st 6
  phiInv (sum T.ns (fun j => sym u (32 + 2 * j) * G.w[T.PC + 64 * T.NB * q + (8 + j)]!) +
    (sum 7008 (fun k => sym m6 (32 + 2 * k) * p[k]!) + sum 640 fun k => kw m1 k * p[7008 + k]!))
def callsOf (fl : Files Lib) (i : Item) (b : GS) (e : AS) : List St := let T := fl.tb; let h := tab 40 (b.hint T i (T.gw T.pre i))
  rng 4 (fun m => [.ofFn fun l => hlane (h[·]!) (25 * m + l)]) ++
  (b.strs i.st ((i.pl T)[·]!) ++ if i.pair then e.strs b.pc i.st ((apPlaces (i.ac.drop 1232))[·]!) else []).flatMap (sponge · |>.1)
/-- The strings of the device's reply y (all nodes of its tree) for statement x and pc; callsR gives the same calls from what the prover holds: statement, coins, the group's strings and y. -/
def replyStrs (pc : Str) (x : Stmt) (y : List Str) : List Str := let lf := fun p => y[3 + p]!; let rt := rtS pc lf 4
  let c0 := two 30 (x.g * 2 ^ 36 + 2 ^ 32) (y[0]! ++ x.m) (H rt); let m1 := msS 1 x.m y[1]!; let c1 := two 30 (2 * 2 ^ 32) (H c0) (H m1); let m2 := msS 2 x.m y[2]!
  rt :: c0 :: m1 :: c1 :: m2 :: two 30 (3 * 2 ^ 32) (H c1) (H m2) :: ((y.drop 1027).map (frame 28 0) ++
    rng 4 fun l => rng (2 ^ (9 - l)) fun j => [two 29 (l + 1) (tn 29 lf l (2 * j)) (tn 29 lf l (2 * j + 1))])
def callsR (T : Tables) (x : Stmt) (co : Str) (b : GS) (y : List Str) : List St := let i : Item := ⟨x, co, []⟩; let h := tab 40 (b.hint T i (T.gw T.pre i))
  rng 4 (fun m => [.ofFn fun l => hlane (h[·]!) (25 * m + l)]) ++ (b.strs x ((i.pl T)[·]!) ++ replyStrs b.pc x y).flatMap (sponge · |>.1)
end ByteValidator
