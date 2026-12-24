import Acceptance.WalletRows.HonestProver
/-! The honest prover of all groups of a form, octet by octet, on all 2^32 nonces. -/
namespace ByteValidator
/-- Statement, ports, key, salted columns, message i on the coins so far. -/
structure Gr where
  (x : Stmt) (po : Nat) (key : Str) (col : Nat → Str) (msg : Str → Nat → Str)
  deriving Inhabited
def Gr.gs (T : Tables) (y : Gr) (co : Str) (sib : Nat → Nat → Str) (no : Nat → Nat) : GS :=
  ⟨y.key, le 1696 y.po, le 112 (y.po / 2 ^ 13568), y.col, fun i => y.msg (co.take (SealProver.upto T i)) i, sib, no⟩
/-- The same group; message i on s is computed now, once. -/
def Gr.keep (s : Str) (i : Nat) (y : Gr) : Gr := let m := y.msg s i; {y with msg := fun t j => if j = i ∧ t = s then m else y.msg t j}
namespace SealProver
def nd (i : Nat) (lf : Nat → Str) : Nat → Nat → Str
  | 0, j => lf j
  | h + 1, j => H (two 31 (shw i h) (nd i lf h (2 * j)) (nd i lf h (2 * j + 1)))
def tip (i : Nat) (l r : Str) (n : Nat) : Str := two 31 (shw i 2 + n) l r
def tl (no i : Nat) (s : Str) : Str := (H s).take 60 ++ (le 3 no ++ le 1 (i + 1))
variable (T : Tables)
def tryO (no i : Nat) (l r pre : Str) : Nat → Nat → Q (Option (Nat × Ans))
  | 0, _ => .done none
  | f + 1, n => let s := tip i l r n
    callQ 4 "q" (pre ++ tl no i s) (some ⟨0, [], s, [], [], none⟩) fun a => if good T i a then .done (some (n, a)) else tryO no i l r pre f (n + 1)
/-- The word of round i, from the word h of round 0; the eight words of an octet. -/
def wordAt (y : Gr) (co h : Str) : Nat → Str
  | 0 => h
  | i + 1 => H (two 30 ((i + 2) * 2 ^ 32) (wordAt y co h i) (H (msS (i + 1) y.x.nx (y.msg (co.take (upto T (i + 1))) (i + 1)))))
def lfA (Y : Array (Gr × Str)) (co : Str) (i j : Nat) : Str := Y[j]?.elim (zero 64) fun y => wordAt T y.1 co y.2 i
/-- Coins, stub, link, nonces; the groups. -/
def grindA (no : Nat) (hd : Str) (Y : Array (Gr × Str)) : Nat → Q ((Str × Str × Str × (Nat → Nat)) × Array (Gr × Str))
  | 0 => .done (([], [], zero 32, fun _ => 0), Y)
  | i + 1 => (grindA no hd Y i).bind fun (s, Y) => let Y := if i = 0 then Y else Y.map fun y => (y.1.keep (s.1.take (upto T i)) i, y.2)
    let l := nd i (lfA T Y s.1 i) 2 0; let r := nd i (lfA T Y s.1 i) 2 1
    (tryO T no i l r (hd ++ (s.2.2.1 ++ qs s.2.1 no i)) (2 ^ 32) 0).bind fun u => .done (u.elim s fun z =>
      (s.1 ++ (T.coin i z.2).getD [], s.2.1 ++ (H (tip i l r z.1)).take 60, lnk z.2, fun j => if j = i then z.1 else s.2.2.2 j), Y)
variable (n : Nat) (ys : Nat → Gr)
def octA (k : Nat) : Array (Gr × Str) := tab (min 8 (n - 8 * k)) fun j => let y := ys (8 * k + j); (y, H ((y.gs T [] default default).c y.x 0))
def octs : Nat → Q (List ((Str × Str × Str × (Nat → Nat)) × Array (Gr × Str)))
  | 0 => .done []
  | k + 1 => (octs k).bind fun l => let Y := octA T n ys k; let x := Y[0]!.1.x; (grindA T k (x.ty ++ (x.nx ++ x.nr)) Y 7).bind fun s => .done (l ++ [s])
end SealProver
/-- By group g < n: stub, coins, strings. -/
def formQ (T : Tables) (n : Nat) (ys : Nat → Gr) : Q (Nat → Str × Str × GS) := (SealProver.octs T n ys ((n + 7) / 8)).bind fun l => .done fun g => let (s, Y) := l[g / 8]!
  (s.2.1, s.1, Y[g % 8]!.1.gs T s.1 (fun i h => SealProver.nd i (SealProver.lfA T Y (s.1.take (SealProver.upto T i)) i) h (g % 8 / 2 ^ h ^^^ 1)) s.2.2.2)
end ByteValidator
