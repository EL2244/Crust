import Acceptance.WalletRows.Fill
/-! `fill2`: the variant of `fill` in which the unread bits of reads are 0, but sides and top at 1408 (rowsK). -/
namespace ByteValidator
open Row
def topRow2 (g : Nat → B2) (f β x : Nat) : Nat → B2 := andRow 64 (fun j => g (1280 + j) + 1 + cy (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j)
  (fun j => g (1344 + j) + cy (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j) (fun j => if j = x ∧ β ≤ f then 1 else 0)
  fun j => if j < 343 then preB (fun i => if i = x ∧ β ≤ f then 1 else 0) j else 0
def cutRow (m : Nat) (y y' : Nat → B2) : BRow := tab 1600 fun n => if n < m then y n else y' (n - m)
def stripR2 (d : Str) (f β : Nat) (r : Gap) (om : Nat → B2) : Array BRow := let g := cutRow 1408 (tbB (glue0 d f β)) fun n => if n < 19 then b2B (r.p n).1 else tbB r.x (n - 19)
  let I := tab 1088 (tbB (readIn d f r 2))
  tab 92 fun q => if q < 88 then callRow (stOfB (tbB (readIn d f r (q / 4))) 1088) (q % 4) (b2B (if q / 4 = 2 then r.t = 2 else 2 < q / 4 && (r.p (q / 4 - 3)).1))
    (b2B (q / 4 = 2 && r.t = 1)) (om (q / 4)) else if q = 88 then g else if q = 89 then cutRow 1536 (gapRow (I[·]!) (fun j => g[1024 + max j 1]! + tbB 1 j) r.t) fun _ => 0
    else cutRow 1536 (topRow2 (g[·]!) f β r.x) fun _ => 0
variable (n : Nat) (c : Cfg) (x : Stmt) (po : Nat) (w : Wit) (s : Seat) (z : More)
def strips2 (v : Row → Nat → B2) : Array (Array BRow) := tab (64 + 2 * n) fun q => if q < 64 then strip0 v (selP z) q else let j := (q - 64) / n
  stripR2 (le 128 (fldB (v (bx (7 + 49 * j + 7) 0)) 0 1024)) ((q - 64) % n) (w.ins j).b (gapOf x w z j ((q - 64) % n))
    fun i => if q < 80 ∧ i < 16 then v (bx 118 0) (16 * i + (q - 64)) else 0
def fill2 : Array (Array BRow) := let pu := val x.pubs; let V := #[(valI c w s 0).toArray, (valI c w s 1).toArray, (valG x w s z).toArray]
  let P := #[tab 40 (pairV c w z 0), tab 40 (pairV c w z 1)]; let a := runS (fsteps (linB ())) (baseB pu po V P); strips2 n x w z (rdv (baseB pu po V P) a)
end ByteValidator
