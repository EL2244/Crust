import Authority.AuthorityProofs.LedgerInterface
import Validator.ValidatorParts.Pubs
import Acceptance.WalletRows.Full
import Validator.ValidatorParts.AesRounds
/-! The fill of a group's rows, as plain code (rowsFill proves that it meets the tables). -/
namespace ByteValidator
open Row
/-- A read: four keys, the gap t, the top x, the path p (side, sibling; true: we are the right child). -/
structure Gap where
  k : Nat → Str
  (t x : Nat)
  p : Nat → Bool × Str
/-- The key and salt ke, nu; the paths of the seat, of input j, and the read of input j in file f. -/
structure More where
  (ke nu : Str)
  sib : Nat → Str
  path : Nat → Nat → Bool × Str
  rd : Nat → Nat → Gap
def pairOf (p : Bool × Str) (u : Str) : Str × Str := if p.1 then (p.2, u) else (u, p.2)
def climb (t : Nat) (p : Nat → Bool × Str) (y : Str) : Nat → Str
  | 0 => y
  | n + 1 => let z := pairOf (p n) (climb t p y n); H (two t (n + 1) z.1 z.2)
def Gap.leaf (r : Gap) : Str := r.k 0 ++ r.k 1 ++ r.k 2 ++ r.k 3
def idle : Gap := ⟨fun i => if i = 0 then zero 32 else le 32 (2 ^ 256 - 1), 0, 0, fun d => (false, padN d)⟩
def InW.key (c : Cfg) (i : InW) : Str := if i.real then i.o.kx c else i.s
def Seat.pe (s : Seat) : Nat := if s.on then 2 ^ s.ps else 0
def upAt (p : Nat) (sib : Nat → Str) (y : Str) : Nat → Str
  | 0 => y
  | n + 1 => let z := upAt p sib y n; H (subc 2 (n + 1) (if p.testBit n then sib n else z) (if p.testBit n then z else sib n))
/-- Numbers of given widths in a row, least first; bit n of H's long output. -/
def cat : List (Nat × Nat) → Nat
  | [] => 0
  | z :: l => z.2 % 2 ^ z.1 + 2 ^ z.1 * cat l
def stream (s : Str) (n : Nat) : Bool := ((xof s (n / 8 + 1)).getD (n / 8) 0).1.testBit (n % 8)
def Fast.stream (s : Str) (n : Nat) : Bool := ubit (Nat.repeat perm (n / 1088) (sponge s).2)[n % 1088 / 64]! (n % 64)
@[csimp] theorem stream_eq_fast : @stream = @Fast.stream := by
  funext s n
  rw [stream, xof_bit _ (Nat.lt_succ_self _) (Nat.mod_lt _ (by decide)), Fast.stream, show n / 8 / 136 = n / 1088 by omega,
    show n / 8 % 136 / 8 = n % 1088 / 64 by omega, show 8 * (n / 8 % 8) + n % 8 = n % 64 by omega]
abbrev B2 := Fin 2
abbrev BRow := Array B2
def b2B (b : Bool) : B2 := if b then 1 else 0
def tbB (N j : Nat) : B2 := b2B (N.testBit j)
def fldB (y : Nat → B2) (s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => fldB y s n + 2 ^ n * (y (s + n)).1
def stOfB (y : Nat → B2) (m : Nat) : St := .ofFn fun l => .ofNat (fldB (fun n => if n < m then y n else 0) (64 * l.1) 64)
def bitB (a : St) (n : Nat) : B2 := b2B (ubit a[n % 1600 / 64]! (n % 64))
def Fop.evB (v : Row → Nat → B2) : Fop → B2
  | .lin l => l.foldr (fun a s => v a.1 a.2 + s) 0
  | .and a b => v a.1 a.2 * v b.1 b.2
  | .out r n j => bitB (perm (stOfB (v r) n)) j
  | .inv n z u => tbB (inv8 (Fin.ofNat 256 (fldB (fun t => v (ar n) (64 * t + z)) 0 8))).1 u
def rdv (β : Row → Nat → B2) (a : BRow) (r : Row) (n : Nat) : B2 := if isCell r then a[aix (r, n)]! else β r n
/-- The steps, by rising rank. -/
def runS (S : List (Atom × Fop)) (β : Row → Nat → B2) : BRow := let m := ranks S
  (S.mergeSort fun a b => m[aix a.1]! ≤ m[aix b.1]!).foldl (fun a z => let v := z.2.evB (rdv β a); a.set! (aix z.1) v) (.replicate 819200 0)
def baseB (pu po : Nat) (V P : Array (Array Nat)) : Row → Nat → B2
  | pub, n => tbB pu n
  | port, n => tbB po n
  | loc i j q, n => tbB (if q = 0 then V[j]![i]! else P[j]![i]!) n
  | _, _ => 1
def callRow (A : St) (s : Nat) (s1 s2 om : B2) : BRow := let a := mid A (3 * s); tab 1664 fun n =>
  if n < 1600 then bitB a n else if s = 0 then if n = 1663 then s1 else if n = 1662 then s2 else if n = 1620 then om else 0 else 0
def cy (x y : Nat → B2) : Nat → B2
  | 0 => 0
  | j + 1 => let c := cy x y j; c + (x j + c) * (y j + c)
def preB (e : Nat → B2) : Nat → B2
  | 0 => 0
  | j + 1 => preB e j + e j
/-- An AND row of two parts, the first of m bits. -/
def andRow (m : Nat) (p q p' q' : Nat → B2) (n : Nat) : B2 := let u := fun n => if n < m then p n else p' (n - m); let v := fun n => if n < m then q n else q' (n - m)
  if n < 512 then u n else if n < 1024 then v (n - 512) else u (n - 1024) * v (n - 1024)
def gapRow (I y : Nat → B2) (t : Nat) : Nat → B2 := andRow 256 (fun j => I (256 * t + j) + 1 + cy (fun j => I (256 * t + j) + 1) y j)
  (fun j => y j + cy (fun j => I (256 * t + j) + 1) y j) (fun j => y j + 1 + cy (y · + 1) (fun j => I (256 * t + (256 + j))) j)
  fun j => I (256 * t + (256 + j)) + cy (y · + 1) (fun j => I (256 * t + (256 + j))) j
def topRow (g : Nat → B2) (f β x : Nat) : Nat → B2 := andRow 64 (fun j => g (1280 + j) + 1 + cy (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j)
  (fun j => g (1344 + j) + cy (fun j => g (1280 + j) + 1) (fun j => g (1344 + j)) j) (fun j => if j = x ∧ β ≤ f then 1 else 0)
  (preB fun i => if i = x ∧ β ≤ f then 1 else 0)
def padRow (d : Str) (t i : Nat) : Nat := val d + 2 ^ 1024 * padw t i
def readIn (d : Str) (f : Nat) (r : Gap) : Nat → Nat
  | 0 => padRow d 10 f
  | 1 => padRow (H (frame 10 f d) ++ zero 64) 12 0
  | 2 => padRow r.leaf 24 0
  | i + 3 => let z := pairOf (r.p i) (climb 25 r.p (H (frame 24 0 r.leaf)) i); padRow (z.1 ++ z.2) 25 (i + 1)
def glue0 (d : Str) (f β : Nat) : Nat := val (d ++ (H (two 12 0 (H (frame 10 f d)) [])).take 32 ++ le 8 f ++ le 8 β)
/-- Row 4i + s of a read's strip; d is the key of the input, β its birth. -/
def stripR (d : Str) (f β : Nat) (r : Gap) (om : Nat → B2) : Array BRow := let g := tab 1600 (tbB (glue0 d f β)); let I := tab 1088 (tbB (readIn d f r 2))
  tab 92 fun q => if q < 88 then callRow (stOfB (tbB (readIn d f r (q / 4))) 1088) (q % 4) (b2B (if q / 4 = 2 then r.t = 2 else (r.p (q / 4 - 3)).1))
    (b2B (r.t = 1)) (om (q / 4)) else if q = 88 then g else if q = 89 then tab 1600 (gapRow (I[·]!) (fun j => g[1024 + max j 1]! + tbB 1 j) r.t)
    else tab 1600 (topRow (g[·]!) f β r.x)
def strip0 (v : Row → Nat → B2) (sel : Nat → Bool) (a : Nat) : Array BRow := tab 16 fun q => if q / 4 % 2 = 0 then tab 1600 (v (cell 0 a (q / 4) (q % 4) false))
  else callRow (stOfB (v (cell 0 a (q / 4 - 1) 0 false)) (if a < 59 then 1088 else 1600)) (q % 4) (b2B (sel (2 * a + q / 8))) 0 0
variable (n : Nat) (c : Cfg) (x : Stmt) (po : Nat) (w : Wit) (s : Seat) (z : More)
def swIn (j : Nat) : List (Nat × Nat) := let i := w.ins j; [(256, val (s.bl j)), (256, val i.o.nk), (256, val i.o.rcm), (256, val (i.key c)), (256, val i.o.a),
  (51, i.o.v), (12, i.b), (1, i.real.toNat), (512, val (w.ow j)), (51, w.v' j), (8, i.o.j), (5, 0)]
/-- 64 zero bytes and the short witness. -/
def sw : List (Nat × Nat) := [(512, 0), (512, val s.rt), (256, val w.th), (64, s.w), (64, s.cap), (64, s.lmax)] ++ (swIn c w s 0 ++ (swIn c w s 1 ++
  [(64, w.sm), (16, s.acc), (16, s.rem), (32, 0), (256, val w.th'), (64, w.sm'), (16, s.acc'), (16, s.rem'), (32, 0), (512, val s.Ds), (512, val s.hv),
  (384, val s.Y), (512, val s.uw), (512, val (z.sib 0)), (512, val (z.sib 1)), (512, val (z.sib 2)), (512, val (z.sib 3)), (256, val s.k),
  (16, s.pe), (16, s.tm), (96, 0)]))
def valI (j : Nat) : List Nat := let i := w.ins j
  [val (s.bl j), val i.o.nk, val i.o.rcm, val (i.key c), val i.o.a, i.o.v, i.b, i.real.toNat, val (w.ow j), w.v' j, i.o.j]
def valG : List Nat := [val s.rt, val w.th, s.w, s.cap, s.lmax, w.sm, val w.th', w.sm', s.acc', s.rem', val s.Ds, val s.hv, val s.Y, val s.uw, val (z.sib 0),
  val (z.sib 1), val (z.sib 2), val (z.sib 3), val s.k, s.pe, s.tm / 2, val z.ke, s.cap - x.fee, s.w - s.cap, s.lmax - x.l]
def pairV (j t : Nat) : Nat := let i := w.ins j; let q := pairOf (z.path j t) (climb 23 (z.path j) (wd (i.o.cm c) i.b) t); val (q.1 ++ q.2)
def selP (b : Nat) : Bool := isPath b && if b < 56 then (z.path 0 (b - 16)).1 else (z.path 1 (b - 65)).1
def gapOf (j f : Nat) : Gap := if (w.ins j).real ∧ (w.ins j).b ≤ f ∧ f < x.e then z.rd j f else idle
def baseOf : Row → Nat → B2 := baseB (val x.pubs) po #[(valI c w s 0).toArray, (valI c w s 1).toArray, (valG x w s z).toArray]
  #[tab 40 (pairV c w z 0), tab 40 (pairV c w z 1)]
def strips (v : Row → Nat → B2) : Array (Array BRow) := tab (64 + 2 * n) fun q => if q < 64 then strip0 v (selP z) q else let j := (q - 64) / n
  stripR (le 128 (fldB (v (bx (7 + 49 * j + 7) 0)) 0 1024)) ((q - 64) % n) (w.ins j).b (gapOf x w z j ((q - 64) % n))
    fun i => if q < 80 ∧ i < 16 then v (bx 118 0) (16 * i + (q - 64)) else 0
/-- All rows for n files, by strip 64h + a. -/
def fill : Array (Array BRow) := let pu := val x.pubs; let V := #[(valI c w s 0).toArray, (valI c w s 1).toArray, (valG x w s z).toArray]
  let P := #[tab 40 (pairV c w z 0), tab 40 (pairV c w z 1)]; let a := runS (fsteps (linB ())) (baseB pu po V P); strips n x w z (rdv (baseB pu po V P) a)
/-- Bit m of the cell (a, i, 4h + s); the bit that coefficient i < 1624 of a row holds. -/
def cellOf (F : Array (Array BRow)) (q : Nat × Nat × Nat) (m : Nat) : B2 := F[64 * (q.2.2 / 4) + q.1]![4 * q.2.1 + q.2.2 % 4]![m]!
def ie (i : Nat) : Nat := if i ≤ 20 then 1600 + i else if i ≤ 60 then 1539 + i else if i < 64 then 1600 + i else i - 64
end ByteValidator
