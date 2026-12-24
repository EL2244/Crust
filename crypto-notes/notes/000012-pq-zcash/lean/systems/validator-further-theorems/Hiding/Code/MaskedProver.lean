import Acceptance.WalletRows.WalletRows
/-! The group's prover with masks, and the simulator. b j c i: coordinate i of component c of row j (slot j + 8). -/
namespace ByteValidator.Mk
open ApprovalWords SealProver
abbrev Bits := Nat → Nat → Nat → Bool
abbrev Tp := Fin (2 ^ 28) → Fin 2
def Tp.at (τ : Tp) : Bits := fun j c i => τ (.ofNat _ (2 ^ 17 * j + 2 ^ 11 * c + i)) == 1
def xr (a b : Bits) : Bits := fun j c i => a j c i ^^ b j c i
variable (T : Tables) (x : Stmt) (b : Bits) (po : Nat)
/-- Wide row u is free on these coordinates. -/
def rng (u i : Nat) : Bool := u = 0 || if u = 1 then i < T.DL else if u < 7 then i < 63 else if u < 12 then 63 ≤ i && i < 94 else 94 ≤ i && i < T.DL
def cell (j : Nat) : Bool := 56 ≤ j && j - 56 < T.g.size
def free : Bits := fun j c i => if j < 8 ∨ j = 54 then true else if j < 54 then c < 16 || (wideIx (j + 8) c).any fun n => rng T (n / 128) i else cell T j && i < 20
/-- Coordinate 20 of cells, off the word. -/
def spare : Bits := fun j c i => cell T j && i = 20 && !(j < 56 + T.nO && c < 16)
def on (m : Bits) (τ : Tp) : Bits := fun j c i => m j c i && τ.at j c i
/-- The word y at coordinate 12 of wide row u; coordinate i of wide row u. -/
def put (u : Nat) (y : F) : Bits := let z := phiInv y; fun j c i => i = 12 && (wideIx (j + 8) c).any fun n => n / 128 = u && z.bit (n % 128)
def wide (u i : Nat) : F := sum 56 fun j => sum 64 fun c => (wideIx (j + 8) c).elim 0 fun n => if n / 128 = u && b j c i then ZE[n % 128]! else 0
def QW : Array V := tab 16 fun u => tab T.DL (wide b (u + 1))
def v0 (Q : Array V) (r s t : F) : V := let w := tab 15 fun e => [r, s, t][e / 5]!.pow (e % 5 + 1)
  tab T.DL fun i => Q[0]![i]! + sum 15 fun e => w[e]! * Q[e + 1]![i]!
def psi (v : V) (r s t : F) : F := let a := (lag r 64)[0]!; let c := (lag s 32)[0]!; let d := (lag t T.m3)[0]!
  dot v (Tables.geo (c * d) (r.pow 5) 62 ++ (Tables.geo (d * a) (s.pow 5) 30 ++ Tables.geo (a * c) (t.pow 5) T.m3)) T.DL
def grid (f : F → F → F → F) : F := sum 64 fun a => sum 32 fun c => sum T.m3 fun d => f (wt a) (wt c) (wt d)
/-- Free bits from the tape; one word closes the sum of Psi. -/
def mask (τ : Tp) : Bits := let m := on (free T) τ; let Q := QW T m; xr m (put 4 (grid T fun r s t => psi T (v0 T Q r s t) r s t))
def vm (r s t : F) : V := let v := vv T (fun j c i => cell T j && b j c i) r s t; let l := (lag t T.m3)[4 * T.be]!; tab 1624 fun i => v[i]! + l * wide b 0 i
def Ph (Q : Array V) (c : V) (r s t : F) : F := let A := T.aw T.pre ⟨#[], #[], c, #[], #[], r, s, t, 0, 0⟩ x; let v := vm T b r s t
  let e := tab 1664 fun n => (entIx n).elim 0 (v[·]!)
  sum 1664 (fun n => e[n]! * T.awAt A (T.PAL + (n + 64) % 1664)) + gatesV e (tab 192 fun n => T.awAt A (T.PRC + n)) (tab 112 fun i => T.awAt A (T.PW + i)) +
    psi T (v0 T Q r s t) r s t
def msg (n : Cn) : Nat → Str
  | 2 => let Q := QW T b; let w := fit 9 fun a => sum 32 fun c => sum T.m3 fun d => Ph T x b Q n.c (wt a) (wt c) (wt d); wbs 316 (w[·]!)
  | 3 => let Q := QW T b; let w := fit 8 fun c => sum T.m3 fun d => Ph T x b Q n.c n.r0 (wt c) (wt d); wbs 156 (w[·]!)
  | 4 => let Q := QW T b; let w := fit 10 fun d => Ph T x b Q n.c n.r0 n.r1 (wt d); wbs T.NP3 (w[·]!)
  | 5 => let v := vm T b n.r0 n.r1 n.r2 ++ v0 T (QW T b) n.r0 n.r1 n.r2; wbs (1624 + T.DL) (v[·]!)
  | i => SealProver.msg T x b n i
/-- Columns less their salts; message i from the coins so far. -/
def shown : (Nat → Str) × (Str → Nat → Str) := (fun p => (col T b p).drop 32, fun co i => msg T x b (T.cn (co.take (upto T i))) i)
/-- The rows of the prover on the cells w, and of the simulator on the ports and the coins co. -/
def real (w : Bits) (τ : Tp × Tp) : Bits := xr (xr w (on (spare T) τ.2)) (mask T τ.1)
def start (co : Str) : Bits := let n := T.cn co; let A := T.aw T.pre n x; let z : Bits := fun _ _ _ => false; let p := kws (le 1808 po) 113
  let y := A.y0 + dot A.la p 113 + grid T (Ph T x z (QW T z) n.c); xr (put 4 y) (put 1 (n.r0.pow 3 * y))
def sim (co : Str) (τ : Tp × Tp) : Bits := xr (start T x po co) (mask T τ.1)
end ByteValidator.Mk
