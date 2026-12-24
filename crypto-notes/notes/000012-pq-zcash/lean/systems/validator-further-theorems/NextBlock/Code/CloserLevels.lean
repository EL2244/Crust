import NextBlock.Code.CloserFrame
import NextBlock.Code.CloserSwitch
/-! The closer's levels: encoder, last level, inner levels. Word I of row r lies at B I + r. -/
namespace ByteValidator.PP
open SealLevels
def pad (n : Nat) (a : V) : V := tab n fun i => if i < a.size then a[i]! else 0
/-- The B rows at the points om (2^n c + i); the coefficients of one row from its values there. -/
def fft (B : Nat) : Nat → Nat → V → V
  | 0, _, a => a
  | n + 1, c, a => let h := B * 2 ^ n; let t := om (2 * c); let lo := tab h fun i => a[i]! + t * a[h + i]!
    fft B n (2 * c) lo ++ fft B n (2 * c + 1) (tab h fun i => lo[i]! + a[h + i]!)
def ifft : Nat → Nat → V → V
  | 0, _, y => #[y[0]!]
  | n + 1, c, y => let h := 2 ^ n; let A := ifft n (2 * c) y; let f := vadd A (ifft n (2 * c + 1) (cut y h h)) h; let t := om (2 * c)
    tab h (fun i => A[i]! + t * f[i]!) ++ f
def colW (B w k : Nat) (T : V) (x : F) : V := let xt := Xt x 1 (lg k); tab w fun r => sum k fun I => T[B * I + r]! * xt[I]!
def invB (m i : Nat) : Nat × Nat := let e := m / 2 * 2; if i < 16 * e then (i % (4 * e) / 4, 4 * (i % 4) + i / (4 * e)) else (e, 4 * (i % 4) + (i - 16 * e) / 4)
def plc (w : Nat) : List (Nat × Nat) := (List.range (16 * w)).map fun i => let z := invB (min 16 (w - 16 * (i / 256))) (i % 256); (16 * (i / 256) + z.1, z.2)
def colB (P : List (Nat × Nat)) (w : Nat) (U : V) (o : Nat) : Str := let W := tab w fun r => (tfi U[o + r]!).bytes.toArray; P.map fun z => W[z.1]!.getD z.2 0
/-- n sum rounds, with their coins. -/
def ipc : Nat → V → V → PP (List F × V × V)
  | 0, a, b => pure ([], a, b)
  | n + 1, a, b => say (ipMsg a b) fun _ => round fun c => let x := c[0]!; (ipc n (fold x a) (fold x b)).bind fun r => pure (x :: r.1, r.2)
/-- Four coefficients a word. -/
def pack4 (c : V) (j : Nat) : F := sum 4 fun l => c[4 * j + l]! * F.xb l
/-- The left side of passA. -/
def lhsA (w lm H : Nat) (a : V) (q : Nat) (U : V) : F :=
  let mu := 2 ^ lm; let k := mu * H; let np := (a.size - (2 * mu + w + k)) / 4; let o := 4 * np + 2 * mu
  let x := om q; let xt := Xt x 1 (lg k)
  let d := binvBatch (tab (np + 1) fun p => if p < np then x + a[p]! else sb x lm + a[o + w]!)
  trB (sum np (fun p => a[3 * np + p]! * ((horner a[np + p]! U w 0 + a[2 * np + p]!) * d[p]!)) +
    (dotAt a (4 * np) xt 0 mu * dotAt a o U 0 w + dotAt a (4 * np + mu) xt 0 mu) * d[np]!)
variable (L : XL)
def treeP (B l : Nat) (T : V) : Tb := let m := lg L.k; let P := plc L.w; let T' := pad (B * 2 ^ m) T
  ⟨l, L.N, 16 * L.w, fun q => colB P L.w (colW B L.w L.k T (om q)) 0, m + 3, fun c =>
    let t := (tab 8 fun s => Task.spawn fun _ => let y := fft B m (8 * c + s) T'; tab (2 ^ m) fun i => colB P L.w y (B * i)).map Task.get
    tab (2 ^ (m + 3)) fun i => t[i / 2 ^ m]![i % 2 ^ m]!⟩
def lastP (j : Nat) (T : V) (cl : PP V) : PP Unit := let mu := 2 ^ L.lm; let B := 2 ^ lg L.w; let m := lg L.k
  root (treeP L B (j + 1) T) fun _ => round fun co => let vl := tab L.np fun p => horner co[L.np + p]! (colW B L.w L.k T co[p]!) L.w 0
  say vl fun _ => cl.bind fun W => (ipc (lg L.w) W T).bind fun o => (ipc L.lm o.2.1 o.2.2).bind fun y => say y.2.2 fun _ => round fun z =>
  let vp := colW mu mu L.H o.2.2 z[0]!; say vp fun _ => round fun ga => let Y := o.1.toArray; let eY := eqt (Y[·]!) 1 (lg L.w); let pr := mulN L.lm (cut ga L.np mu) vp
  let a := co ++ vl ++ ga ++ (tab mu fun i => pr[i]! + z[0]! * pr[mu + i]!) ++ tab L.w (eY[·]!) ++ z ++ tab (L.k - 1) fun _ => 0
  let u := fft B m 0 (pad (B * 2 ^ m) T); let g := ifft m 0 (tab (2 ^ m) fun q => lhsA L.w L.lm L.H a q (cut u (B * q) L.w))
  send ((((List.range (L.k / 4)).map fun j => tfi (pack4 g j)).flatMap F.bytes).take (16 * (L.k / 4) - 4)) fun _ => round fun _ => pure ()
/-- The table at point p, from coordinate i on; differences along the lowest bit. -/
def vals (co : V) (i : Nat) (T : V) : V := tab 7 fun p => dot (eqt (fun b => co[p * L.sc + i + b]!) 1 (L.sc - i)) T T.size
def dif (a : V) : V := tab (a.size / 2) fun i => a[2 * i]! + a[2 * i + 1]!
def foldsP (co : V) : Nat → Nat → V → V → PP (V × V × V)
  | 0, _, W, T => round fun x => pure (x, fold x[0]! W, fold x[0]! T)
  | h + 1, i, W, T => round fun x => let W := fold x[0]! W; let T := fold x[0]! T
    say (ipMsg W T) fun _ => say (vals L co (i + 2) (dif T)) fun _ => foldsP co h (i + 1) W T
def tailP (co chi W T : V) : PP (V × V) := say (tab (4 * L.t3) fun i => (colW 1 1 L.k T (chi[1 + i / 4]!.frob (32 * (i % 4))))[0]!) fun _ => round fun wt =>
  let e := tab 7 fun p => eqt (fun b => co[p * L.sc + 4 + b]!) 1 (L.sc - 4)
  (ipc L.lm (tab L.k fun I => W[I]! + sum 7 fun p => wt[p]! * e[p]![I]!) T).bind fun y => say y.2.2 fun _ => round fun zz => pure (y.1.toArray, zz)
def nw : Nat := (L.k + 4 * 2 ^ L.lm + 8) / 4
/-- nw words f, laid as the table of M. -/
def lay (M : XL) (B : Nat) (f : V) : V := tab (B * M.k) fun x => let J := M.k * (x % B) + x / B; if J < nw L then f[J]! else 0
def upW (zz T : V) : V := let m := lg (4 * nw L); let u := fft 1 m 0 (pad (2 ^ m) T)
  let g := ifft m 0 (tab (2 ^ m) fun q => trB (L.lam zz (om q) * u[q]!)); tab (nw L) (pack4 g)
def handP (M : XL) (B : Nat) (y chi zz ψ : V) : PP V := round fun q => let qs := pts q L.t L.t L.N; let m := lg (4 * nw L)
  let Q : List Eqn := ⟨1, zz[0]!, L.lm⟩ :: ((List.range L.t3).map (fun s => ⟨q[L.t + (L.t + 1) / 2 + s]!, chi[1 + s]!, 0⟩) ++ (List.range L.t).map fun i => ⟨q[i]!, om qs[i]!, 0⟩)
  let wt := Q.foldr (fun E o => vadd (tens (E.p y) (E.q y) E.c m) o (4 * nw L)) (tab (4 * nw L) fun _ => 0)
  let A := tab 4 fun i => let f := frobT (32 * (4 - i)); tab (nw L) fun J => sum 4 fun j => THS[j]! * appLin f wt[4 * J + j]!
  (swP 2 32 (tab 4 fun i => dot A[i]! ψ (nw L))).bind fun sg => pure (lay L M B (tab (nw L) fun J => sum 4 fun i => sg[i]! * A[i]![J]!))
def innerP (M : XL) (B j : Nat) (T : V) (cl : PP V) (up : V → PP V → PP Unit) : PP Unit :=
  root (treeP L 16 (j + 1) T) fun _ => round fun co => say (vals L co 0 T) fun _ => say (vals L co 1 (dif T)) fun _ => cl.bind fun W =>
  say (ipMsg W T) fun _ => (foldsP L co 3 0 W T).bind fun f => (tailP L co f.1 f.2.1 f.2.2).bind fun t => let ψ := upW L t.2 f.2.2
  up (lay L M B ψ) (handP L M B t.1 f.1 t.2 ψ)
def rowsB (top : XL) (l : List XL) : Nat := if l.isEmpty then lg top.w else 4
def levelsP (top : XL) : List XL → Nat → V → PP V → PP Unit
  | [], j => lastP top j
  | L :: ls, j => fun T cl => innerP L (ls.headD top) (2 ^ rowsB top ls) j T cl (levelsP top ls (j + 1))
/-- The prover of SealLevels.back, on the calls In, after the prover p of the front. -/
def backP (sites : Nat) (front : Nat → XP Front) (p : Nat → PP Unit) (In : Nat → St) : PP Unit := match xents.find? (sites ≤ ·.J) with
  | none => pure ()
  | some E => let R := rowsB E.top E.ins; let T := tableOf E R In
    levelsP E.top E.ins 0 T (along (fun a _ => firstP E R In T a) (front (lg E.J)) (p (lg E.J)))
end ByteValidator.PP
