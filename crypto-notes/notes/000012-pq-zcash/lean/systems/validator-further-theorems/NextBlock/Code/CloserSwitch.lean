import NextBlock.Code.CloserProvers
import Validator.ValidatorParts.Front
/-! The closer's step with the switch and first table. -/
namespace ByteValidator.PP
open SealLevels
/-- s holds the values of the 2^m conjugate claims; the result is the verifier's weights. -/
def swP : Nat → Nat → V → PP V
  | 0, _, _ => pure #[1]
  | m + 1, e, s => say #[sum (2 ^ m) fun i => s[2 * i + 1]!.frob (e * 2 * i)] fun _ => round fun x =>
    (swP m (e * 2) (tab (2 ^ m) fun i => s[2 * i]! + x[0]!.frob (e * (2 ^ (m + 1) - 2 * i)) * s[2 * i + 1]!)).bind fun r =>
    pure (tab (2 * 2 ^ m) fun i => if i % 2 = 0 then r[i / 2]! else r[i / 2]! * x[0]!.frob (e * (2 ^ (m + 1) - 2 * (i / 2))))
def ptab {α : Type} (n : Nat) (f : Nat → α) : Array α := (tab n fun i => Task.spawn fun _ => f i).map Task.get
@[inline] def mz (a b : F) : F := if a = 0 then 0 else if a = 1 then b else a * b
def oi (x : F) : F := linMap OI x
def ln (x : F) (a b : V) : V := tab 2048 fun k => a[k]! + mz (a[k]! + b[k]!) x
/-- Eq rounds on the products of two rows a site; the rows at the point. -/
def eqQ : List F → Array (V × V) → PP (V × V)
  | [], t => pure t[0]!
  | _ :: r, t => let e := SealFront.eqL r; let h := 2 ^ r.length
    let m := ptab h fun i => let u := t[2 * i]!; let w := t[2 * i + 1]!
      (e[i]! * sum 2048 fun k => mz u.1[k]! w.2[k]! + mz w.1[k]! u.2[k]!, e[i]! * sum 2048 fun k => mz (u.1[k]! + w.1[k]!) (u.2[k]! + w.2[k]!))
    say #[oi (sum h (m[·]!.1)), oi (sum h (m[·]!.2))] fun _ => round fun c => let x := iota c[0]!
    eqQ r (ptab h fun i => let u := t[2 * i]!; let w := t[2 * i + 1]!; (ln x u.1 w.1, ln x u.2 w.2))
def stageP (r : V) (R : Nat → V × V) : PP Unit := (eqQ r.toList (ptab (2 ^ r.size) R)).bind fun w => (ips iota oi 9 w.1 w.2).bind fun u =>
  say (u.1.map oi) fun _ => round fun _ => pure ()
/-- Weight i times bit k, in row y at depth z; a form on all bits. -/
@[inline] def tm (U : V) (x : St) (y z i k : Nat) : F := if ubit x[k + 5 * y]! z then U[64 * (i + 5 * y) + z]! else 0
def dotB (U : V) (x : St) : F := sum 1600 fun n => if ubit x[n / 64]! (n % 64) then U[n]! else 0
/-- Entry 32 z + s: slots 0-14 are chi on x, 15-29 are a, b by row and number, 30 is the linear part. -/
def rows (U : V) (x : St) (lo : F) (a : Nat → Nat → Nat → Bool) (b : Nat → Nat → Nat → F) : V × V :=
  (tab 2048 fun n => let s := n % 32; let z := n / 32; .ofBool (if s < 15 then ubit x[2 * (s % 3) + 5 * (s / 3)]! z else if s < 30 then a (s / 3 - 5) (s % 3) z else n = 30),
    tab 2048 fun n => let s := n % 32; let z := n / 32; let j := s % 3
    if s < 15 then let t := tm U x (s / 3) z; if j = 0 then t 3 4 + t 4 1 else if j = 1 then t 0 1 + t 1 3 else t 2 3 else if s < 30 then b (s / 3 - 5) j z else if n = 30 then lo else 0)
def nsS (y : St) : St := let c := chi y; .ofFn fun j => if j.1 % 5 = 4 then y[j.1 - 3]! &&& ~~~y[j.1 - 1]! else c[j.1]!
def g0 : Sg := ⟨#[], 0, .replicate 32 0, .replicate 64 0, .replicate 64 0, 1⟩
def towerP (l : Nat) (In : Nat → St) : Nat → Front → PP Unit
  | 0, _ => pure ()
  | d + 1, a => let T := LiTV a.UB; let A := g0.na a.UF; let B := g0.ny T; let C := g0.nn T
    along (fun s _ => let U := LTV (s.na a.UF); let M := s.nn T; let Y := s.ny T; let A := g0.na U; let B := g0.nb M Y
      along (fun s' _ => towerP l In d ⟨s'.v, s'.r, s'.nb M Y, LTV (s'.na U)⟩) (stage l s.r (s.v + urc U (3 + 2 * d + 1))) (stageP s.r fun c =>
        let x := lin (st (In c) (3 + 2 * d + 1)); let y := mid (In c) (3 - d)
        rows U x (dotB A x + dotB B y) (fun r j z => ubit y[(if j = 0 then 1 else j + 2) + 5 * r]! z) fun r j z => let t := tm M y r z
          if j = 0 then t 0 2 else if j = 1 then t 1 2 + t 2 4 + t 4 1 else t 3 0))
      (stage l a.r (a.v + (urc a.UF (3 + 2 * d + 2) + if d < 3 then urc a.UB (3 - 1 - d) else 0))) (stageP a.r fun c =>
        let x := lin (st (In c) (3 + 2 * d + 2)); let y := mid (In c) (3 - d); let n := nsS y
        rows a.UF x (dotB A x + (dotB B y + dotB C n)) (fun r j z => ubit y[2 * j + 5 * r]! z) fun r j z => let t := tm T n r z
          if j = 0 then t 2 4 + t 4 1 else if j = 1 then t 1 3 else t 0 4 + t 3 0)
/-- The cell and the run of 16 sites of word x. -/
def cellOf (g R x : Nat) : Nat := 2 ^ g * (x % 2 ^ R) + x / 2 ^ R % 2 ^ g
def runOf (g R k x : Nat) : Nat := k / 2 ^ g * (cellOf g R x / 200) + x / 2 ^ R / 2 ^ g
/-- Word I of row r at 2^R I + r. -/
def tableOf (E : XE) (R : Nat) (In : Nat → St) : V := let L := E.ins.headD E.top; let M := ptab E.J fun s => mid (In s) 3
  tab (2 ^ R * L.k) fun x => if x % 2 ^ R < L.w then let n := 8 * (cellOf E.g R x % 200); let s := 16 * runOf E.g R L.k x
    let y := tab 16 fun u => (if s + u < E.J then M[s + u]! else mid (In (s + u)) 3)[n / 64]!
    sum 128 fun j => if ubit y[j / 8]! (n % 64 + j % 8) then TF[j]! else 0 else 0
/-- The two factors of the weights of conjugate e. -/
def conjW (J : Nat) (U eu S : V) (e : Nat) : V × V := let U := U.map (·.frob e); let eu := eu.map (·.frob e)
  let kp := tab 8 fun b => sum 16 fun u => eu[u]! * DB[8 * u + b]!
  (tab 200 fun i => dotAt kp 0 U (8 * i) 8, tab (J / 16) fun x => S[x]!.frob e)
def wAt (E : XE) (R k : Nat) (c : V × V) (x : Nat) : F := let s := runOf E.g R k x; if s < E.J / 16 then c.1[cellOf E.g R x % 200]! * c.2[s]! else 0
def firstP (E : XE) (R : Nat) (In : Nat → St) (T : V) (a : Front) : PP V := let k := (E.ins.headD E.top).k; let I := ptab (2 ^ lg E.J) In
  along (fun a _ => let U := vadd a.UF a.UB 1600; let eu := eqt (a.r[·]!) 1 4; let S := eqt (fun b => a.r[4 + b]!) 1 (lg E.J - 4)
    let c := ptab 128 fun i => conjW E.J U eu S (128 - i)
    (swP 7 1 (ptab 128 fun i => let u := c[i]!; sum (2 ^ R * k) fun x => wAt E R k u x * T[x]!)).bind fun sg =>
    pure (ptab (2 ^ R * k) fun x => sum 128 fun i => sg[i]! * wAt E R k c[i]! x)) (tower (lg E.J) 4 a) (towerP (lg E.J) (I[·]!) 4 a)
end ByteValidator.PP
