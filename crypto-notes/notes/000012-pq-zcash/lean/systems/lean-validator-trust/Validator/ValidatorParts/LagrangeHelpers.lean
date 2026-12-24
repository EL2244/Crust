import Validator.ValidatorParts.Const
/-! More helpers: Lagrange weights, batch inverses, linear maps by byte tables. -/
namespace ByteValidator
/-- Inverses of all entries, by one inversion if none is 0. -/
def prefs (a : V) : Nat → V
  | 0 => #[1]
  | n + 1 => let p := prefs a n; p.push (p[n]! * a[n]!)
def backs (a p : V) : Nat → F → List F → List F
  | 0, _, o => o
  | n + 1, s, o => backs a p n (s * a[n]!) (s * p[n]! :: o)
def binvBatch (a : V) : V := let p := prefs a a.size; let t := p[a.size]!; if t = 0 then binv a else (backs a p a.size t⁻¹ []).toArray
/-- Lagrange weights at r on w(0..n-1); lagDen n does not read r. -/
def lagNum (r : Nat → F) (n : Nat) : V := let w := tab n wt; tab n fun i => let x := r i; prod n fun j => if j = i then 1 else x + w[j]!
def lagDen (n : Nat) : V := binvBatch (lagNum wt n)
def lagWith (d : V) (r : F) (n : Nat) : V := let u := lagNum (fun _ => r) n; tab n fun i => d[i]! * u[i]!
def lag (r : F) (n : Nat) : V := lagWith (lagDen n) r n
/-- Entry i < 2^n is Σ q b over the bits of i. -/
def spans (q : Nat → F) : Nat → V
  | 0 => #[0]
  | n + 1 => let e := spans q n; let y := q n; e ++ e.map (· + y)
def mkLin (im : V) : Array V := tab 16 fun p => spans (fun b => im[8 * p + b]!) 8
def appGo (t : Array V) : Nat → Nat → UInt64 → UInt64 → UInt64 → F
  | 0, _, _, l, h => ⟨l, h⟩
  | n + 1, p, w, l, h => let x := t[p]![(w &&& 255).toNat]!; appGo t n (p + 1) (w >>> 8) (l ^^^ x.lo) (h ^^^ x.hi)
/-- appLin (mkLin im) = linMap im -/
def appLin (t : Array V) (a : F) : F := let r := appGo t 8 0 a.lo 0 0; appGo t 8 8 a.hi r.lo r.hi
def PHI : Array V := mkLin ZE
def IOT : Array V := mkLin IO
def TFT : Array V := mkLin TF
/-- the table of a ↦ a^(2^n) -/
def frobT (n : Nat) : Array V := mkLin (tab 128 fun i => (F.xb i).frob n)
def SQT : Array V := frobT 1
def F32 : Array V := frobT 32
def F64 : Array V := frobT 64
def F96 : Array V := frobT 96
/-- w(0..65535) -/
def WT : V := spans (WC[·]!) 16
end ByteValidator
