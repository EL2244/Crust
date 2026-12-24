import CommitFirst.DenseVerifierTests
import CommitFirst.ExecutableFront
import Std.Data.HashMap
/-! The front of the executable checker on the executable front's functions. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F)
open CompiledCircuits LayoutChecks
@[inline] def gt (a : A) (i : Nat) : F := a.getD i 0
/-- f, with a table for its first values -/
@[inline] def mem (a : A) (f : Nat → F) (i : Nat) : F := if i < a.size then a[i]! else f i
def pw (a : F) (n : Nat) : F := n.repeat (· * a) 1
def th : F := ⟨0x8187d87b4f75eff8, 0xda7b3ea2b391b469⟩
def THa : A := tab 64 (pw th)
def iom : TerminalVerifier.Map := .build THa
def ioF (a : TowerField.K) : F := if a = 0#64 then 0 else iom ⟨⟨a⟩, 0⟩
def lkM (B : DB) : Std.HashMap Nat (Nat × Nat) := B.BT.foldl (fun m q => m.insert q[3]! (q[4]!, q[5]!)) {}
variable (s : Sh) (b : ByteArray) (B : DB) (t : Tx)
def c0 (i : Nat) : F := t.c (2 + i / 8) (i % 8)
def eqA : A := ten (fun i => (1 : F) + t.c (s.iE + i) 0) (fun i => t.c (s.iE + i) 0) s.NI
def UA2 : A := let kap := ten (fun _ => 1) (fun i => c0 t (s.NI + i)) 8
  tab 12288 (Upos (gt kap) (pw (t.c s.iN 0)) .pow2 (mem THa (pw th)) (c0 t (s.NI + 8)) (c0 t (s.NI + 9)))
def waA : A := let x := t.hx s.iH 12; tab 12288 fun p => t.c s.iT (p / 4096) * x[p % 4096]!
def wbA (U : A) : A := let y := t.hy s.iH 12; tab 12288 fun p => t.m s.iT (p / 4096) * y[p % 4096]! * U[p]!
def wcA (U eq : A) : A := let u := tab 192 fun q => sum (2 ^ s.NI) fun I => if unB b B I q then 0 else eq[I]!
  tab 12288 fun p => U[p]! * u[p / 64]!
def fmA : A := let x := ten (fun _ => 1) (fun i => t.c s.iT (5 + i)) 2; tab 4 fun i => t.c s.iT 4 * x[i]!
def v0 : F := let eta : F := t.c s.iN 0; let fm := fmA s t
  (eta * eta * eta + eta + (1 : F)) * (t.m s.iN 0 + eta * t.m s.iN 1) +
  (sum s.NI fun i => let x := t.c (s.iE + i) 0; (x + c0 t i) * t.m (s.iE + i) 0 + (x * x + c0 t i) * t.m (s.iE + i) 1) +
  t.hv s.iH 12 + (sum 3 fun i => t.c s.iT i * t.m s.iT i) + sum 4 fun i => fm[i]! * ioF t.M[0]![i]!.toBitVec
def front2 (lk : Nat → Nat × Nat) : Fo :=
  let eq := eqA s t; let U := UA2 s t; let wa := waA s t; let wb := wbA s t U; let wc := wcA s b B U eq; let fm := fmA s t
  let pa := pullA b B (gt wa) (gt wb) (gt wc); let W := wN b B pa (mem THa (pw th))
  let G := Ge B ioF (t.c s.iN 0) (gt eq) (gt fm) (csN (gt wa) (gt wb) (gt wc)) W
  let rw := t.hx s.iU 8; let a := t.hy s.iU 8; let tt := t.hy s.iC s.CBn; let ee := tab 64 (eeN (gt a) W)
  ⟨v0 s t + gOne s.Cn G + t.hv s.iU 8 + kcN B (gt eq) (gt rw) (mem ee (eeN (gt a) W)) + t.hv s.iC s.CBn,
    apA (gt rw) (gt tt) (Te B s.Cn lk (gt eq) G), ee⟩
def lkF (m : Std.HashMap Nat (Nat × Nat)) (j : Nat) : Nat × Nat := m.getD j (0, 0)
def front3 : Fo := let m := lkM B; front2 s b B t (lkF m)
/-- the rounds of the front, from number 2 -/
def Sh.fr : List Rs := [{ w := 2 * s.pE, g := s.gb 10, lag := 4 }] ++
  .replicate ((s.NI + 9) / 8) { w := 0, g := s.gb 10 } ++ [{ w := 4, g := s.gb 4 }] ++ .replicate (s.NI + 12) { w := 4, g := s.gb 2 } ++ [{ w := 6, g := s.gb 4 }] ++
  .replicate (8 + s.CBn) { w := 4, g := s.gb 2 }
end CommitFirst.ByteVerifier
