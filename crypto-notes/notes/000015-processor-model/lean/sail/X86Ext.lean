import Sail
import X86.Defs
import X86.SpecializationV1
open Sail Sail.ConcurrencyInterfaceV1 X86
noncomputable section
namespace X86Ext
instance : Nonempty (SailM α) := ⟨sailThrow default⟩
/-- n bits at a physical address, little endian, from lean-sail's memory -/
def __read_mem (a : BitVec 64) (n : Nat) : SailM (BitVec n) := do return (← PreSail.readBytes (n / 8) a.toNat).1.setWidth n
def __write_mem (a : BitVec 64) (n : Nat) (v : BitVec n) : SailM Unit := do let _ ← PreSail.writeBytes (n := n / 8) a.toNat (v.setWidth _)
/-! Doubles, by Lean's model of IEEE 754 -/
section
open Float.Model Float.Model.UnpackedFloat
/-- the sign, and the value as m * 2 ^ e, of a finite number -/
def parts : UnpackedFloat → Sign × Int × Int
  | .finite s m e _ => (s, s.apply m, e)
  | .zero s | .infinity s => (s, 0, 0)
  | .notANumber => (.positive, 0, 0)
/-- x * y + z of finite numbers, rounded once; an exact zero is negative only if product and addend are -/
def fused (x y z : UnpackedFloat) : UnpackedFloat :=
  let (s, m, e) := parts x; let (t, n, f) := parts y; let (u, k, g) := parts z; let low := min (e + f) g
  normalize .binary64 (m * n * 2 ^ (e + f - low).toNat + k * 2 ^ (g - low).toNat) low (if s * t = u then u else .positive)
def double (a : BitVec 64) : UnpackedFloat := UnpackedFloat.unpack .binary64 a
opaque elsewhere : String → List (BitVec 64) → SailM (BitVec 64)
/-- r, if the operands are finite and MXCSR rounds to nearest, keeps subnormal numbers, masks all exceptions and has all flags set already -/
def nearest (name : String) (args : List (BitVec 64)) (r : UnpackedFloat) : SailM (BitVec 64) := do
  if (← readReg .__mxcsr) = 0x1fbf#32 ∧ args.all (double · |>.isFinite) then pure (UnpackedFloat.pack .binary64 r) else elsewhere name args
def __f64_add (a b : BitVec 64) := nearest "add" [a, b] (add .binary64 (double a) (double b))
def __f64_sub (a b : BitVec 64) := nearest "sub" [a, b] (sub .binary64 (double a) (double b))
def __f64_mul (a b : BitVec 64) := nearest "mul" [a, b] (mul .binary64 (double a) (double b))
def __f64_fmadd (a b c : BitVec 64) := nearest "fmadd" [a, b, c] (fused (double a) (double b) (double c))
def __f64_fmsub (a b c : BitVec 64) := nearest "fmsub" [a, b, c] (fused (double a) (double b) (double c).neg)
def __f64_fnmadd (a b c : BitVec 64) := nearest "fnmadd" [a, b, c] (fused (double a).neg (double b) (double c))
def __f64_fnmsub (a b c : BitVec 64) := nearest "fnmsub" [a, b, c] (fused (double a).neg (double b) (double c).neg)
end
end X86Ext
