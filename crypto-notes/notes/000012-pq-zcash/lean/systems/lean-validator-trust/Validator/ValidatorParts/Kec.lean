import Validator.ValidatorParts.Const
/-! L = pi rho theta, its inverse and their transposes on 1,600 elements of F; entry 64 (x + 5y) + z. -/
namespace ByteValidator
/-- a + Σ over taps (dx, dz) of the parity at (x + dx, z + dz) -/
def convV (T : List (Nat × Nat)) (a : V) : V :=
  let P := tab 320 fun i => a[i]! + a[i + 320]! + a[i + 640]! + a[i + 960]! + a[i + 1280]!
  let Q := tab 320 fun i => T.foldl (fun s t => s + P[64 * ((i / 64 + t.1) % 5) + (i + t.2) % 64]!) 0
  tab 1600 fun i => a[i]! + Q[i % 320]!
/-- where entry i comes from under pi rho, and where it goes -/
def sgN (i : Nat) : Nat := let l := (i / 64 % 5 + 3 * (i / 320)) % 5 + 5 * (i / 64 % 5); 64 * l + (i + 64 - RO[l]!) % 64
def siN (i : Nat) : Nat := 64 * (i / 320 + 5 * ((2 * (i / 64 % 5) + 3 * (i / 320)) % 5)) + (i + RO[i / 64]!) % 64
def TIp : List (Nat × Nat) := TI.map fun t => (t / 64, t % 64)
def TIn : List (Nat × Nat) := TI.map fun t => ((5 - t / 64) % 5, (64 - t % 64) % 64)
def LV (a : V) : V := let b := convV [(4, 0), (1, 63)] a; tab 1600 fun i => b[sgN i]!
def LiV (a : V) : V := convV TIn (tab 1600 fun i => a[siN i]!)
def LTV (a : V) : V := convV [(1, 0), (4, 1)] (tab 1600 fun i => a[siN i]!)
def LiTV (a : V) : V := let b := convV TIp a; tab 1600 fun i => b[sgN i]!
/-- entry (x + k, y, z) -/
def nb (i k : Nat) : Nat := i / 320 * 320 + (i + 64 * k) % 320
def chiV (a : V) : V := tab 1600 fun i => a[i]! + (a[nb i 1]! + 1) * a[nb i 2]!
/-- ⟨U, RC_r⟩ -/
def urc (U : V) (r : Nat) : F := let c := RC[r]!; sum 64 fun z => if ubit c z then U[z]! else 0
end ByteValidator
