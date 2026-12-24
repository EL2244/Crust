import X86.X86Ext
/-! Compares the doubles of X86Ext.lean with the lines of test/doubles.c: lean --run DoublesTest.lean FILE -/
open X86Ext Float.Model Float.Model.UnpackedFloat
def main (args : List String) : IO UInt32 := do
  let mut (n, bad) := (0, 0)
  for l in ← IO.FS.lines args[0]! do
    let a :: b :: c :: want := (l.splitOn " ").map (BitVec.ofNat 64 ·.toNat!) | return 2
    let (x, y, z) := (double a, double b, double c)
    n := n + 1
    unless [add .binary64 x y, sub .binary64 x y, mul .binary64 x y, fused x y z, fused x y z.neg, fused x.neg y z, fused x.neg y z.neg].map (UnpackedFloat.pack .binary64) == want do
      bad := bad + 1; IO.println l
  IO.println s!"{n} cases, {bad} differ"
  return if bad == 0 && n > 0 then 0 else 1
